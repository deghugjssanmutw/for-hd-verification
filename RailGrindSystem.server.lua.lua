--!strict
-- RailGrindSystem.server.lua (v12.2) by VITALIK STUDIO for HD verification - start slow -> auto accelerate to cruise, then player throttle applies

--// Services
local Players = game:GetService("Players")
local RunService = game:GetService("RunService")
local ReplicatedStorage = game:GetService("ReplicatedStorage")
local ProximityPromptService = game:GetService("ProximityPromptService")

--// Config
local DEBUG = false

-- Auto-fills Next attribute by Node_XX numeric order if missing.
-- After one-time wiring you can set to false to avoid attribute churn.
local AUTO_WIRE_BY_INDEX = true

local FOLDER_NAME = "RailNodes"
local PROMPT_NAME = "RailGrindPrompt"
local PROMPT_ATTRIBUTE = "Prompt" -- if any node has Prompt=true, only those nodes get prompts

local INPUT_EVENT_NAME = "RailGrindInput"
local INPUT_MAX_RATE_HZ = 30 -- server-side input rate limit

local INDEX_REBUILD_INTERVAL = 1.0 -- re-scan workspace folder; keeps system robust in edit-time / runtime changes
local REATTACH_COOLDOWN = 0.75
local MAX_PATH_NODES = 512

local DEFAULT_TRACK_SPEED = 35
local DEFAULT_SNAP_RADIUS = 18
local DEFAULT_EXIT_BOOST = 0
local DEFAULT_HEIGHT_OFFSET = 3.0

-- Speed control (after initial ramp)
local MIN_SPEED_MULT = 0.25
local MAX_SPEED_MULT = 3.0
local MULT_ACCEL_PER_SEC = 6.5
local MULT_BRAKE_PER_SEC = 9.0
local TRACK_SPEED_SMOOTH = 18.0
local SPEED_DRAG = 0.08
local SLOPE_ACCEL = 34.0

local MIN_ABS_SPEED = 10.0
local MAX_ABS_SPEED = 180.0

-- Start ramp: slow -> reach node speed (mult approaches 1.0)
local START_RAMP_SECONDS = 1.35
local START_MULT_AT_ATTACH = 0.45
local START_LOCK_INPUT = true -- ignores throttle until ramp completes

-- Sub-stepping keeps motion stable at high speed / short segments
local MAX_T_PER_SUBSTEP = 0.12
local MAX_SUBSTEPS = 10

local EPS = 1e-6

--// Logging
local function log(...: any)
	if DEBUG then
		print("[RailGrind]", ...)
	end
end

local function warnlog(...: any)
	warn("[RailGrind]", ...)
end

--// Utility
local function safeUnit(v: Vector3, fallback: Vector3): Vector3
	local m = v.Magnitude
	if m <= EPS then
		return fallback
	end
	return v / m
end

local function getAttrNumber(inst: Instance, name: string, default: number): number
	local v = inst:GetAttribute(name)
	if type(v) == "number" then
		return v
	end
	return default
end

local function getAttrString(inst: Instance, name: string): string
	local v = inst:GetAttribute(name)
	if type(v) == "string" then
		return v
	end
	return ""
end

local function isBlankString(s: string): boolean
	return string.match(s, "^%s*$") ~= nil
end

-- Supports CSV "Next" formats by only taking the first token.
local function parseNextFirst(s: string): string?
	local first = string.match(s, "^%s*([^,%s]+)")
	if first and first ~= "" then
		return first
	end
	return nil
end

local function isNodeName(name: string): boolean
	return string.match(name, "^Node_%d+$") ~= nil
end

local function nodeIndexFromName(name: string): number?
	local digits = string.match(name, "^Node_(%d+)$")
	if not digits then
		return nil
	end
	return tonumber(digits)
end

-- Keeps orientation upright (yaw-only) for grind posture.
local function forwardUpright(forward: Vector3, fallback: Vector3): Vector3
	local f = Vector3.new(forward.X, 0, forward.Z)
	return safeUnit(f, fallback)
end

-- Exponential smoothing towards target (dt-safe).
local function expApproach(cur: number, target: number, sharpness: number, dt: number): number
	local a = 1 - math.exp(-sharpness * math.max(dt, 0))
	return cur + (target - cur) * a
end

local function clamp(x: number, a: number, b: number): number
	if x < a then
		return a
	end
	if x > b then
		return b
	end
	return x
end

--// Spline (Catmull-Rom)
local function catmullRom(p0: Vector3, p1: Vector3, p2: Vector3, p3: Vector3, t: number): Vector3
	local t2 = t * t
	local t3 = t2 * t
	local a0 = (-t3 + 2 * t2 - t) * 0.5
	local a1 = (3 * t3 - 5 * t2 + 2) * 0.5
	local a2 = (-3 * t3 + 4 * t2 + t) * 0.5
	local a3 = (t3 - t2) * 0.5
	return p0 * a0 + p1 * a1 + p2 * a2 + p3 * a3
end

local function catmullRomDeriv(p0: Vector3, p1: Vector3, p2: Vector3, p3: Vector3, t: number): Vector3
	local t2 = t * t
	local d0 = (-3 * t2 + 4 * t - 1) * 0.5
	local d1 = (9 * t2 - 10 * t) * 0.5
	local d2 = (-9 * t2 + 8 * t + 1) * 0.5
	local d3 = (3 * t2 - 2 * t) * 0.5
	return p0 * d0 + p1 * d1 + p2 * d2 + p3 * d3
end

--// RemoteEvent (throttle input)
-- This is server-authoritative: client only requests throttle changes.
local inputEventInst = ReplicatedStorage:FindFirstChild(INPUT_EVENT_NAME)
if not inputEventInst then
	local re = Instance.new("RemoteEvent")
	re.Name = INPUT_EVENT_NAME
	re.Parent = ReplicatedStorage
	inputEventInst = re
end
local inputEvent = inputEventInst :: RemoteEvent

--// Rail index
local railFolder: Folder? = nil
local nodeList: { BasePart } = {}
local nodeByName: { [string]: BasePart } = {}
local hasAnyExplicitPromptTrue = false
local promptConns: { RBXScriptConnection } = {}

local function disconnectPromptConns()
	for _, c in ipairs(promptConns) do
		if c.Connected then
			c:Disconnect()
		end
	end
	table.clear(promptConns)
end

local function getRailFolder(): Folder?
	local f = workspace:FindFirstChild(FOLDER_NAME)
	if f and f:IsA("Folder") then
		return f
	end
	return nil
end

-- Builds node caches for quick lookups during path traversal.
local function indexNodes(folder: Folder)
	table.clear(nodeList)
	table.clear(nodeByName)
	hasAnyExplicitPromptTrue = false

	for _, ch in ipairs(folder:GetDescendants()) do
		if ch:IsA("BasePart") and isNodeName(ch.Name) then
			table.insert(nodeList, ch)
			nodeByName[ch.Name] = ch
			if ch:GetAttribute(PROMPT_ATTRIBUTE) == true then
				hasAnyExplicitPromptTrue = true
			end
		end
	end
end

-- If any node explicitly requests Prompt=true, only those nodes get prompts.
-- Otherwise default behavior: only Node_01 has a prompt.
local function wantsPrompt(node: BasePart): boolean
	if hasAnyExplicitPromptTrue then
		return node:GetAttribute(PROMPT_ATTRIBUTE) == true
	end
	return node.Name == "Node_01"
end

-- One-time convenience: wires Next based on numeric naming Node_01, Node_02, ...
-- Also seeds common attributes if missing.
local function autoWireByIndexIfNeeded()
	if not AUTO_WIRE_BY_INDEX then
		return
	end

	local nodesByIndex: { [number]: BasePart } = {}
	local indices: { number } = {}

	for _, node in ipairs(nodeList) do
		local i = nodeIndexFromName(node.Name)
		if i then
			nodesByIndex[i] = node
			table.insert(indices, i)
		end
	end

	if #indices < 2 then
		return
	end
	table.sort(indices)

	for k = 1, #indices do
		local idx = indices[k]
		local n = nodesByIndex[idx]
		if n then
			local nextAttr = n:GetAttribute("Next")
			local needs = (type(nextAttr) ~= "string") or isBlankString(nextAttr :: any)
			if needs then
				local nextIdx = indices[k + 1]
				local nxt = if nextIdx then nodesByIndex[nextIdx] else nil
				if nxt then
					n:SetAttribute("Next", nxt.Name)
				else
					-- Keep as a string but effectively "none"
					n:SetAttribute("Next", " ")
				end
			end

			if n:GetAttribute("Speed") == nil then
				n:SetAttribute("Speed", DEFAULT_TRACK_SPEED)
			end
			if n:GetAttribute("ExitBoost") == nil then
				n:SetAttribute("ExitBoost", DEFAULT_EXIT_BOOST)
			end
			if n:GetAttribute("SnapRadius") == nil then
				n:SetAttribute("SnapRadius", DEFAULT_SNAP_RADIUS)
			end
			if n:GetAttribute("HeightOffset") == nil then
				n:SetAttribute("HeightOffset", DEFAULT_HEIGHT_OFFSET)
			end
		end
	end
end

-- Forward declaration
local attachPlayer: (Player, BasePart, string) -> ()

-- Ensures prompts exist only on intended nodes and remain correctly configured.
local function ensurePrompts()
	disconnectPromptConns()

	for _, node in ipairs(nodeList) do
		local shouldHave = wantsPrompt(node)
		local existing = node:FindFirstChild(PROMPT_NAME)

		if shouldHave then
			local prompt: ProximityPrompt
			if existing and existing:IsA("ProximityPrompt") then
				prompt = existing
			else
				local p = Instance.new("ProximityPrompt")
				p.Name = PROMPT_NAME
				p.ActionText = "Grind"
				p.ObjectText = node.Name
				p.RequiresLineOfSight = false
				p.HoldDuration = 0
				p.Parent = node
				prompt = p
			end

			-- Activation distance follows SnapRadius (with safe minimum).
			local snap = getAttrNumber(node, "SnapRadius", DEFAULT_SNAP_RADIUS)
			prompt.MaxActivationDistance = math.max(10, snap)

			table.insert(promptConns, prompt.Triggered:Connect(function(player: Player)
				attachPlayer(player, node, "Direct")
			end))
		else
			if existing and existing:IsA("ProximityPrompt") then
				existing:Destroy()
			end
		end
	end
end

-- Rebuilds caches and prompts; safe to call periodically.
local function rebuildIndex()
	local f = getRailFolder()
	if not f then
		railFolder = nil
		table.clear(nodeList)
		table.clear(nodeByName)
		disconnectPromptConns()
		return
	end

	railFolder = f
	indexNodes(f)
	autoWireByIndexIfNeeded()
	ensurePrompts()
end

rebuildIndex()

--// Rider core
type CollisionState = { part: BasePart, canCollide: boolean, canTouch: boolean, canQuery: boolean }
type HumRestore = {
	autoRotate: boolean,
	walkSpeed: number,
	jumpPower: number,
	jumpHeight: number,
	useJumpPower: boolean,
}

type RiderT = {
	Player: Player,
	Path: { BasePart },
	SegIndex: number,
	t: number,
	SegLen: number,
	LastForward: Vector3,
	Active: boolean,

	HeightOffset: number,

	TrackSpeed: number,
	SpeedMult: number,
	SpeedMultTarget: number,
	SpeedCur: number,

	Throttle: number,
	StartClock: number,

	Att: Attachment?,
	AP: AlignPosition?,
	AO: AlignOrientation?,
	Cleanups: { Instance },
	CollisionRestore: { CollisionState },
	HumRestore: HumRestore?,
}

local function newRider(player: Player): RiderT
	return {
		Player = player,
		Path = {},
		SegIndex = 1,
		t = 0.0,
		SegLen = 0.001,
		LastForward = Vector3.zAxis,
		Active = false,

		HeightOffset = DEFAULT_HEIGHT_OFFSET,

		TrackSpeed = DEFAULT_TRACK_SPEED,
		SpeedMult = 1.0,
		SpeedMultTarget = 1.0,
		SpeedCur = DEFAULT_TRACK_SPEED,

		Throttle = 0.0,
		StartClock = 0.0,

		Att = nil,
		AP = nil,
		AO = nil,
		Cleanups = {},
		CollisionRestore = {},
		HumRestore = nil,
	}
end

-- Follows Next links to produce a deterministic path.
-- Stops on missing/invalid Next or MAX_PATH_NODES.
local function buildPath(path: { BasePart }, startNode: BasePart)
	table.clear(path)

	local node: BasePart? = startNode
	local steps = 0

	while node and steps < MAX_PATH_NODES do
		table.insert(path, node)
		steps += 1

		local nextName = parseNextFirst(getAttrString(node, "Next"))
		if not nextName then
			break
		end

		local nxt = nodeByName[nextName]
		if not nxt then
			break
		end

		node = nxt
	end
end

-- Destroys all runtime-created instances (attachments/constraints).
local function riderCleanup(rider: RiderT)
	for _, inst in ipairs(rider.Cleanups) do
		if inst.Parent then
			inst:Destroy()
		end
	end
	table.clear(rider.Cleanups)
end

-- Restores collision flags for all character BaseParts that were modified.
local function restoreCollisions(rider: RiderT)
	for _, st in ipairs(rider.CollisionRestore) do
		if st.part and st.part.Parent then
			st.part.CanCollide = st.canCollide
			st.part.CanTouch = st.canTouch
			st.part.CanQuery = st.canQuery
		end
	end
	table.clear(rider.CollisionRestore)
end

-- Disables collisions while grinding to prevent rail/character interference.
local function disableCharCollisions(rider: RiderT, char: Model)
	for _, d in ipairs(char:GetDescendants()) do
		if d:IsA("BasePart") then
			table.insert(rider.CollisionRestore, {
				part = d,
				canCollide = d.CanCollide,
				canTouch = d.CanTouch,
				canQuery = d.CanQuery,
			})
			d.CanCollide = false
			d.CanTouch = false
			d.CanQuery = false
		end
	end
end

local function getSplinePoints(path: { BasePart }, i: number): (Vector3, Vector3, Vector3, Vector3)
	local p1 = path[i].Position
	local p2 = path[i + 1].Position
	local p0 = if i > 1 then path[i - 1].Position else p1
	local p3 = if (i + 2) <= #path then path[i + 2].Position else p2
	return p0, p1, p2, p3
end

-- Approximates curve segment length by sampling.
-- Used to convert speed (stud/s) into spline parameter delta.
local function estimateSegLen(path: { BasePart }, i: number): number
	if not path[i] or not path[i + 1] then
		return 0.001
	end

	local p0, p1, p2, p3 = getSplinePoints(path, i)

	local samples = 14
	local total = 0.0
	local prev = p1

	for s = 1, samples do
		local tt = s / samples
		local pt = catmullRom(p0, p1, p2, p3, tt)
		total += (pt - prev).Magnitude
		prev = pt
	end

	return math.max(total, 0.001)
end

local function setGrindingAttr(char: Model, on: boolean)
	char:SetAttribute("RailGrinding", on)
end

local function riderBegin(rider: RiderT, startNode: BasePart)
	if #rider.Path < 2 then
		return
	end

	local char = rider.Player.Character
	if not char then
		return
	end

	local rootAny = char:FindFirstChild("HumanoidRootPart")
	local hum = char:FindFirstChildWhichIsA("Humanoid")
	if not (rootAny and rootAny:IsA("BasePart") and hum) then
		return
	end
	local root = rootAny :: BasePart

	-- Store humanoid state so we can fully restore on exit.
	rider.HumRestore = {
		autoRotate = hum.AutoRotate,
		walkSpeed = hum.WalkSpeed,
		jumpPower = hum.JumpPower,
		jumpHeight = hum.JumpHeight,
		useJumpPower = hum.UseJumpPower,
	}

	-- Disable standard locomotion while constraints drive the root.
	hum.AutoRotate = false
	hum.WalkSpeed = 0
	if hum.UseJumpPower then
		hum.JumpPower = 0
	else
		hum.JumpHeight = 0
	end
	pcall(function()
		hum:ChangeState(Enum.HumanoidStateType.Running)
	end)

	-- Height offset is clamped to keep the rider above rail geometry.
	local computed = math.max(hum.HipHeight + (root.Size.Y * 0.5), DEFAULT_HEIGHT_OFFSET)
	rider.HeightOffset = math.max(getAttrNumber(startNode, "HeightOffset", computed), 0.5)

	disableCharCollisions(rider, char)

	-- Server owns physics while grinding for consistent constraint behavior.
	pcall(function()
		root:SetNetworkOwner(nil)
	end)

	root.AssemblyLinearVelocity = Vector3.zero
	root.AssemblyAngularVelocity = Vector3.zero

	-- Attachment point for alignment constraints.
	local att = Instance.new("Attachment")
	att.Name = "RailAttach"
	att.Parent = root
	rider.Att = att
	table.insert(rider.Cleanups, att)

	local mass = math.max(root.AssemblyMass, 1)

	-- AlignPosition drives root towards spline position.
	local ap = Instance.new("AlignPosition")
	ap.Name = "RailAlignPos"
	ap.Mode = Enum.PositionAlignmentMode.OneAttachment
	ap.Attachment0 = att
	ap.ApplyAtCenterOfMass = true
	ap.MaxForce = mass * 30000
	ap.MaxVelocity = MAX_ABS_SPEED
	ap.Responsiveness = 70
	ap.RigidityEnabled = false
	ap.Parent = root
	rider.AP = ap
	table.insert(rider.Cleanups, ap)

	-- AlignOrientation keeps upright facing along the rail.
	local ao = Instance.new("AlignOrientation")
	ao.Name = "RailAlignOri"
	ao.Mode = Enum.OrientationAlignmentMode.OneAttachment
	ao.Attachment0 = att
	ao.MaxTorque = mass * 30000
	ao.Responsiveness = 70
	ao.RigidityEnabled = false
	ao.Parent = root
	rider.AO = ao
	table.insert(rider.Cleanups, ao)

	-- Initialize speed state.
	rider.TrackSpeed = getAttrNumber(startNode, "Speed", DEFAULT_TRACK_SPEED)
	rider.SpeedMult = START_MULT_AT_ATTACH
	rider.SpeedMultTarget = START_MULT_AT_ATTACH
	rider.SpeedCur = math.clamp(rider.TrackSpeed * START_MULT_AT_ATTACH, MIN_ABS_SPEED, MAX_ABS_SPEED)
	rider.Throttle = 0
	rider.StartClock = os.clock()

	-- Initialize spline traversal.
	rider.SegIndex = 1
	rider.t = 0.0
	rider.SegLen = estimateSegLen(rider.Path, 1)
	rider.Active = true

	setGrindingAttr(char, true)
	log("ATTACH", rider.Player.Name)
end

local function riderExit(rider: RiderT, _reason: string)
	if not rider.Active then
		return
	end
	rider.Active = false

	local char = rider.Player.Character
	if char then
		setGrindingAttr(char, false)

		local hum = char:FindFirstChildWhichIsA("Humanoid")
		local rootAny = char:FindFirstChild("HumanoidRootPart")

		-- Remove constraints, restore collisions, then restore humanoid movement.
		riderCleanup(rider)
		restoreCollisions(rider)

		if rootAny and rootAny:IsA("BasePart") then
			local root = rootAny :: BasePart

			-- Give back network ownership to the player after grind ends.
			pcall(function()
				root:SetNetworkOwner(rider.Player)
			end)

			-- Clear velocities to avoid carrying constraint impulses.
			root.AssemblyLinearVelocity = Vector3.zero
			root.AssemblyAngularVelocity = Vector3.zero

			task.defer(function()
				if root.Parent then
					root.AssemblyLinearVelocity = Vector3.zero
					root.AssemblyAngularVelocity = Vector3.zero
				end
			end)
		end

		if hum and rider.HumRestore then
			hum.AutoRotate = rider.HumRestore.autoRotate
			hum.WalkSpeed = rider.HumRestore.walkSpeed
			hum.UseJumpPower = rider.HumRestore.useJumpPower
			if hum.UseJumpPower then
				hum.JumpPower = rider.HumRestore.jumpPower
			else
				hum.JumpHeight = rider.HumRestore.jumpHeight
			end
			pcall(function()
				hum:ChangeState(Enum.HumanoidStateType.Running)
			end)
		end
	end

	rider.HumRestore = nil
end

-- Applies the target pose for this frame (position + upright facing).
local function applyFrame(rider: RiderT, pos: Vector3, forward: Vector3, speed: number)
	local ap = rider.AP
	local ao = rider.AO
	if not ap or not ao then
		riderExit(rider, "constraints_missing")
		return
	end

	local f = forwardUpright(forward, rider.LastForward)
	local targetPos = pos + Vector3.new(0, rider.HeightOffset, 0)
	local cf = CFrame.lookAt(targetPos, targetPos + f, Vector3.yAxis)

	-- MaxVelocity scales above current speed to reduce lag on sharp curves.
	ap.MaxVelocity = math.max(8, speed * 1.35)
	ap.Position = cf.Position
	ao.CFrame = cf
end

-- Updates speed state (track speed smoothing + throttle + slope + drag).
local function updateSpeed(rider: RiderT, dt: number, forward: Vector3, nextNode: BasePart)
	-- Smoothly blend towards the next node speed to avoid abrupt changes.
	local trackSpeedRaw = getAttrNumber(nextNode, "Speed", DEFAULT_TRACK_SPEED)
	rider.TrackSpeed = expApproach(rider.TrackSpeed, trackSpeedRaw, TRACK_SPEED_SMOOTH, dt)

	-- Initial ramp to node speed (mult -> 1.0).
	local elapsed = os.clock() - rider.StartClock
	local rampAlpha = clamp(elapsed / math.max(START_RAMP_SECONDS, 0.05), 0, 1)
	local rampMult = START_MULT_AT_ATTACH + (1.0 - START_MULT_AT_ATTACH) * rampAlpha

	local targetMult: number
	if START_LOCK_INPUT and rampAlpha < 1 then
		-- During ramp: ignore player input for consistent "attach" feel.
		targetMult = rampMult
	else
		-- Throttle maps [-1..1] to [MIN..MAX] multiplier around 1.0.
		if rider.Throttle >= 0 then
			targetMult = 1.0 + (MAX_SPEED_MULT - 1.0) * rider.Throttle
		else
			targetMult = 1.0 - (1.0 - MIN_SPEED_MULT) * (-rider.Throttle)
		end
		targetMult = math.clamp(targetMult, MIN_SPEED_MULT, MAX_SPEED_MULT)
	end

	rider.SpeedMultTarget = targetMult

	-- Separate accel/brake response to make braking snappier than acceleration.
	local rate = if rider.SpeedMultTarget >= rider.SpeedMult then MULT_ACCEL_PER_SEC else MULT_BRAKE_PER_SEC
	rider.SpeedMult = expApproach(rider.SpeedMult, rider.SpeedMultTarget, rate, dt)

	local speedTarget = rider.TrackSpeed * rider.SpeedMult

	-- Downhill boost based on forward vector Y component.
	local downhill = -forward.Y
	speedTarget += downhill * SLOPE_ACCEL

	-- Mild drag to reduce oscillations.
	local drag = math.max(0, 1 - SPEED_DRAG * dt)
	rider.SpeedCur = rider.SpeedCur * drag

	-- Final smoothing towards target to prevent jitter.
	rider.SpeedCur = expApproach(rider.SpeedCur, speedTarget, 22.0, dt)
	rider.SpeedCur = math.clamp(rider.SpeedCur, MIN_ABS_SPEED, MAX_ABS_SPEED)
end

-- Advances spline traversal and applies constraint frame.
local function riderStep(rider: RiderT, dt: number)
	if not rider.Active then
		return
	end

	-- Validate current segment availability.
	if not rider.Path[rider.SegIndex] or not rider.Path[rider.SegIndex + 1] then
		riderExit(rider, "path_end")
		return
	end

	-- Ensure segment length is valid for conversion of speed->t.
	rider.SegLen = if rider.SegLen > 0 then rider.SegLen else estimateSegLen(rider.Path, rider.SegIndex)

	-- Parameter delta this frame (can exceed 1 on short segments / high speed).
	local tDelta = (rider.SpeedCur / rider.SegLen) * dt
	local subSteps = math.clamp(math.ceil(tDelta / MAX_T_PER_SUBSTEP), 1, MAX_SUBSTEPS)
	local stepDt = dt / subSteps

	for _ = 1, subSteps do
		if not rider.Active then
			return
		end

		local cur = rider.Path[rider.SegIndex]
		local nxt = rider.Path[rider.SegIndex + 1]
		if not cur or not nxt then
			riderExit(rider, "path_end")
			return
		end

		-- Recompute length for this segment (nodes may move in runtime).
		rider.SegLen = estimateSegLen(rider.Path, rider.SegIndex)

		local p0, p1, p2, p3 = getSplinePoints(rider.Path, rider.SegIndex)
		local pos = catmullRom(p0, p1, p2, p3, rider.t)
		local deriv = catmullRomDeriv(p0, p1, p2, p3, rider.t)

		-- Direction fallback ensures stability on flat / degenerate derivatives.
		local forward = safeUnit(deriv, safeUnit(p2 - p1, rider.LastForward))
		rider.LastForward = forward

		updateSpeed(rider, stepDt, forward, nxt)

		-- Advance along the curve by speed-scaled t step.
		rider.t += (rider.SpeedCur / rider.SegLen) * stepDt

		-- Handle segment transitions.
		while rider.t >= 1 do
			rider.t -= 1
			rider.SegIndex += 1
			if not rider.Path[rider.SegIndex] or not rider.Path[rider.SegIndex + 1] then
				riderExit(rider, "path_end")
				return
			end
		end

		applyFrame(rider, pos, forward, rider.SpeedCur)
	end
end

--// Attach management
local active: { [Player]: RiderT } = {}
local lastDetach: { [Player]: number } = {}

local function canAttach(player: Player): boolean
	local last = lastDetach[player]
	return (not last) or ((os.clock() - last) >= REATTACH_COOLDOWN)
end

function attachPlayer(player: Player, startNode: BasePart, _source: string)
	-- Only one active rider per player.
	if active[player] ~= nil then
		return
	end

	-- Prevent immediate reattach spam.
	if not canAttach(player) then
		return
	end

	if not railFolder then
		return
	end

	-- Ensure the node is still part of the current rail folder snapshot.
	if not startNode:IsDescendantOf(railFolder) then
		return
	end

	local char = player.Character
	if not char then
		return
	end

	local hum = char:FindFirstChildWhichIsA("Humanoid")
	local rootAny = char:FindFirstChild("HumanoidRootPart")
	if not (hum and rootAny and rootAny:IsA("BasePart")) then
		return
	end
	local root = rootAny :: BasePart

	-- Snap check: must be within node SnapRadius to attach.
	local snap = getAttrNumber(startNode, "SnapRadius", DEFAULT_SNAP_RADIUS)
	if (root.Position - startNode.Position).Magnitude > snap then
		return
	end

	local rider = newRider(player)
	buildPath(rider.Path, startNode)

	if #rider.Path < 2 then
		warnlog("DENY path_short", startNode.Name, "Next=", startNode:GetAttribute("Next"))
		return
	end

	active[player] = rider
	riderBegin(rider, startNode)

	-- If begin failed mid-way, clean registry and cooldown.
	if not rider.Active then
		active[player] = nil
		lastDetach[player] = os.clock()
	end
end

-- Global prompt hook (secondary path): supports prompts created elsewhere that match name.
ProximityPromptService.PromptTriggered:Connect(function(prompt: ProximityPrompt, player: Player)
	if prompt.Name ~= PROMPT_NAME then
		return
	end

	local parent = prompt.Parent
	if not (parent and parent:IsA("BasePart")) then
		return
	end
	if not railFolder then
		return
	end
	if not parent:IsDescendantOf(railFolder) then
		return
	end
	if not isNodeName(parent.Name) then
		return
	end

	attachPlayer(player, parent, "Service")
end)

--// Input
local lastInputTs: { [Player]: number } = {}

inputEvent.OnServerEvent:Connect(function(player: Player, throttleAny: any)
	local rider = active[player]
	if not rider or not rider.Active then
		return
	end

	-- Rate limit to avoid spamming network / server.
	local now = os.clock()
	local prev = lastInputTs[player]
	if prev and (now - prev) < (1 / INPUT_MAX_RATE_HZ) then
		return
	end
	lastInputTs[player] = now

	if type(throttleAny) ~= "number" then
		return
	end

	rider.Throttle = math.clamp(throttleAny, -1, 1)
end)

--// Main loop
local rebuildAcc = 0.0

RunService.Heartbeat:Connect(function(dt: number)
	-- Step all active riders.
	for player, rider in pairs(active) do
		riderStep(rider, dt)
		if not rider.Active then
			active[player] = nil
			lastDetach[player] = os.clock()
		end
	end

	-- Periodically rebuild node index and prompts.
	rebuildAcc += dt
	if rebuildAcc >= INDEX_REBUILD_INTERVAL then
		rebuildAcc = 0.0
		rebuildIndex()
	end
end)

-- Cleanup on leave.
Players.PlayerRemoving:Connect(function(player: Player)
	local rider = active[player]
	if rider then
		riderExit(rider, "player_removing")
		active[player] = nil
	end
	lastDetach[player] = nil
	lastInputTs[player] = nil
end)

-- Initialize per-character state and ensure exit on death.
Players.PlayerAdded:Connect(function(player: Player)
	player.CharacterAdded:Connect(function(char: Model)
		char:SetAttribute("RailGrinding", false)

		local hum = char:WaitForChild("Humanoid") :: Humanoid
		hum.Died:Connect(function()
			local rider = active[player]
			if rider then
				riderExit(rider, "died")
				active[player] = nil
				lastDetach[player] = os.clock()
			end
		end)
	end)
end)

print("[RailGrind] READY v12.2")
