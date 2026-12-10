-- SAWM-3f925121dee88d8e
-- Check for table that is shared between executions.
if not shared then
	return warn("No shared, no script.")
end

-- Initialize Luraph globals if they do not exist.
loadstring("getfenv().LPH_NO_VIRTUALIZE = function(...) return ... end")()

local SilentAim = {
	enabled = false,
	teamCheck = true,
	targetPlayers = true,
	targetBots = true,
	threatFirst = true,
	wallCheck = false,
	prediction = true,
	showFov = true,
	fovRadius = 150,
	targetPartName = "Head",
	fovCenter = "Screen",
	infiniteAmmo = false,
	rapidFire = false,
	fireRate = 1800,
	noRecoil = true,
	noSpread = false,
	forceAuto = false,
	bulletSpeedMultiplier = 1,
	esp = false,
	autoPumpkin = false,
	vehicleFly = false,
	vehicleFlySpeed = 120,
	vehicleFlyTurnSpeed = 90,
	vehicleFlyAutoFace = true,
	tankInfiniteAmmo = false,
	tankFullAuto = false,
	tankRapidFire = false,
	tankFireRate = 1200,
	tankInstantReload = false,
	tankNoImpulse = true,
	tankShellSpeedMultiplier = 1,
}

-- Constants.
local UI_URL = "https://raw.githubusercontent.com/tigergenz/SpectreMain/refs/heads/main/Library/SpectreUI.lua"
local TARGET_PARTS = { "Head", "UpperTorso", "HumanoidRootPart" }
local FOV_CENTERS = { "Screen", "Mouse" }
-- Tool name fragments of anti-vehicle weapons.
local THREAT_TOOLS = { "rpg", "javelin", "stinger", "at4", "smaw", "panzer", "bazooka", "launcher", "igla", "carl" }
local VALID_SHELL_TYPES = { Bullet = true, Explosive = true }
local ZERO_CAM_RECOIL = {
	camRecoilUp = { 0, 0 },
	camRecoilTilt = { 0, 0 },
	camRecoilLeft = { 0, 0 },
	camRecoilRight = { 0, 0 },
}
local VEHICLE_SEATS = { VehicleSeat = true, ApcSeat = true, TankSeat = true }
local FLY_ACCEL_RATE = 6
-- Which weapon list of the vehicle's Params.Config each seat fires from.
local TANK_SEATS = { TankSeat = "DriverWeapons", ApcSeat = "DriverWeapons", GunnerSeat = "GunnerWeapons" }
local ZERO_GUN_RECOIL = {
	gunRecoilUp = { 0, 0 },
	gunRecoilTilt = { 0, 0 },
	gunRecoilLeft = { 0, 0 },
	gunRecoilRight = { 0, 0 },
}

-- Services.
local playersService = game:GetService("Players")
local replicatedStorage = game:GetService("ReplicatedStorage")
local runService = game:GetService("RunService")
local userInputService = game:GetService("UserInputService")
local collectionService = game:GetService("CollectionService")
local tweenService = game:GetService("TweenService")

-- State.
local localPlayer = playersService.LocalPlayer
local aimedDirections = {}
local renderConnection = nil
local fovGui = nil
local fovFrame = nil
local shootModule = nil
local originalFire = nil
local oldNamecall = nil
local serverBullet = nil
local detached = false
local gameConfig = nil
local originalInfiniteAmmo = nil
local heartbeatConnection = nil
local frameworkScript = nil
local lastFrameworkScan = 0
local originalSettings = setmetatable({}, { __mode = "k" })
local originalRecoils = {}
local espFolder = nil
local espHighlights = {}
local espTimer = 0
local pumpkinHit = nil
local collectedPumpkins = {}
local lastPumpkinTime = 0
local UNSET = {}
local fallbackShoot = nil
local lastShootScan = 0
local gunStatus = nil
local gunStatusShownAt = {}
local GUN_STATUS_COOLDOWN = 20
local menuWindow = nil
local flyState = nil
local flyGui = nil
local flyTurnPad = nil
local flyHeld = { up = false, down = false, left = false, right = false }
local lastFlyError = nil
local updateVehicleFly = nil
local gunCache = {}
local spreadDone = setmetatable({}, { __mode = "k" })
local toolSettingsCache = setmetatable({}, { __mode = "k" })
local lastSettingsApply = 0
local INFINITE_AMMO = 99999
local tankDirections = {}
local tankConfigCache = setmetatable({}, { __mode = "k" })
local tankSeat = nil
local tankWeapons = nil
local lastTankApply = 0
local lastTankError = nil

---Get the center of the FOV circle. Touch-only devices always use the screen center (POV).
---@param camera Camera
---@return Vector2
local function getFovCenter(camera)
	local touchOnly = userInputService.TouchEnabled and not userInputService.MouseEnabled

	if SilentAim.fovCenter == "Mouse" and not touchOnly then
		return userInputService:GetMouseLocation()
	end

	return camera.ViewportSize / 2
end

---Check that nothing solid blocks the path from origin to the part.
---@param origin Vector3
---@param part BasePart
---@return boolean
local function hasLineOfSight(origin, part)
	local filter = { part.Parent }

	if localPlayer.Character then
		table.insert(filter, localPlayer.Character)
	end

	local params = RaycastParams.new()
	params.FilterType = Enum.RaycastFilterType.Exclude
	params.FilterDescendantsInstances = filter
	params.RespectCanCollide = true

	return workspace:Raycast(origin, part.Position - origin, params) == nil
end

---Check if a model is on our team. Bots carry Team and MG_Team attributes.
---@param model Model
---@param player Player?
---@return boolean
local function isTeammate(model, player)
	if player then
		return player.Team ~= nil and player.Team == localPlayer.Team
	end

	local botTeam = model:GetAttribute("Team")
	local ownTeam = localPlayer.Team and localPlayer.Team.Name

	if botTeam and ownTeam then
		return botTeam == ownTeam
	end

	local botMgTeam = model:GetAttribute("MG_Team")
	return botMgTeam ~= nil and botMgTeam == localPlayer:GetAttribute("MG_Team")
end

---Check if a model holds an anti-vehicle weapon.
---@param model Model
---@return boolean
local function isVehicleThreat(model)
	for _, child in ipairs(model:GetChildren()) do
		if child:IsA("Tool") then
			local name = child.Name:lower()

			for _, fragment in ipairs(THREAT_TOOLS) do
				if name:find(fragment, 1, true) then return true end
			end
		end
	end

	return false
end

---Return the model (player or bot) whose target part projects closest to the FOV center within fovRadius.
---@param origin Vector3
---@return Model?, BasePart?
local function getClosestPlayer(origin)
	local currentCamera = workspace.CurrentCamera
	if not currentCamera then
		return nil, nil
	end

	local center = getFovCenter(currentCamera)
	local closest, closestPart, closestDist, candidates = nil, nil, math.huge, {}

	---Project a model and queue it when it is a valid enemy inside the FOV.
	---@param model Model?
	---@param player Player?
	local function consider(model, player)
		if not model or model == localPlayer.Character then return end
		if SilentAim.teamCheck and isTeammate(model, player) then return end
		if model:GetAttribute("Deployed") == false then return end

		local humanoid = model:FindFirstChildOfClass("Humanoid")
		local part = model:FindFirstChild(SilentAim.targetPartName)
		if not (part and humanoid and humanoid.Health > 0) then return end

		local screenPos, onScreen = currentCamera:WorldToViewportPoint(part.Position)
		if not onScreen then return end

		local dist = (Vector2.new(screenPos.X, screenPos.Y) - center).Magnitude
		if dist > SilentAim.fovRadius then return end

		if SilentAim.wallCheck and not hasLineOfSight(origin, part) then return end

		table.insert(candidates, { model = model, part = part, dist = dist, threat = SilentAim.threatFirst and isVehicleThreat(model) })
	end

	if SilentAim.targetPlayers then
		for _, player in ipairs(playersService:GetPlayers()) do
			if player ~= localPlayer then
				consider(player.Character, player)
			end
		end
	end

	if SilentAim.targetBots then
		local botsFolder = workspace:FindFirstChild("Bots")

		if botsFolder then
			for _, bot in ipairs(botsFolder:GetChildren()) do
				consider(bot, nil)
			end
		end
	end

	-- Anti-vehicle holders inside the FOV take priority over everyone else.
	local hasThreat = false

	for _, info in ipairs(candidates) do
		if info.threat then hasThreat = true break end
	end

	for _, info in ipairs(candidates) do
		if hasThreat and not info.threat then continue end

		if info.dist < closestDist then
			closest = info.model
			closestPart = info.part
			closestDist = info.dist
		end
	end

	return closest, closestPart
end

---Solve the launch direction that makes a projectile with drop reach the target.
---@param origin Vector3
---@param part BasePart
---@param speed number
---@param acceleration Vector3
---@return Vector3?
local function solveDirection(origin, part, speed, acceleration)
	if not speed or speed <= 0 then
		return nil
	end

	local targetPos = part.Position
	local targetVelocity = SilentAim.prediction and part.AssemblyLinearVelocity or Vector3.zero
	local flightTime = (targetPos - origin).Magnitude / speed
	local needed = targetPos - origin

	-- Iterate so flight time converges with the predicted position and bullet drop.
	for _ = 1, 4 do
		local aimPos = targetPos + targetVelocity * flightTime
		needed = aimPos - origin - 0.5 * acceleration * flightTime * flightTime
		flightTime = needed.Magnitude / speed
	end

	if needed.Magnitude < 1e-3 then
		return nil
	end

	return needed.Unit
end

local lastAimError = nil

---Remember (or clear) the redirected direction of a shot so the ServerBullet remote can match it.
---Gun bullets are keyed by bulletID. Tank shells carry no ID, so they are keyed by weapon name.
---@param data table
---@param direction Vector3?
local function rememberAim(data, direction)
	if data.bulletID then
		aimedDirections[data.bulletID] = direction
	elseif data.weaponName then
		tankDirections[data.weaponName] = direction and { direction = direction, stamp = os.clock() } or nil
	end
end

---Pop the redirected direction that belongs to a ServerBullet payload.
---@param payload any
---@return Vector3?
local function takeAimedDirection(payload)
	if type(payload) ~= "table" then
		return nil
	end

	local bulletId = payload[2]

	if bulletId ~= nil then
		local aimed = aimedDirections[bulletId]
		aimedDirections[bulletId] = nil
		return aimed
	end

	local weaponName = payload[1]
	local pending = weaponName ~= nil and tankDirections[weaponName]

	if not pending then
		return nil
	end

	tankDirections[weaponName] = nil

	-- A stale entry means its shot never reached the remote.
	if os.clock() - pending.stamp > 0.5 then
		return nil
	end

	return pending.direction
end

---Compute the redirected direction for our own bullet.
---@param origin Vector3
---@param data table
---@return Vector3?
local function getAimedDirection(origin, data)
	local _, targetPart = getClosestPlayer(origin)
	if not targetPart then
		return nil
	end

	-- Gravity must be a Vector3 or the drop math throws.
	local acceleration = data.shellGravity
	if typeof(acceleration) ~= "Vector3" then
		acceleration = Vector3.new(0, -workspace.Gravity / 2, 0)
	end

	local newDirection = solveDirection(origin, targetPart, data.shellSpeed, acceleration)
	if not newDirection then
		return nil
	end

	-- NaN is never equal to itself.
	local x, y, z = newDirection.X, newDirection.Y, newDirection.Z
	if x ~= x or y ~= y or z ~= z then
		return nil
	end

	return newDirection
end

---Replacement for ShootModule.fire. Never throws, so the gun's fire loop never dies.
---@param player Player
---@param origin Vector3
---@param direction Vector3
---@param data table
local function onFire(player, origin, direction, data, ...)
	if detached or not SilentAim.enabled or player ~= localPlayer then
		return originalFire(player, origin, direction, data, ...)
	end

	if type(data) ~= "table" or not VALID_SHELL_TYPES[data.shellType] or data.moverType or not (data.bulletID or data.vehicleName) then
		return originalFire(player, origin, direction, data, ...)
	end

	local success, newDirection = pcall(getAimedDirection, origin, data)

	-- Log each distinct error once so it can be fixed.
	if not success and newDirection ~= lastAimError then
		lastAimError = newDirection
		warn("SilentAim:", newDirection)
	end

	if not success or not newDirection then
		return originalFire(player, origin, direction, data, ...)
	end

	-- Remember the direction so the ServerBullet remote matches the local cast.
	rememberAim(data, newDirection)

	if pcall(originalFire, player, origin, newDirection, data, ...) then
		return
	end

	-- Redirected shot failed: shoot normally and let the server see the original direction.
	rememberAim(data, nil)
	return originalFire(player, origin, direction, data, ...)
end

---Hook ServerBullet so the server receives the same redirected direction.
local function hookServerBullet()
	local hook = newcclosure(function(self, ...)
		if detached or checkcaller() or getnamecallmethod() ~= "FireServer" or self ~= serverBullet then
			return oldNamecall(self, ...)
		end

		local args = table.pack(...)
		local aimed = takeAimedDirection(args[3])

		if not aimed then
			return oldNamecall(self, ...)
		end

		args[2] = aimed

		return oldNamecall(self, table.unpack(args, 1, args.n))
	end)

	pcall(setstackhidden, hook, true)
	oldNamecall = hookmetamethod(game, "__namecall", hook)
end

---Create the FOV circle as a ScreenGui so it renders on mobile too.
local function createFovCircle()
	fovGui = Instance.new("ScreenGui")
	fovGui.Name = "FovCircle"
	fovGui.IgnoreGuiInset = true
	fovGui.ResetOnSpawn = false
	fovGui.DisplayOrder = 999
	fovGui.Parent = gethui()

	fovFrame = Instance.new("Frame")
	fovFrame.AnchorPoint = Vector2.new(0.5, 0.5)
	fovFrame.BackgroundTransparency = 1
	fovFrame.Visible = false
	fovFrame.Parent = fovGui

	local corner = Instance.new("UICorner")
	corner.CornerRadius = UDim.new(1, 0)
	corner.Parent = fovFrame

	local stroke = Instance.new("UIStroke")
	stroke.Color = Color3.fromRGB(255, 255, 255)
	stroke.Thickness = 1.5
	stroke.Parent = fovFrame
end

---Run per-render-frame features: the FOV circle and vehicle flight.
---@param deltaTime number
local function updateFovCircle(deltaTime)
	local flySuccess, flyError = pcall(updateVehicleFly, deltaTime)

	-- Log each distinct fly error once.
	if not flySuccess and flyError ~= lastFlyError then
		lastFlyError = flyError
		warn("VehicleFly:", flyError)
	end

	local currentCamera = workspace.CurrentCamera
	if not (fovFrame and currentCamera) then
		return
	end

	fovFrame.Visible = SilentAim.enabled and SilentAim.showFov

	local center = getFovCenter(currentCamera)
	fovFrame.Position = UDim2.fromOffset(center.X, center.Y)
	fovFrame.Size = UDim2.fromOffset(SilentAim.fovRadius * 2, SilentAim.fovRadius * 2)
end

---Find the running ACS_Framework gun script that belongs to our character.
---@return LocalScript?
local function findFramework()
	if frameworkScript and frameworkScript.Parent then
		return frameworkScript
	end

	frameworkScript = nil

	-- Throttle the scan since getrunningscripts is expensive.
	local now = os.clock()
	if now - lastFrameworkScan < 1 then
		return nil
	end

	lastFrameworkScan = now

	local character = localPlayer.Character
	if not character then
		return nil
	end

	for _, runningScript in ipairs(getrunningscripts()) do
		if runningScript.Name == "ACS_Framework" and runningScript:IsDescendantOf(character) then
			frameworkScript = runningScript
			return runningScript
		end
	end

	return nil
end

---Read the original value of a weapon setting, even if we already overrode it.
---@param settings table
---@param key string
---@return any
local function readOriginal(settings, key)
	local saved = originalSettings[settings]
	local original = saved and saved[key]

	if original == nil then
		return settings[key]
	end

	if original == UNSET then
		return nil
	end

	return original
end

---Remember the original value of a weapon setting, then override it.
---@param settings table
---@param key string
---@param value any
local function overrideSetting(settings, key, value)
	local saved = originalSettings[settings]

	if not saved then
		saved = {}
		originalSettings[settings] = saved
	end

	if saved[key] == nil then
		local current = settings[key]
		saved[key] = current == nil and UNSET or current
	end

	settings[key] = value
end

---Put a weapon setting back to what the game had.
---@param settings table
---@param key string
local function releaseSetting(settings, key)
	local saved = originalSettings[settings]
	if not (saved and saved[key] ~= nil) then
		return
	end

	local original = saved[key]
	saved[key] = nil

	if original == UNSET then
		settings[key] = nil
	else
		settings[key] = original
	end
end

---Override a setting while enabled and restore it otherwise.
---@param settings table
---@param key string
---@param enabled boolean
---@param value any
local function applySetting(settings, key, enabled, value)
	if enabled then
		overrideSetting(settings, key, value)
	else
		releaseSetting(settings, key)
	end
end

---Replacement for the gun script's Recoil function.
local function noRecoil() end

---Forget the cached gun so it is rebuilt on the next frame.
local function clearGunCache()
	table.clear(gunCache)
end

---Restore every weapon setting and function we changed.
local function restoreGunMods()
	-- Bring the boosted magazine back down to the real capacity.
	local shoot, ammoIndex = gunCache.shoot, gunCache.ammoIndex
	local settings = shoot and gunCache.settingsIndex and debug.getupvalue(shoot, gunCache.settingsIndex)

	if shoot and ammoIndex and type(settings) == "table" and type(settings.Ammo) == "number" then
		pcall(function()
			local current = debug.getupvalue(shoot, ammoIndex)

			if type(current) == "number" and current > settings.Ammo then
				debug.setupvalue(shoot, ammoIndex, settings.Ammo)
			end
		end)
	end

	table.clear(gunCache)

	for settings, saved in pairs(originalSettings) do
		for key in pairs(saved) do
			releaseSetting(settings, key)
		end
	end

	for env, original in pairs(originalRecoils) do
		env.Recoil = original
	end

	table.clear(originalRecoils)
end

---Tell the user the state of the gun hook once per change.
---Each message also has its own cooldown, so a status that flips back and forth
---while weapons are swapped is shown once instead of on every flip.
---@param text string
local function setGunStatus(text)
	if text == gunStatus then
		return
	end

	gunStatus = text

	local now = os.clock()
	local shownAt = gunStatusShownAt[text]

	if shownAt and now - shownAt < GUN_STATUS_COOLDOWN then
		return
	end

	gunStatusShownAt[text] = now

	if menuWindow then
		menuWindow:Notify({ Title = "Gun Mods", Content = text, Duration = 4 })
	end
end

---Check if any gun mod is currently turned on.
---@return boolean
local function anyGunModEnabled()
	return SilentAim.infiniteAmmo
		or SilentAim.rapidFire
		or SilentAim.noRecoil
		or SilentAim.noSpread
		or SilentAim.forceAuto
		or SilentAim.bulletSpeedMultiplier > 1
end

---Read the settings table out of a Shoot closure by shape.
---@param shoot function
---@return table?, table?
local function readShoot(shoot)
	local success, upvalues = pcall(debug.getupvalues, shoot)
	if not success then
		return nil, nil, nil
	end

	for index, value in pairs(upvalues) do
		if type(value) == "table" and type(rawget(value, "ShootRate")) == "number" then
			return upvalues, value, index
		end
	end

	return upvalues, nil, nil
end

---Find the Shoot closure of the equipped gun, first through the script env then through the GC.
---@return function?, table?
local function findShoot()
	local framework = findFramework()

	if framework then
		local success, env = pcall(getsenv, framework)
		local shoot = success and env and env.Shoot

		if type(shoot) == "function" then
			return shoot, env
		end
	end

	-- Cached closure from the GC scan is still good while it holds a settings table.
	if fallbackShoot then
		local _, settings = readShoot(fallbackShoot)

		if settings then
			return fallbackShoot, nil
		end

		fallbackShoot = nil
	end

	local now = os.clock()
	if now - lastShootScan < 1 then
		return nil, nil
	end

	lastShootScan = now

	local success, results = pcall(filtergc, "function", { Name = "Shoot", IgnoreExecutor = true }, false)
	if not (success and type(results) == "table") then
		return nil, nil
	end

	for _, candidate in ipairs(results) do
		local _, settings = readShoot(candidate)

		if settings then
			fallbackShoot = candidate
			return candidate, nil
		end
	end

	return nil, nil
end

---Get the settings table of the equipped tool straight from its ACS_Settings module.
---@return table?
local function findToolSettings()
	local character = localPlayer.Character
	local tool = character and character:FindFirstChildOfClass("Tool")
	local module = tool and tool:FindFirstChild("ACS_Settings")

	if not module then
		return nil
	end

	local cached = toolSettingsCache[module]
	if cached then
		return cached
	end

	setthreadidentity(2)
	local success, result = pcall(require, module)
	setthreadidentity(8)

	if success and type(result) == "table" then
		toolSettingsCache[module] = result
		return result
	end

	return nil
end

---Apply the weapon setting mods to a settings table.
---@param settings table
local function applySettingMods(settings)
	applySetting(settings, "ShootRate", SilentAim.rapidFire, SilentAim.fireRate)
	applySetting(settings, "ShootType", SilentAim.forceAuto and settings.Type == "Gun", 3)

	-- Zero the recoil ranges on the live settings so every gun stays still, even without the script env.
	applySetting(settings, "camRecoil", SilentAim.noRecoil, ZERO_CAM_RECOIL)
	applySetting(settings, "gunRecoil", SilentAim.noRecoil, ZERO_GUN_RECOIL)

	local baseSpeed = readOriginal(settings, "MuzzleVelocity")
	local boosted = type(baseSpeed) == "number" and SilentAim.bulletSpeedMultiplier > 1
	applySetting(settings, "MuzzleVelocity", boosted, boosted and baseSpeed * SilentAim.bulletSpeedMultiplier or nil)
end

---Apply all gun mods by editing the live Shoot closure, script env and weapon settings.
---Everything expensive is cached per gun, so the per-frame cost is a couple of upvalue reads.
local function updateGunMods()
	if detached then
		return
	end

	local now = os.clock()

	-- Rebuild the cache only when the gun script changed or the cached closure died.
	local cacheValid = gunCache.shoot and frameworkScript and frameworkScript.Parent and gunCache.framework == frameworkScript

	if not cacheValid then
		if gunCache.shoot then
			clearGunCache()
		end

		local shoot, env = findShoot()
		local upvalues, settings, settingsIndex = nil, nil, nil

		if shoot then
			upvalues, settings, settingsIndex = readShoot(shoot)
		end

		-- Without the gun script we can still edit the weapon settings module.
		if not settings then
			if now - lastSettingsApply >= 0.1 then
				lastSettingsApply = now
				settings = findToolSettings()

				if settings then
					applySettingMods(settings)

					if anyGunModEnabled() then
						setGunStatus("Gun script not found. Only fire rate, auto and bullet speed work.")
					end
				end
			end

			return
		end

		-- Discover by shape: ammo is the only number, CreateBullet the only function.
		local ammoIndex, createBullet = nil, nil

		for index, value in pairs(upvalues) do
			if type(value) == "number" then
				ammoIndex = index
			elseif type(value) == "function" then
				local name = debug.info(value, "n")

				if name == "CreateBullet" or not createBullet then
					createBullet = value
				end
			end
		end

		gunCache.shoot = shoot
		gunCache.env = env
		gunCache.settingsIndex = settingsIndex
		gunCache.ammoIndex = ammoIndex
		gunCache.createBullet = createBullet
		gunCache.framework = frameworkScript

		if anyGunModEnabled() then
			setGunStatus("Gun hooked.")
		end
	end

	local shoot, env = gunCache.shoot, gunCache.env

	-- Re-read the settings table every call: the Shoot closure is shared across the
	-- whole life, but this upvalue slot gets reassigned to a new table every time the
	-- player equips a different weapon, so a cached table reference goes stale.
	local settings = debug.getupvalue(shoot, gunCache.settingsIndex)

	if type(settings) ~= "table" then
		clearGunCache()
		return
	end

	-- Recoil is a global of the gun script so it can be swapped on the env.
	if env then
		if SilentAim.noRecoil then
			if originalRecoils[env] == nil and type(env.Recoil) == "function" then
				originalRecoils[env] = env.Recoil
				env.Recoil = noRecoil
			end
		elseif originalRecoils[env] ~= nil then
			env.Recoil = originalRecoils[env]
			originalRecoils[env] = nil
		end
	end

	-- Spread lives in number upvalues of CreateBullet. Zero them once per closure only.
	local createBullet = gunCache.createBullet

	if SilentAim.noSpread and createBullet and not spreadDone[createBullet] then
		spreadDone[createBullet] = true

		local gotBullet, bulletUpvalues = pcall(debug.getupvalues, createBullet)

		if gotBullet then
			for index, value in pairs(bulletUpvalues) do
				if type(value) == "number" and value ~= 0 then
					debug.setupvalue(createBullet, index, 0)
				end
			end
		end
	end

	-- Keep the magazine far above capacity so the gun never reaches reload, even at 1 round.
	local ammoIndex = gunCache.ammoIndex

	if ammoIndex then
		local current = debug.getupvalue(shoot, ammoIndex)
		local capacity = settings.Ammo

		if type(current) == "number" and type(capacity) == "number" then
			if SilentAim.infiniteAmmo then
				if current < INFINITE_AMMO / 2 then
					debug.setupvalue(shoot, ammoIndex, INFINITE_AMMO)
				end
			elseif current > capacity then
				debug.setupvalue(shoot, ammoIndex, capacity)
			end
		end
	elseif SilentAim.infiniteAmmo then
		setGunStatus("Gun hooked but ammo slot not found.")
	end

	-- Weapon settings only need refreshing a few times per second.
	if now - lastSettingsApply >= 0.1 then
		lastSettingsApply = now

		-- Jams cause the reload hitch, so disable them while the mods are on.
		applySetting(settings, "CanBreak", SilentAim.infiniteAmmo or SilentAim.rapidFire, false)

		if SilentAim.infiniteAmmo and settings.Jammed then
			settings.Jammed = false
		end

		applySettingMods(settings)
	end
end

---Get the weapon list of the tank a seat belongs to, straight from its Params.Config module.
---The tank script keeps these exact tables, so editing them changes what it enforces.
---@param seat Seat
---@return table[]?
local function findTankWeapons(seat)
	local listName = TANK_SEATS[seat.Name]
	local vehicle = listName and seat:FindFirstAncestorOfClass("Model")
	local params = vehicle and vehicle:FindFirstChild("Params")
	local module = params and params:FindFirstChild("Config")

	if not (module and module:IsA("ModuleScript")) then
		return nil
	end

	local config = tankConfigCache[module]

	if not config then
		setthreadidentity(2)
		local success, result = pcall(require, module)
		setthreadidentity(8)

		if not (success and type(result) == "table") then
			return nil
		end

		config = result
		tankConfigCache[module] = config
	end

	local list = config[listName]
	return type(list) == "table" and list or nil
end

---Apply the tank gun mods to every weapon of the seated tank.
---Ammo is refilled each frame because the shoot function decrements it right after firing.
---@param now number
local function updateTankMods(now)
	local character = localPlayer.Character
	local humanoid = character and character:FindFirstChildOfClass("Humanoid")
	local seat = humanoid and humanoid.SeatPart

	if seat ~= tankSeat then
		tankSeat = seat
		tankWeapons = seat and findTankWeapons(seat) or nil
	end

	local weapons = tankWeapons
	if not weapons then
		return
	end

	for _, weapon in ipairs(weapons) do
		local ammo, capacity = weapon.Ammo, weapon.AmmoInGun

		if SilentAim.tankInfiniteAmmo then
			if type(ammo) == "number" and ammo < INFINITE_AMMO / 2 then
				weapon.Ammo = INFINITE_AMMO
			end

			-- Cancels a reload that started before the mod was switched on.
			weapon.IsReloading = false
		elseif type(ammo) == "number" and type(capacity) == "number" and ammo > capacity then
			weapon.Ammo = capacity
		end
	end

	-- Weapon settings only need refreshing a few times per second.
	if now - lastTankApply < 0.1 then
		return
	end

	lastTankApply = now

	for _, weapon in ipairs(weapons) do
		local baseRate = readOriginal(weapon, "ShootRate")
		local rapid = SilentAim.tankRapidFire and type(baseRate) == "number" and SilentAim.tankFireRate > baseRate
		applySetting(weapon, "ShootRate", rapid, SilentAim.tankFireRate)

		applySetting(weapon, "FireMode", SilentAim.tankFullAuto, "Auto")
		applySetting(weapon, "ReloadTime", SilentAim.tankInstantReload, 0.1)

		-- Without the impulse a full-auto cannon never shoves the tank off its aim.
		applySetting(weapon, "ShotImpulse", SilentAim.tankNoImpulse, nil)

		local baseSpeed = readOriginal(weapon, "MuzzleVelocity")
		local boosted = type(baseSpeed) == "number" and SilentAim.tankShellSpeedMultiplier > 1
		applySetting(weapon, "MuzzleVelocity", boosted, boosted and baseSpeed * SilentAim.tankShellSpeedMultiplier or nil)
	end
end

---Bring the tank magazines back to their real capacity and forget the seated tank.
local function restoreTankMods()
	if tankWeapons then
		for _, weapon in ipairs(tankWeapons) do
			local ammo, capacity = weapon.Ammo, weapon.AmmoInGun

			if type(ammo) == "number" and type(capacity) == "number" and ammo > capacity then
				weapon.Ammo = capacity
			end
		end
	end

	tankSeat = nil
	tankWeapons = nil
end

---Remove every ESP highlight.
local function clearEsp()
	for model, highlight in pairs(espHighlights) do
		highlight:Destroy()
		espHighlights[model] = nil
	end

	if espFolder then
		espFolder:Destroy()
		espFolder = nil
	end
end

---Highlight enemy players (red) and NPCs (orange).
local function updateEsp()
	if not SilentAim.esp then
		if espFolder then
			clearEsp()
		end

		return
	end

	if not espFolder then
		espFolder = Instance.new("Folder")
		espFolder.Name = "Esp"
		espFolder.Parent = gethui()
	end

	local seen = {}

	---Create or refresh the highlight of a valid enemy.
	---@param model Model?
	---@param player Player?
	local function mark(model, player)
		if not model or model == localPlayer.Character then return end
		if SilentAim.teamCheck and isTeammate(model, player) then return end
		if model:GetAttribute("Deployed") == false then return end

		local humanoid = model:FindFirstChildOfClass("Humanoid")
		if not (humanoid and humanoid.Health > 0) then return end

		seen[model] = true

		local highlight = espHighlights[model]
		if not highlight then
			highlight = Instance.new("Highlight")
			highlight.Adornee = model
			highlight.FillTransparency = 0.6
			highlight.DepthMode = Enum.HighlightDepthMode.AlwaysOnTop
			highlight.Parent = espFolder
			espHighlights[model] = highlight
		end

		local color = player and Color3.fromRGB(255, 60, 60) or Color3.fromRGB(255, 170, 40)
		highlight.FillColor = color
		highlight.OutlineColor = color
	end

	for _, player in ipairs(playersService:GetPlayers()) do
		if player ~= localPlayer then
			mark(player.Character, player)
		end
	end

	local botsFolder = workspace:FindFirstChild("Bots")

	if botsFolder then
		for _, bot in ipairs(botsFolder:GetChildren()) do
			mark(bot, nil)
		end
	end

	for model, highlight in pairs(espHighlights) do
		if not seen[model] then
			highlight:Destroy()
			espHighlights[model] = nil
		end
	end
end

---Collect event pumpkins the same way the game does, one at a time.
local function updatePumpkins()
	if not SilentAim.autoPumpkin or not pumpkinHit then
		return
	end

	local now = os.clock()
	if now - lastPumpkinTime < 0.2 then
		return
	end

	for _, pumpkin in ipairs(collectionService:GetTagged("Pumpkin")) do
		local pumpkinId = pumpkin:GetAttribute("PumpkinId")

		if pumpkinId and not collectedPumpkins[pumpkinId] then
			collectedPumpkins[pumpkinId] = true
			lastPumpkinTime = now
			pumpkinHit:FireServer(pumpkinId)
			return
		end
	end
end

---Create the on-screen flight pads. Tap a button to latch it, hold to hold it. Turn pad only shows with Auto Face off.
local function createFlyGui()
	flyGui = Instance.new("ScreenGui")
	flyGui.Name = "VehicleFly"
	flyGui.IgnoreGuiInset = true
	flyGui.ResetOnSpawn = false
	-- Above the game's own touch HUD (weapon/fire buttons), or it renders underneath them.
	flyGui.DisplayOrder = 2147483647
	flyGui.Enabled = false
	flyGui.Parent = gethui()

	local THICK, LONG, MARGIN, GAP, HEIGHT, TAP = 76, 156, 24, 16, 0.5, 0.3
	local IDLE_FILL, LIT_FILL = Color3.fromRGB(14, 16, 22), Color3.fromRGB(236, 239, 246)
	local IDLE_ICON, LIT_ICON = Color3.fromRGB(214, 219, 231), Color3.fromRGB(14, 16, 22)
	local PRESS_TWEEN = TweenInfo.new(0.1, Enum.EasingStyle.Quad, Enum.EasingDirection.Out)
	local OPPOSITE = { up = "down", down = "up", left = "right", right = "left" }

	-- Every segment registers a clear callback so a hidden pad or an opposite press never leaves a button lit.
	local clearers = {}

	local function isPress(input)
		return input.UserInputType == Enum.UserInputType.Touch or input.UserInputType == Enum.UserInputType.MouseButton1
	end

	---Draw a chevron out of two rounded bars. Rotation 0 points up.
	local function makeChevron(parent, rotation)
		local holder = Instance.new("Frame")
		holder.AnchorPoint = Vector2.new(0.5, 0.5)
		holder.Position = UDim2.fromScale(0.5, 0.5)
		holder.Size = UDim2.fromOffset(20, 20)
		holder.BackgroundTransparency = 1
		holder.Rotation = rotation
		holder.ZIndex = 10002
		holder.Parent = parent
		Instance.new("UIScale", holder).Scale = 1.5

		local bars = {}

		for _, side in ipairs({ -1, 1 }) do
			local bar = Instance.new("Frame")
			bar.AnchorPoint = Vector2.new(0.5, 0.5)
			bar.Position = UDim2.fromOffset(10 + side * 4.6, 10.1)
			bar.Size = UDim2.fromOffset(13, 3)
			bar.Rotation = side * 45
			bar.BackgroundColor3 = IDLE_ICON
			bar.BorderSizePixel = 0
			bar.ZIndex = 10002
			bar.Parent = holder
			Instance.new("UICorner", bar).CornerRadius = UDim.new(1, 0)
			table.insert(bars, bar)
		end

		return bars
	end

	local function makePad(xOffset, vertical)
		local pad = Instance.new("Frame")
		pad.AnchorPoint = Vector2.new(0, 0.5)
		pad.Position = UDim2.new(0, xOffset, HEIGHT, 0)
		pad.Size = vertical and UDim2.fromOffset(THICK, LONG) or UDim2.fromOffset(LONG, THICK)
		pad.BackgroundColor3 = IDLE_FILL
		pad.BackgroundTransparency = 0.28
		pad.BorderSizePixel = 0
		pad.ZIndex = 10000
		pad.Parent = flyGui
		Instance.new("UICorner", pad).CornerRadius = UDim.new(0, 26)

		local stroke = Instance.new("UIStroke")
		stroke.Color = Color3.fromRGB(255, 255, 255)
		stroke.Transparency = 0.9
		stroke.Parent = pad

		return pad
	end

	---One half of a capsule: hit area, inset light and chevron. Tap latches, hold holds.
	local function makeSegment(pad, vertical, index, rotation, key)
		local segment = Instance.new("TextButton")
		segment.AutoButtonColor = false
		segment.Text = ""
		segment.BackgroundTransparency = 1
		segment.BorderSizePixel = 0
		segment.ZIndex = 10001
		segment.Size = vertical and UDim2.fromScale(1, 0.5) or UDim2.fromScale(0.5, 1)
		segment.Position = vertical and UDim2.fromScale(0, (index - 1) * 0.5) or UDim2.fromScale((index - 1) * 0.5, 0)
		segment.Parent = pad

		local light = Instance.new("Frame")
		light.AnchorPoint = Vector2.new(0.5, 0.5)
		light.Position = UDim2.fromScale(0.5, 0.5)
		light.Size = UDim2.new(1, -8, 1, -8)
		light.BackgroundColor3 = LIT_FILL
		light.BackgroundTransparency = 1
		light.BorderSizePixel = 0
		light.ZIndex = 10001
		light.Parent = segment
		Instance.new("UICorner", light).CornerRadius = UDim.new(0, 20)

		local bars = makeChevron(segment, rotation)
		local mode, pressedAt, swallow = 0, 0, false -- mode: 0 idle, 1 held, 2 latched

		local function setPressed(pressed)
			flyHeld[key] = pressed
			tweenService:Create(light, PRESS_TWEEN, { BackgroundTransparency = pressed and 0 or 1 }):Play()

			for _, bar in ipairs(bars) do
				tweenService:Create(bar, PRESS_TWEEN, { BackgroundColor3 = pressed and LIT_ICON or IDLE_ICON }):Play()
			end
		end

		clearers[key] = function()
			mode, swallow = 0, false
			setPressed(false)
		end

		segment.InputBegan:Connect(function(input)
			if not isPress(input) then
				return
			end

			if mode == 2 then
				-- Tapping a latched button turns it off.
				mode, swallow = 0, true
				setPressed(false)
				return
			end

			clearers[OPPOSITE[key]]()
			mode, pressedAt, swallow = 1, os.clock(), false
			setPressed(true)
		end)

		segment.InputEnded:Connect(function(input)
			if not isPress(input) then
				return
			end

			if swallow then
				swallow = false
			elseif mode == 1 then
				if os.clock() - pressedAt < TAP then
					mode = 2
				else
					mode = 0
					setPressed(false)
				end
			end
		end)
	end

	local altitudePad = makePad(MARGIN, true)
	makeSegment(altitudePad, true, 1, 0, "up")
	makeSegment(altitudePad, true, 2, 180, "down")

	flyTurnPad = makePad(MARGIN + THICK + GAP, false)
	makeSegment(flyTurnPad, false, 1, 270, "left")
	makeSegment(flyTurnPad, false, 2, 90, "right")

	-- A finger can be lifted while the pad is hidden, so clear every light when it closes.
	flyGui:GetPropertyChangedSignal("Enabled"):Connect(function()
		if not flyGui.Enabled then
			for _, clear in pairs(clearers) do
				clear()
			end
		end
	end)
end

---Put the vehicle back to normal and drop the fly state.
local function stopVehicleFly()
	local state = flyState
	flyState = nil

	for key in pairs(flyHeld) do
		flyHeld[key] = false
	end

	if not state then
		return
	end

	for part, snapshot in pairs(state.parts) do
		if part.Parent then
			part.CanCollide = snapshot.collide
		end
	end

	for constraint, actuator in pairs(state.actuators) do
		if constraint.Parent then
			constraint.ActuatorType = actuator
		end
	end
end

---Cache the vehicle parts, switch off its wheel motors and let it pass through the world.
---@param seat VehicleSeat
---@return table?
local function startVehicleFly(seat)
	local model = seat:FindFirstAncestorOfClass("Model")
	if not model then
		return nil
	end

	local parts, actuators = {}, {}

	for _, descendant in ipairs(model:GetDescendants()) do
		if descendant:IsA("BasePart") then
			-- Stay unanchored so our network ownership replicates the new position to the server.
			parts[descendant] = { collide = descendant.CanCollide }
			descendant.CanCollide = false
		elseif descendant:IsA("HingeConstraint") and descendant.ActuatorType == Enum.ActuatorType.Motor then
			-- Wheel motors torque the chassis, so turn them off while flying.
			actuators[descendant] = descendant.ActuatorType
			descendant.ActuatorType = Enum.ActuatorType.None
		end
	end

	local pivot = model:GetPivot()

	-- Position and heading live here; every part is anchored, so physics never touches them.
	return {
		seat = seat,
		model = model,
		parts = parts,
		actuators = actuators,
		velocity = Vector3.zero,
		position = pivot.Position,
		heading = 0,
		baseRotation = pivot - pivot.Position,
	}
end

---Fly the seated vehicle toward where the camera looks. The stick moves, the buttons turn.
---@param deltaTime number
function updateVehicleFly(deltaTime)
	local character = localPlayer.Character
	local humanoid = character and character:FindFirstChildOfClass("Humanoid")
	local seat = humanoid and humanoid.SeatPart
	local camera = workspace.CurrentCamera

	local valid = SilentAim.vehicleFly and camera and seat and seat:IsA("VehicleSeat") and VEHICLE_SEATS[seat.Name]

	-- Buttons only show while seated in a supported vehicle with Vehicle Fly on.
	if flyGui then
		flyGui.Enabled = valid and userInputService.TouchEnabled and true or false

		if flyTurnPad then
			flyTurnPad.Visible = not SilentAim.vehicleFlyAutoFace
		end
	end

	if flyState and (not valid or flyState.seat ~= seat or not flyState.model.Parent) then
		stopVehicleFly()
	end

	if not valid then
		return
	end

	if not flyState then
		flyState = startVehicleFly(seat)

		if not flyState then
			return
		end
	end

	-- Stick forward goes where the camera looks, so looking up climbs.
	local look, right = camera.CFrame.LookVector, camera.CFrame.RightVector
	local throttle, steer = seat.ThrottleFloat, seat.SteerFloat
	local vertical = (flyHeld.up and 1 or 0) - (flyHeld.down and 1 or 0)
	local turn = (flyHeld.left and 1 or 0) - (flyHeld.right and 1 or 0)

	if userInputService:IsKeyDown(Enum.KeyCode.E) then
		vertical = vertical + 1
	end

	if userInputService:IsKeyDown(Enum.KeyCode.Q) then
		vertical = vertical - 1
	end

	if userInputService:IsKeyDown(Enum.KeyCode.Z) then
		turn = turn + 1
	end

	if userInputService:IsKeyDown(Enum.KeyCode.X) then
		turn = turn - 1
	end

	local input = look * throttle + right * steer + Vector3.yAxis * math.clamp(vertical, -1, 1)

	-- Fall back to the humanoid move direction if the seat axes read zero.
	if throttle == 0 and steer == 0 and humanoid.MoveDirection.Magnitude > 0 then
		input = input + humanoid.MoveDirection
	end

	if input.Magnitude > 1 then
		input = input.Unit
	end

	local state = flyState
	local maxTurn = math.rad(SilentAim.vehicleFlyTurnSpeed) * deltaTime
	local target = input * SilentAim.vehicleFlySpeed

	-- Brake harder than we accelerate so letting go of the stick stops the vehicle quickly.
	local rate = input.Magnitude > 0 and FLY_ACCEL_RATE or FLY_ACCEL_RATE * 2
	state.velocity = state.velocity:Lerp(target, 1 - math.exp(-rate * deltaTime))
	state.position = state.position + state.velocity * deltaTime
	state.heading = state.heading + math.clamp(turn, -1, 1) * maxTurn

	-- Auto Face: swing the nose toward where the camera looks, so no turn buttons are needed.
	if SilentAim.vehicleFlyAutoFace and Vector2.new(look.X, look.Z).Magnitude > 0.05 then
		local forward = seat.CFrame.LookVector
		local diff = math.atan2(forward.Z * look.X - forward.X * look.Z, forward.X * look.X + forward.Z * look.Z)
		state.heading = state.heading + math.clamp(diff * (1 - math.exp(-8 * deltaTime)), -maxTurn, maxTurn)
	end

	state.model:PivotTo(CFrame.new(state.position) * CFrame.Angles(0, state.heading, 0) * state.baseRotation)

	-- Cancel physics motion so gravity and leftover velocity never drag the vehicle off the path.
	for part in pairs(state.parts) do
		if part.Parent then
			part.AssemblyLinearVelocity = Vector3.zero
			part.AssemblyAngularVelocity = Vector3.zero
		end
	end
end

---Run all per-frame features.
---@param deltaTime number
local function onHeartbeat(deltaTime)
	if detached then
		return
	end

	updateGunMods()

	local tankSuccess, tankError = pcall(updateTankMods, os.clock())

	-- Log each distinct tank error once.
	if not tankSuccess and tankError ~= lastTankError then
		lastTankError = tankError
		warn("TankMods:", tankError)
	end

	updatePumpkins()

	espTimer = espTimer + deltaTime
	if espTimer >= 0.5 then
		espTimer = 0
		updateEsp()
	end
end

---Toggle the game's own infinite reserve ammo flag.
---@param value boolean
local function setInfiniteReserve(value)
	if not gameConfig then
		return
	end

	gameConfig.InfiniteAmmo = value and true or originalInfiniteAmmo
end

---Build the SpectreUI menu.
local function createMenu()
	local response = request({ Url = UI_URL, Method = "GET" })
	assert(response and response.Success, "Failed to load UI.")

	local UI = loadstring(response.Body)()
	local Library = UI.SpectreUI

	local Window = Library:CreateWindow({
		Brand = { Title = "Spectre", Accent = "Ware", Subtitle = "GROUND WAR", Icon = "crosshair" },
		Theme = "Midnight",
		ToggleKey = Enum.KeyCode.RightShift,
	})

	menuWindow = Window

	local AimTab = Window:CreateTab({ Name = "Aim", Icon = "crosshair" })
	local GunTab = Window:CreateTab({ Name = "Gun", Icon = "zap" })
	local VisualsTab = Window:CreateTab({ Name = "Visuals", Icon = "eye" })
	local VehicleTab = Window:CreateTab({ Name = "Vehicle", Icon = "car" })
	local MiscTab = Window:CreateTab({ Name = "Misc", Icon = "sparkles" })

	-- Aim tab: everything that decides where the bullet goes.
	local Main = AimTab:CreateSection({ Name = "Silent Aim" })
	Main:CreateToggle({
		Name = "Enabled", Default = false, Flag = "SilentAimEnabled",
		Callback = function(value) SilentAim.enabled = value end,
	})
	Main:CreateDropdown({
		Name = "Target Part", Options = TARGET_PARTS, Default = SilentAim.targetPartName, Flag = "SilentAimPart",
		Callback = function(value) SilentAim.targetPartName = value end,
	})
	Main:CreateToggle({
		Name = "Prediction", Tooltip = "Leads moving targets and compensates bullet drop.",
		Default = SilentAim.prediction, Flag = "SilentAimPredict",
		Callback = function(value) SilentAim.prediction = value end,
	})

	local Targets = AimTab:CreateSection({ Name = "Targets" })
	Targets:CreateToggle({
		Name = "Target Players", Default = SilentAim.targetPlayers, Flag = "SilentAimPlayers",
		Callback = function(value) SilentAim.targetPlayers = value end,
	})
	Targets:CreateToggle({
		Name = "Target NPCs", Default = SilentAim.targetBots, Flag = "SilentAimBots",
		Callback = function(value) SilentAim.targetBots = value end,
	})
	Targets:CreateToggle({
		Name = "Threat First", Tooltip = "Enemies holding RPG/AT launchers are targeted before anyone else.",
		Default = SilentAim.threatFirst, Flag = "SilentAimThreat",
		Callback = function(value) SilentAim.threatFirst = value end,
	})
	Targets:CreateToggle({
		Name = "Team Check", Default = SilentAim.teamCheck, Flag = "SilentAimTeam",
		Callback = function(value) SilentAim.teamCheck = value end,
	})
	Targets:CreateToggle({
		Name = "Wall Check", Default = SilentAim.wallCheck, Flag = "SilentAimWall",
		Callback = function(value) SilentAim.wallCheck = value end,
	})

	local Fov = AimTab:CreateSection({ Name = "FOV" })
	Fov:CreateToggle({
		Name = "Show FOV", Default = SilentAim.showFov, Flag = "SilentAimShowFov",
		Callback = function(value) SilentAim.showFov = value end,
	})
	Fov:CreateSlider({
		Name = "Radius", Min = 50, Max = 500, Default = SilentAim.fovRadius, Increment = 10, Flag = "SilentAimRadius",
		Callback = function(value) SilentAim.fovRadius = value end,
	})
	Fov:CreateDropdown({
		Name = "FOV Center", Tooltip = "Mouse is PC only. Mobile always uses the screen center.",
		Options = FOV_CENTERS, Default = SilentAim.fovCenter, Flag = "SilentAimCenter",
		Callback = function(value) SilentAim.fovCenter = value end,
	})

	-- Gun tab: ammo and fire rate together, handling and projectile tweaks together.
	local Ammo = GunTab:CreateSection({ Name = "Ammo & Fire Rate" })
	Ammo:CreateToggle({
		Name = "Infinite Ammo", Tooltip = "Magazine never runs out, no reloads.",
		Default = false, Flag = "InfiniteAmmo",
		Callback = function(value)
			SilentAim.infiniteAmmo = value
			setInfiniteReserve(value)
		end,
	})
	Ammo:CreateToggle({
		Name = "Rapid Fire", Default = false, Flag = "RapidFire",
		Callback = function(value) SilentAim.rapidFire = value end,
	})
	Ammo:CreateSlider({
		Name = "Fire Rate", Min = 600, Max = 10000, Default = SilentAim.fireRate, Increment = 100, Suffix = " RPM",
		Flag = "FireRate",
		Callback = function(value) SilentAim.fireRate = value end,
	})

	local Handling = GunTab:CreateSection({ Name = "Handling" })
	Handling:CreateToggle({
		Name = "No Recoil", Default = true, Flag = "NoRecoil",
		Callback = function(value) SilentAim.noRecoil = value end,
	})
	Handling:CreateToggle({
		Name = "No Spread", Tooltip = "Re-equip the gun after turning it off.", Default = false, Flag = "NoSpread",
		Callback = function(value) SilentAim.noSpread = value end,
	})
	Handling:CreateToggle({
		Name = "Force Auto", Tooltip = "Hold to fire with semi guns.", Default = false, Flag = "ForceAuto",
		Callback = function(value) SilentAim.forceAuto = value end,
	})
	Handling:CreateSlider({
		Name = "Bullet Speed", Min = 1, Max = 10, Default = 1, Increment = 1, Suffix = "x", Flag = "BulletSpeed",
		Callback = function(value) SilentAim.bulletSpeedMultiplier = value end,
	})

	-- Visuals tab.
	local Esp = VisualsTab:CreateSection({ Name = "ESP" })
	Esp:CreateToggle({
		Name = "ESP", Tooltip = "Players are red, NPCs are orange.", Default = false, Flag = "Esp",
		Callback = function(value) SilentAim.esp = value end,
	})

	-- Vehicle tab: the toggle and both speed sliders belong together.
	local Fly = VehicleTab:CreateSection({ Name = "Vehicle Fly" })
	Fly:CreateToggle({
		Name = "Vehicle Fly", Tooltip = "Stick moves toward the camera. Tap a button to latch up/down, hold to hold. E/Q up/down, Z/X turn.",
		Default = false, Flag = "VehicleFly",
		Callback = function(value) SilentAim.vehicleFly = value end,
	})
	Fly:CreateToggle({
		Name = "Auto Face Camera", Tooltip = "The vehicle turns toward where the camera looks, so you only need the stick and the camera. Turn off for the manual turn buttons.",
		Default = true, Flag = "VehicleFlyAutoFace",
		Callback = function(value) SilentAim.vehicleFlyAutoFace = value end,
	})
	Fly:CreateSlider({
		Name = "Fly Speed", Min = 20, Max = 400, Default = SilentAim.vehicleFlySpeed, Increment = 10, Flag = "VehicleFlySpeed",
		Callback = function(value) SilentAim.vehicleFlySpeed = value end,
	})
	Fly:CreateSlider({
		Name = "Turn Speed", Min = 30, Max = 240, Default = SilentAim.vehicleFlyTurnSpeed, Increment = 10, Suffix = " deg/s",
		Flag = "VehicleFlyTurn",
		Callback = function(value) SilentAim.vehicleFlyTurnSpeed = value end,
	})

	local Tank = VehicleTab:CreateSection({ Name = "Tank Gun" })
	Tank:CreateToggle({
		Name = "Infinite Ammo", Tooltip = "Cannon and coax never run dry and never reload.",
		Default = false, Flag = "TankInfiniteAmmo",
		Callback = function(value) SilentAim.tankInfiniteAmmo = value end,
	})
	Tank:CreateToggle({
		Name = "Full Auto", Tooltip = "Hold fire and the cannon keeps shooting every frame.",
		Default = false, Flag = "TankFullAuto",
		Callback = function(value) SilentAim.tankFullAuto = value end,
	})
	Tank:CreateToggle({
		Name = "Rapid Fire", Tooltip = "Raises the fire rate of slower guns such as the coax and APC cannon.",
		Default = false, Flag = "TankRapidFire",
		Callback = function(value) SilentAim.tankRapidFire = value end,
	})
	Tank:CreateSlider({
		Name = "Fire Rate", Min = 600, Max = 20000, Default = SilentAim.tankFireRate, Increment = 100, Suffix = " RPM",
		Flag = "TankFireRate",
		Callback = function(value) SilentAim.tankFireRate = value end,
	})
	Tank:CreateToggle({
		Name = "Instant Reload", Tooltip = "Reload takes a tenth of a second.",
		Default = false, Flag = "TankInstantReload",
		Callback = function(value) SilentAim.tankInstantReload = value end,
	})
	Tank:CreateToggle({
		Name = "No Shot Kick", Tooltip = "Firing never pushes the tank around.",
		Default = SilentAim.tankNoImpulse, Flag = "TankNoImpulse",
		Callback = function(value) SilentAim.tankNoImpulse = value end,
	})
	Tank:CreateSlider({
		Name = "Shell Speed", Min = 1, Max = 5, Default = 1, Increment = 1, Suffix = "x", Flag = "TankShellSpeed",
		Callback = function(value) SilentAim.tankShellSpeedMultiplier = value end,
	})

	-- Misc tab.
	local Event = MiscTab:CreateSection({ Name = "Event" })
	Event:CreateToggle({
		Name = "Auto Pumpkin", Tooltip = "Collects event pumpkins.", Default = false, Flag = "AutoPumpkin",
		Callback = function(value) SilentAim.autoPumpkin = value end,
	})

	UI.OnUnload(SilentAim.detach)
end

---Stop everything and restore the original function.
function SilentAim.detach()
	detached = true
	SilentAim.enabled = false

	if shootModule and originalFire and shootModule.fire == onFire then
		shootModule.fire = originalFire
	end

	if renderConnection then
		renderConnection:Disconnect()
		renderConnection = nil
	end

	if heartbeatConnection then
		heartbeatConnection:Disconnect()
		heartbeatConnection = nil
	end

	restoreTankMods()
	restoreGunMods()
	setInfiniteReserve(false)
	clearEsp()
	SilentAim.vehicleFly = false
	stopVehicleFly()

	if flyGui then
		flyGui:Destroy()
		flyGui, flyTurnPad = nil, nil
	end

	if fovGui then
		fovGui:Destroy()
		fovGui = nil
		fovFrame = nil
	end

	table.clear(aimedDirections)
	table.clear(tankDirections)
end

---Hook the shoot module and build the menu.
function SilentAim.init()
	local eventsFolder = replicatedStorage:WaitForChild("ACS_Engine"):WaitForChild("Events")
	serverBullet = eventsFolder:WaitForChild("ServerBullet")
	pumpkinHit = eventsFolder:FindFirstChild("PumpkinHit")

	local moduleScript = replicatedStorage:WaitForChild("Modules"):WaitForChild("Projectile"):WaitForChild("ShootModule")

	-- Drop identity so the game module cannot see executor globals.
	setthreadidentity(2)
	local success, result = pcall(require, moduleScript)
	setthreadidentity(8)

	assert(success and type(result) == "table", "Failed to require ShootModule.")
	shootModule = result

	if isreadonly(shootModule) then
		setreadonly(shootModule, false)
	end

	originalFire = shootModule.fire
	shootModule.fire = onFire

	-- Load the shared config so the reserve ammo flag can be toggled.
	local configScript = replicatedStorage:WaitForChild("ACS_Engine"):WaitForChild("GameRules"):WaitForChild("Config")

	setthreadidentity(2)
	local configSuccess, configResult = pcall(require, configScript)
	setthreadidentity(8)

	if configSuccess and type(configResult) == "table" then
		gameConfig = configResult
		originalInfiniteAmmo = gameConfig.InfiniteAmmo

		if isreadonly(gameConfig) then
			setreadonly(gameConfig, false)
		end
	end

	hookServerBullet()
	createFovCircle()
	createFlyGui()
	heartbeatConnection = runService.Heartbeat:Connect(onHeartbeat)
	renderConnection = runService.RenderStepped:Connect(updateFovCircle)
	createMenu()
end

---This is called when initialization errors.
---@param error string
local function onInitializeError(error)
	warn("Failed to initialize.")
	warn(error)
	warn(debug.traceback())
	SilentAim.detach()
end

-- Detach the previous execution before starting a new one.
if shared.SilentAim then
	shared.SilentAim.detach()
end

shared.SilentAim = SilentAim

xpcall(SilentAim.init, onInitializeError)
-- SAWM-3f925121dee88d8e
