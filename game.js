(() => {
  "use strict";

  const WIDTH = 1100;
  const HEIGHT = 720;
  const canvas = document.querySelector("#game-canvas");
  const ctx = canvas.getContext("2d");
  const stage = document.querySelector(".stage");
  const screens = [...document.querySelectorAll(".screen")];
  const hud = document.querySelector(".hud");
  const touchControls = document.querySelector(".touch-controls");
  const unlockLabel = document.querySelector("#level-2-lock");
  const clock = document.querySelector("#race-time");
  const speedReadout = document.querySelector("#speed-value");
  const speedNeedle = document.querySelector("#speed-needle");
  const lapReadout = document.querySelector("#lap-value");
  const checkpointReadout = document.querySelector("#checkpoint-value");
  const tractionReadout = document.querySelector("#traction-value");
  const tractionButton = document.querySelector("#traction-button");
  const pauseButton = document.querySelector("#pause-button");
  const mobileTraction = document.querySelector("#mobile-traction");
  const PI2 = Math.PI * 2;
  const keys = new Set();
  const drivingKeys = new Set(["ArrowLeft", "ArrowRight", "ArrowUp", "ArrowDown", "a", "d", "w", "s"]);
  const held = { left: false, right: false, accelerate: false, brake: false };
  const particles = [];
  const skidMarks = [];
  let dpr = 1;
  let scale = 1;
  let offsetX = 0;
  let offsetY = 0;
  let screen = "menu";
  let paused = false;
  let level = 1;
  let unlockedLevel = loadUnlockedLevel();
  let bestTimes = loadBestTimes();
  let usedLowTraction = false;
  let track;
  let player;
  let raceTime = 0;
  let lap = 0;
  let checkpointIndex = 0;
  let previousProgress = 0;
  let offRoadTime = 0;
  let hitCooldown = 0;
  let camera = { x: WIDTH / 2, y: HEIGHT / 2 };
  let lastFrame = 0;

  const trackData = {
    1: {
      name: "Training Track",
      width: 102,
      points: [
        [190, 245], [230, 150], [430, 112], [690, 130], [900, 170],
        [984, 270], [966, 410], [860, 520], [670, 568], [435, 560],
        [240, 512], [134, 420], [116, 324]
      ],
      blockers: 0
    },
    2: {
      name: "Challenge Track",
      width: 76,
      points: [
        [195, 220], [256, 124], [398, 112], [480, 210], [612, 202],
        [706, 114], [884, 135], [982, 238], [934, 330], [814, 368],
        [780, 482], [660, 570], [520, 536], [420, 444], [275, 512],
        [158, 450], [120, 326]
      ],
      blockers: 3
    }
  };

  const previewTrack = makeTrack(trackData[1]);

  function makeTrack(data) {
    const points = data.points.map(([x, y]) => ({ x, y }));
    const samples = [];
    const steps = 18;
    for (let i = 0; i < points.length; i++) {
      const p0 = points[(i - 1 + points.length) % points.length];
      const p1 = points[i];
      const p2 = points[(i + 1) % points.length];
      const p3 = points[(i + 2) % points.length];
      for (let j = 0; j < steps; j++) {
        const t = j / steps;
        const t2 = t * t;
        const t3 = t2 * t;
        const x = 0.5 * ((2 * p1.x) + (-p0.x + p2.x) * t
          + (2 * p0.x - 5 * p1.x + 4 * p2.x - p3.x) * t2
          + (-p0.x + 3 * p1.x - 3 * p2.x + p3.x) * t3);
        const y = 0.5 * ((2 * p1.y) + (-p0.y + p2.y) * t
          + (2 * p0.y - 5 * p1.y + 4 * p2.y - p3.y) * t2
          + (-p0.y + 3 * p1.y - 3 * p2.y + p3.y) * t3);
        samples.push({ x, y, distance: 0 });
      }
    }
    let length = 0;
    for (let i = 0; i < samples.length; i++) {
      const prev = samples[(i - 1 + samples.length) % samples.length];
      const sample = samples[i];
      if (i > 0) length += Math.hypot(sample.x - prev.x, sample.y - prev.y);
      sample.distance = length;
    }
    const last = samples[samples.length - 1];
    length += Math.hypot(samples[0].x - last.x, samples[0].y - last.y);
    samples.forEach((sample, i) => {
      const before = samples[(i - 1 + samples.length) % samples.length];
      const after = samples[(i + 1) % samples.length];
      sample.angle = Math.atan2(after.y - before.y, after.x - before.x);
      sample.progress = sample.distance / length;
    });
    return { ...data, points, samples, length };
  }

  function pointAt(progress) {
    const target = ((progress % 1) + 1) % 1 * track.length;
    let low = 0;
    let high = track.samples.length;
    while (low < high) {
      const mid = Math.floor((low + high) / 2);
      if (track.samples[mid].distance < target) low = mid + 1;
      else high = mid;
    }
    const before = track.samples[(low - 1 + track.samples.length) % track.samples.length];
    const after = track.samples[low % track.samples.length];
    const startDistance = low === 0 ? before.distance - track.length : before.distance;
    const endDistance = low === track.samples.length ? track.length : after.distance;
    const span = endDistance - startDistance;
    const amount = span > 0 ? (target - startDistance) / span : 0;
    return {
      x: before.x + (after.x - before.x) * amount,
      y: before.y + (after.y - before.y) * amount,
      angle: after.angle,
      progress
    };
  }

  function closestPoint(x, y) {
    let closest = { distance: Infinity, progress: 0, x: 0, y: 0 };
    const samples = track.samples;
    for (let i = 0; i < samples.length; i++) {
      const a = samples[i];
      const b = samples[(i + 1) % samples.length];
      const dx = b.x - a.x;
      const dy = b.y - a.y;
      const lengthSquared = dx * dx + dy * dy;
      const t = lengthSquared ? Math.max(0, Math.min(1, ((x - a.x) * dx + (y - a.y) * dy) / lengthSquared)) : 0;
      const px = a.x + dx * t;
      const py = a.y + dy * t;
      const distance = Math.hypot(x - px, y - py);
      if (distance < closest.distance) {
        const next = samples[(i + 1) % samples.length];
        let progress = a.progress + (next.progress - a.progress) * t;
        if (i === samples.length - 1) progress = a.progress + (1 - a.progress) * t;
        closest = { distance, progress, x: px, y: py };
      }
    }
    return closest;
  }

  function resize() {
    const rect = stage.getBoundingClientRect();
    dpr = Math.min(window.devicePixelRatio || 1, 2);
    canvas.width = Math.round(rect.width * dpr);
    canvas.height = Math.round(rect.height * dpr);
    scale = Math.min(rect.width / WIDTH, rect.height / HEIGHT);
    offsetX = (rect.width - WIDTH * scale) / 2;
    offsetY = (rect.height - HEIGHT * scale) / 2;
  }

  function showScreen(name) {
    screen = name;
    screens.forEach((item) => item.classList.toggle("active", item.id === `${name}-screen`));
    const inGame = name === "game";
    hud.classList.toggle("visible", inGame);
    touchControls.classList.toggle("visible", inGame && window.matchMedia("(pointer: coarse)").matches);
    if (name === "levels") refreshUnlock();
    const focusTargets = {
      menu: "#play-button",
      levels: "#levels-screen h2",
      how: "#how-screen h2",
      game: "#pause-button"
    };
    const focusTarget = focusTargets[name];
    if (focusTarget) document.querySelector(focusTarget).focus();
  }

  function trapDialogFocus(event) {
    if (event.key !== "Tab") return;
    const buttons = [...event.currentTarget.querySelectorAll("button:not(:disabled):not([hidden])")];
    if (!buttons.length) return;
    const first = buttons[0];
    const last = buttons[buttons.length - 1];
    const activeIsButton = buttons.includes(document.activeElement);
    if (event.shiftKey && (document.activeElement === first || !activeIsButton)) {
      event.preventDefault();
      last.focus();
    } else if (!event.shiftKey && (document.activeElement === last || !activeIsButton)) {
      event.preventDefault();
      first.focus();
    }
  }

  function refreshUnlock() {
    unlockLabel.textContent = unlockedLevel > 1 ? "UNLOCKED" : "COMPLETE LEVEL 1 TO UNLOCK";
    document.querySelector("#level-2-button").disabled = unlockedLevel < 2;
    document.querySelector("#level-1-best").textContent = bestTimes["1"] === undefined
      ? "BEST --:--.--"
      : `BEST ${formatTime(bestTimes["1"])}`;
    document.querySelector("#level-2-best").textContent = bestTimes["2"] === undefined
      ? "BEST --:--.--"
      : `BEST ${formatTime(bestTimes["2"])}`;
  }

  function startRace(which) {
    clearInputs();
    level = which;
    track = makeTrack(trackData[level]);
    const start = pointAt(0.015);
    player = {
      x: start.x, y: start.y, vx: 0, vy: 0, angle: start.angle,
      traction: "high", speed: 0, previousX: start.x, previousY: start.y
    };
    raceTime = 0;
    lap = 0;
    checkpointIndex = 0;
    previousProgress = 0.015;
    usedLowTraction = false;
    offRoadTime = 0;
    hitCooldown = 0;
    camera = { x: WIDTH / 2, y: HEIGHT / 2 };
    particles.length = 0;
    skidMarks.length = 0;
    paused = false;
    showScreen("game");
    updateHud();
  }

  function resetRace() {
    if (track) startRace(level);
  }

  function setPaused(value) {
    if (screen !== "game") return;
    paused = value;
    if (paused) clearInputs();
    document.querySelector("#pause-screen").classList.toggle("active", paused);
    pauseButton.textContent = paused ? "RESUME" : "PAUSE";
    if (paused) document.querySelector("#resume-button").focus();
    else pauseButton.focus();
  }

  function toggleTraction() {
    if (!player || screen !== "game" || paused) return;
    player.traction = player.traction === "high" ? "low" : "high";
    if (player.traction === "low") usedLowTraction = true;
    updateHud();
  }

  function updateHud() {
    if (!player) return;
    const speed = Math.round(Math.hypot(player.vx, player.vy) * 0.62);
    speedReadout.textContent = String(speed).padStart(3, "0");
    speedNeedle.style.transform = `rotate(${(-132 + Math.min(speed, 220) / 220 * 264)}deg)`;
    clock.textContent = formatTime(raceTime);
    lapReadout.textContent = `${Math.min(lap + 1, 1)} / 1`;
    const checkpointText = `${Math.min(checkpointIndex + 1, 3)} / 3`;
    if (checkpointReadout.textContent !== checkpointText) checkpointReadout.textContent = checkpointText;
    tractionReadout.textContent = player.traction === "high" ? "HIGH GRIP" : "LOW GRIP";
    tractionReadout.classList.toggle("low", player.traction === "low");
    tractionButton.classList.toggle("low", player.traction === "low");
    tractionButton.setAttribute("aria-pressed", String(player.traction === "low"));
    mobileTraction.textContent = player.traction === "high" ? "HIGH GRIP" : "LOW GRIP";
    mobileTraction.classList.toggle("low", player.traction === "low");
    mobileTraction.setAttribute("aria-pressed", String(player.traction === "low"));
  }

  function formatTime(seconds) {
    const totalHundredths = Math.floor(seconds * 100 + 1e-7);
    const mins = Math.floor(totalHundredths / 6000);
    const secs = Math.floor(totalHundredths / 100) % 60;
    const hundredths = totalHundredths % 100;
    return `${String(mins).padStart(2, "0")}:${String(secs).padStart(2, "0")}.${String(hundredths).padStart(2, "0")}`;
  }

  function loadBestTimes() {
    const stored = localStorage.getItem("traction-best-times");
    if (!stored) return {};
    let parsed;
    try {
      parsed = JSON.parse(stored);
    } catch (error) {
      console.error("Ignoring invalid saved best times.", error);
      return {};
    }
    if (!parsed || typeof parsed !== "object" || Array.isArray(parsed)) {
      console.warn("Ignoring invalid saved best times.");
      return {};
    }
    const validEntries = Object.entries(parsed).filter(([key, time]) =>
      (key === "1" || key === "2") && typeof time === "number" && Number.isFinite(time) && time >= 0
    );
    if (validEntries.length !== Object.keys(parsed).length) {
      console.warn("Ignoring invalid saved best-time entries.");
    }
    return Object.fromEntries(validEntries);
  }

  function loadUnlockedLevel() {
    const stored = localStorage.getItem("traction-unlocked");
    if (stored === null || stored === "1") return 1;
    if (stored === "2") return 2;
    console.warn("Ignoring invalid saved level unlock.");
    return 1;
  }

  function controlState() {
    return {
      left: keys.has("ArrowLeft") || keys.has("a") || held.left,
      right: keys.has("ArrowRight") || keys.has("d") || held.right,
      accelerate: keys.has("ArrowUp") || keys.has("w") || held.accelerate,
      brake: keys.has("ArrowDown") || keys.has("s") || held.brake
    };
  }

  function clearInputs() {
    keys.clear();
    Object.keys(held).forEach(key => { held[key] = false; });
    document.querySelectorAll("[data-control]").forEach(button => button.classList.remove("pressed"));
  }

  function update(dt) {
    if (!player || paused || screen !== "game") return;
    const input = controlState();
    const oldSpeed = Math.hypot(player.vx, player.vy);
    const high = player.traction === "high";
    const maxSpeed = high ? 310 : 440;
    const throttle = high ? 225 : 300;
    if (input.accelerate) {
      player.vx += Math.cos(player.angle) * throttle * dt;
      player.vy += Math.sin(player.angle) * throttle * dt;
    }
    if (input.brake) {
      const brakeAmount = Math.min(1, 4.5 * dt);
      player.vx *= 1 - brakeAmount;
      player.vy *= 1 - brakeAmount;
    }

    const speed = Math.hypot(player.vx, player.vy);
    if (speed > maxSpeed) {
      player.vx *= maxSpeed / speed;
      player.vy *= maxSpeed / speed;
    }
    const steering = (input.right ? 1 : 0) - (input.left ? 1 : 0);
    const speedFactor = Math.min(1, speed / 220);
    const turnRate = high ? 2.15 : 1.22;
    player.angle += steering * turnRate * (0.25 + 0.75 * speedFactor) * dt;

    const velocityAngle = Math.atan2(player.vy, player.vx);
    let angleDifference = ((player.angle - velocityAngle + Math.PI * 3) % PI2) - Math.PI;
    const gripRate = high ? 5.2 : 1.08;
    const newVelocityAngle = velocityAngle + angleDifference * (1 - Math.exp(-gripRate * dt));
    const drag = Math.exp(-(input.accelerate ? 0.10 : 0.40) * dt);
    const newSpeed = Math.hypot(player.vx, player.vy) * drag;
    player.vx = Math.cos(newVelocityAngle) * newSpeed;
    player.vy = Math.sin(newVelocityAngle) * newSpeed;

    if (input.brake && newSpeed < 8) {
      player.vx = 0;
      player.vy = 0;
    }
    player.previousX = player.x;
    player.previousY = player.y;
    player.x += player.vx * dt;
    player.y += player.vy * dt;
    player.speed = Math.hypot(player.vx, player.vy);
    raceTime += dt;
    hitCooldown = Math.max(0, hitCooldown - dt);

    const nearest = closestPoint(player.x, player.y);
    if (nearest.distance > track.width / 2 - 5) {
      offRoadTime += dt * (nearest.distance > track.width / 2 + 34 ? 1.65 : 1);
      if (Math.random() < 0.26) addParticle(player.x, player.y, "dust");
    } else {
      offRoadTime = Math.max(0, offRoadTime - dt * 1.6);
    }
    if (offRoadTime > 3.2) {
      finishRace(false);
      return;
    }

    const nextCheckpoint = [0.25, 0.5, 0.75][checkpointIndex];
    if (nextCheckpoint !== undefined && crossed(previousProgress, nearest.progress, nextCheckpoint)) {
      checkpointIndex++;
    }
    if (previousProgress > 0.88 && nearest.progress < 0.12 && checkpointIndex === 3) {
      if (!usedLowTraction) {
        finishRace(false, "Switch to LOW GRIP at least once, then complete the lap to prove you can use both traction modes.");
        return;
      }
      lap++;
      if (lap >= 1) {
        finishRace(true);
        return;
      }
      checkpointIndex = 0;
    }
    previousProgress = nearest.progress;

    if (track.blockers) {
      for (let i = 0; i < track.blockers; i++) {
        const obstacle = obstacleAt(i, raceTime);
        if (Math.hypot(player.x - obstacle.x, player.y - obstacle.y) < 28 && hitCooldown <= 0) {
          player.vx *= -0.22;
          player.vy *= -0.22;
          hitCooldown = 1.1;
          offRoadTime += 0.65;
          addParticle(obstacle.x, obstacle.y, "impact");
        }
      }
    }

    const lateralSpeed = Math.abs(player.vx * -Math.sin(player.angle) + player.vy * Math.cos(player.angle));
    if (oldSpeed > 100 && lateralSpeed > 42 && Math.random() < 0.48) {
      skidMarks.push({ x: player.x - Math.cos(player.angle) * 9, y: player.y - Math.sin(player.angle) * 9, angle: player.angle, life: 1 });
      if (skidMarks.length > 180) skidMarks.shift();
    }
    skidMarks.forEach(mark => { mark.life -= dt * 0.025; });
    while (skidMarks.length && skidMarks[0].life <= 0) skidMarks.shift();
    for (let i = particles.length - 1; i >= 0; i--) {
      particles[i].life -= dt;
      particles[i].x += particles[i].vx * dt;
      particles[i].y += particles[i].vy * dt;
      if (particles[i].life <= 0) particles.splice(i, 1);
    }

    camera.x += (player.x - camera.x) * Math.min(1, dt * 1.5);
    camera.y += (player.y - camera.y) * Math.min(1, dt * 1.5);
    updateHud();
  }

  function crossed(previous, current, target) {
    return current >= target && previous < target && current - previous < 0.18;
  }

  function obstacleAt(index, time) {
    const progress = (0.16 + index * 0.29 + time * (index % 2 ? -0.018 : 0.018) + 1) % 1;
    const point = pointAt(progress);
    const side = Math.sin(time * 1.35 + index * 2) * track.width * 0.28;
    return {
      x: point.x - Math.sin(point.angle) * side,
      y: point.y + Math.cos(point.angle) * side,
      angle: point.angle
    };
  }

  function addParticle(x, y, type) {
    const angle = Math.random() * PI2;
    const speed = type === "impact" ? 65 : 22;
    particles.push({
      x, y, vx: Math.cos(angle) * speed, vy: Math.sin(angle) * speed,
      life: type === "impact" ? 0.55 : 0.8, type
    });
  }

  function finishRace(won, failureMessage) {
    clearInputs();
    if (!won) {
      document.querySelector("#failure-title").textContent = "RACE FAILED";
      document.querySelector("#failure-copy").textContent = failureMessage || "You ran too far off the track. Reset your line and try again.";
      document.querySelector("#failure-time").textContent = formatTime(raceTime);
      document.querySelector("#failure-best").textContent = "KEEP IT ON THE ROAD";
      document.querySelector("#next-level-button").hidden = true;
      showScreen("gameover");
      document.querySelector("#failure-title").focus();
      return;
    }
    const key = String(level);
    if (!bestTimes[key] || raceTime < bestTimes[key]) {
      bestTimes[key] = raceTime;
      localStorage.setItem("traction-best-times", JSON.stringify(bestTimes));
    }
    if (level === 1 && unlockedLevel < 2) {
      unlockedLevel = 2;
      localStorage.setItem("traction-unlocked", "2");
    }
    document.querySelector("#result-title").textContent = "RACE COMPLETE";
    document.querySelector("#result-copy").textContent = `${track.name} — all checkpoints cleared.`;
    document.querySelector("#result-time").textContent = formatTime(raceTime);
    document.querySelector("#result-best").textContent = `BEST ${formatTime(bestTimes[key])}`;
    document.querySelector("#next-level-button").hidden = level !== 1;
    showScreen("victory");
    document.querySelector("#result-title").focus();
  }

  function draw() {
    if (!canvas.width || !canvas.height) return;
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.clearRect(0, 0, canvas.width / dpr, canvas.height / dpr);
    ctx.translate(offsetX, offsetY);
    ctx.scale(scale, scale);
    ctx.save();
    const shiftX = screen === "game" && track ? (WIDTH / 2 - camera.x) * 0.14 : 0;
    const shiftY = screen === "game" && track ? (HEIGHT / 2 - camera.y) * 0.14 : 0;
    ctx.translate(shiftX, shiftY);
    drawLandscape();
    if (track) {
      drawTrack();
      drawSkids();
      drawObstacles();
      drawParticles();
      if (player) drawCar(player.x, player.y, player.angle, player.traction);
    } else {
      drawPreviewTrack();
    }
    ctx.restore();
  }

  function drawLandscape() {
    ctx.fillStyle = "#244834";
    ctx.fillRect(-120, -120, WIDTH + 240, HEIGHT + 240);
    ctx.fillStyle = "rgba(190, 219, 154, 0.12)";
    for (let i = 0; i < 95; i++) {
      const x = (i * 197 + 31) % WIDTH;
      const y = (i * 113 + 27) % HEIGHT;
      ctx.beginPath();
      ctx.arc(x, y, 1 + (i % 3), 0, PI2);
      ctx.fill();
    }
    ctx.fillStyle = "rgba(12, 31, 25, 0.15)";
    for (let i = 0; i < 12; i++) {
      ctx.beginPath();
      ctx.ellipse((i * 137 + 43) % WIDTH, (i * 89 + 61) % HEIGHT, 70, 32, i, 0, PI2);
      ctx.fill();
    }
  }

  function pathOnCanvas(points) {
    ctx.beginPath();
    ctx.moveTo(points[0].x, points[0].y);
    for (let i = 1; i < points.length; i++) ctx.lineTo(points[i].x, points[i].y);
    ctx.closePath();
  }

  function drawTrack() {
    pathOnCanvas(track.samples);
    ctx.lineJoin = "round";
    ctx.lineCap = "round";
    ctx.strokeStyle = "#b8b39c";
    ctx.lineWidth = track.width + 16;
    ctx.stroke();
    ctx.strokeStyle = "#30363a";
    ctx.lineWidth = track.width;
    ctx.stroke();
    ctx.save();
    ctx.setLineDash([3, 10]);
    ctx.lineDashOffset = -raceTime * 2;
    ctx.strokeStyle = "rgba(255,255,255,0.07)";
    ctx.lineWidth = track.width - 12;
    ctx.stroke();
    ctx.restore();
    ctx.save();
    ctx.setLineDash([20, 19]);
    ctx.lineDashOffset = -raceTime * 13;
    ctx.strokeStyle = "rgba(230, 229, 210, 0.63)";
    ctx.lineWidth = 2;
    pathOnCanvas(track.samples);
    ctx.stroke();
    ctx.restore();

    drawCheckpoint(0, "START", true);
    [0.25, 0.5, 0.75].forEach((progress, index) => {
      drawCheckpoint(progress, `CP ${index + 1}`, checkpointIndex === index);
    });
  }

  function drawCheckpoint(progress, label, active) {
    const p = pointAt(progress);
    const half = track.width * 0.46;
    ctx.save();
    ctx.translate(p.x, p.y);
    ctx.rotate(p.angle);
    ctx.fillStyle = active ? "rgba(112, 221, 175, 0.9)" : "rgba(238, 241, 220, 0.56)";
    for (let i = -half; i < half; i += 12) {
      if (Math.floor((i + half) / 12) % 2) continue;
      ctx.fillRect(-3, i, 6, 12);
    }
    ctx.rotate(-p.angle);
    ctx.fillStyle = active ? "#b9ffd4" : "rgba(235,240,225,.74)";
    ctx.font = "700 10px sans-serif";
    ctx.textAlign = "center";
    ctx.fillText(label, p.x - p.x + 0, -half - 12);
    ctx.restore();
  }

  function drawPreviewTrack() {
    ctx.lineCap = "round";
    ctx.lineJoin = "round";
    pathOnCanvas(previewTrack.samples);
    ctx.strokeStyle = "#aaa48a";
    ctx.lineWidth = 115;
    ctx.stroke();
    ctx.strokeStyle = "#333a3e";
    ctx.lineWidth = 99;
    ctx.stroke();
    ctx.setLineDash([18, 19]);
    ctx.strokeStyle = "rgba(240,239,222,.6)";
    ctx.lineWidth = 2;
    pathOnCanvas(previewTrack.samples);
    ctx.stroke();
    ctx.setLineDash([]);
    drawCar(190, 245, 0, "high");
  }

  function drawSkids() {
    skidMarks.forEach(mark => {
      ctx.save();
      ctx.translate(mark.x, mark.y);
      ctx.rotate(mark.angle);
      ctx.fillStyle = `rgba(15,18,19,${Math.min(0.55, mark.life * 0.55)})`;
      ctx.fillRect(-2, -13, 4, 17);
      ctx.restore();
    });
  }

  function drawObstacles() {
    if (!track.blockers) return;
    for (let i = 0; i < track.blockers; i++) {
      const obstacle = obstacleAt(i, raceTime);
      ctx.save();
      ctx.translate(obstacle.x, obstacle.y);
      ctx.rotate(obstacle.angle);
      ctx.shadowColor = "rgba(0,0,0,.4)";
      ctx.shadowBlur = 9;
      ctx.fillStyle = "#f36a47";
      ctx.fillRect(-18, -12, 36, 24);
      ctx.shadowBlur = 0;
      ctx.fillStyle = "#ffe6b4";
      ctx.fillRect(-11, -9, 7, 18);
      ctx.fillRect(4, -9, 7, 18);
      ctx.fillStyle = "#913e36";
      ctx.fillRect(-16, -15, 32, 4);
      ctx.restore();
    }
  }

  function drawParticles() {
    particles.forEach(particle => {
      ctx.fillStyle = particle.type === "impact"
        ? `rgba(255,190,101,${particle.life * 1.5})`
        : `rgba(194,185,158,${particle.life * 0.48})`;
      ctx.beginPath();
      ctx.arc(particle.x, particle.y, particle.type === "impact" ? 3 : 5 + (0.8 - particle.life) * 7, 0, PI2);
      ctx.fill();
    });
  }

  function drawCar(x, y, angle, traction) {
    ctx.save();
    ctx.translate(x, y);
    ctx.rotate(angle);
    ctx.shadowColor = "rgba(0,0,0,.5)";
    ctx.shadowBlur = 10;
    ctx.shadowOffsetY = 4;
    ctx.fillStyle = "#e7ece9";
    ctx.beginPath();
    ctx.moveTo(20, 0);
    ctx.lineTo(13, -9);
    ctx.lineTo(3, -10);
    ctx.lineTo(-14, -8);
    ctx.lineTo(-18, -5);
    ctx.lineTo(-18, 5);
    ctx.lineTo(-14, 8);
    ctx.lineTo(3, 10);
    ctx.lineTo(13, 9);
    ctx.closePath();
    ctx.fill();
    ctx.shadowBlur = 0;
    ctx.shadowOffsetY = 0;
    ctx.fillStyle = "#d5443b";
    ctx.fillRect(-8, -8, 11, 16);
    ctx.fillStyle = "#232f35";
    ctx.beginPath();
    ctx.moveTo(9, -6);
    ctx.lineTo(15, -4);
    ctx.lineTo(17, 0);
    ctx.lineTo(15, 4);
    ctx.lineTo(9, 6);
    ctx.closePath();
    ctx.fill();
    ctx.fillStyle = "#f5e7b6";
    ctx.fillRect(13, -6, 3, 3);
    ctx.fillRect(13, 3, 3, 3);
    ctx.fillStyle = "#25282a";
    ctx.fillRect(-11, -12, 8, 3);
    ctx.fillRect(7, -12, 8, 3);
    ctx.fillRect(-11, 9, 8, 3);
    ctx.fillRect(7, 9, 8, 3);
    ctx.fillStyle = traction === "high" ? "#69e5ae" : "#f4b65d";
    ctx.fillRect(-1, -2, 4, 4);
    ctx.restore();
  }

  function frame(time) {
    const dt = Math.min(0.04, (time - lastFrame) / 1000 || 0);
    lastFrame = time;
    update(dt);
    draw();
    requestAnimationFrame(frame);
  }

  document.querySelector("#play-button").addEventListener("click", () => showScreen("levels"));
  document.querySelector("#how-button").addEventListener("click", () => showScreen("how"));
  document.querySelector("#how-back").addEventListener("click", () => showScreen("menu"));
  document.querySelector("#levels-back").addEventListener("click", () => showScreen("menu"));
  document.querySelector("#level-1-button").addEventListener("click", () => startRace(1));
  document.querySelector("#level-2-button").addEventListener("click", () => {
    if (unlockedLevel >= 2) startRace(2);
  });
  document.querySelector("#retry-button").addEventListener("click", resetRace);
  document.querySelector("#gameover-menu-button").addEventListener("click", () => showScreen("menu"));
  document.querySelector("#victory-menu-button").addEventListener("click", () => showScreen("menu"));
  document.querySelector("#next-level-button").addEventListener("click", () => startRace(2));
  document.querySelector("#restart-button").addEventListener("click", resetRace);
  pauseButton.addEventListener("click", () => setPaused(!paused));
  document.querySelector("#resume-button").addEventListener("click", () => setPaused(false));
  document.querySelectorAll(".pause-screen, .result-screen")
    .forEach(dialog => dialog.addEventListener("keydown", trapDialogFocus));
  document.querySelector("#quit-button").addEventListener("click", () => {
    setPaused(false);
    showScreen("menu");
    document.querySelector("#play-button").focus();
  });
  tractionButton.addEventListener("click", toggleTraction);
  mobileTraction.addEventListener("click", toggleTraction);

  document.querySelectorAll("[data-control]").forEach(button => {
    const control = button.dataset.control;
    const release = event => {
      event.preventDefault();
      held[control] = false;
      button.classList.remove("pressed");
    };
    button.addEventListener("pointerdown", event => {
      event.preventDefault();
      held[control] = true;
      button.classList.add("pressed");
      button.setPointerCapture(event.pointerId);
    });
    button.addEventListener("pointerup", release);
    button.addEventListener("pointercancel", release);
    button.addEventListener("lostpointercapture", release);
    button.addEventListener("keydown", event => {
      if (![" ", "Enter"].includes(event.key) || event.repeat) return;
      event.preventDefault();
      held[control] = true;
      button.classList.add("pressed");
    });
    button.addEventListener("keyup", event => {
      if ([" ", "Enter"].includes(event.key)) release(event);
    });
    button.addEventListener("blur", () => {
      held[control] = false;
      button.classList.remove("pressed");
    });
  });

  window.addEventListener("keydown", event => {
    const key = event.key.length === 1 ? event.key.toLowerCase() : event.key;
    const firstPress = !event.repeat;
    const target = event.target;
    const isDrivingButton = target instanceof Element && target.closest("[data-control]");
    if (["ArrowUp", "ArrowDown", "ArrowLeft", "ArrowRight", " "].includes(event.key)) event.preventDefault();
    if (firstPress && key === "Escape" && screen === "game") setPaused(!paused);
    if (firstPress && key === "r" && screen === "game") resetRace();
    if (firstPress && event.code === "Space" && !isDrivingButton) toggleTraction();
    if (firstPress && screen === "game" && !paused && drivingKeys.has(key)) keys.add(key);
  });
  window.addEventListener("keyup", event => {
    keys.delete(event.key.length === 1 ? event.key.toLowerCase() : event.key);
  });
  window.addEventListener("blur", () => {
    clearInputs();
  });
  document.addEventListener("visibilitychange", () => {
    if (document.visibilityState !== "hidden") return;
    clearInputs();
    if (screen === "game") setPaused(true);
  });
  window.addEventListener("resize", resize);

  refreshUnlock();
  resize();
  showScreen("menu");
  requestAnimationFrame(frame);
})();
