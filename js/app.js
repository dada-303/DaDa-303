(function () {
var DR = ['BD', 'SD', 'LT', 'HT', 'CP', 'CH', 'OH', 'CY'], TR = DR.concat('BASS'), NN = ['C', 'C#', 'D', 'D#', 'E', 'F', 'F#', 'G', 'G#', 'A', 'A#', 'B'];
function nm(m) { return NN[m % 12] + (Math.floor(m / 12) - 1); }
function noteToMidi(s) { var m = /^([A-G]#?)(-?\d+)$/.exec(s); return m ? (parseInt(m[2], 10) + 1) * 12 + NN.indexOf(m[1]) : 36; }
var $ = function (id) { return document.getElementById(id); };
var pat = {}, DP = {}; DR.forEach(function (d) { pat[d] = new Array(16).fill(0); DP[d] = { lvl: .8, tune: .5 }; });
[0, 4, 8, 12].forEach(function (i) { pat.BD[i] = 1; });[4, 12].forEach(function (i) { pat.SD[i] = 1; });
[2, 6, 10, 14].forEach(function (i) { pat.CH[i] = 1; }); pat.OH[15] = 1; pat.CP[12] = 1;
var bass = new Array(16).fill(null);
[[0, 36, 0, 0], [3, 36, 0, 0], [6, 39, 1, 0], [8, 43, 0, 0], [10, 41, 0, 1], [11, 39, 0, 0], [14, 36, 1, 0]].forEach(function (s) { bass[s[0]] = { n: s[1], a: s[2], s: s[3] }; });
var P = { cut: 450, res: 10, env: 2200, dec: 35, wave: 'sawtooth' }, mv = .8, bpm = 120, sel = 'BD', drumSel = 'BD', bn = 0, oct = 0, acc = 0, sld = 0;

function knob(host, label, min, max, val, cb, big) {
  var w = document.createElement('div'); w.className = 'knob' + (big ? ' big' : '');
  var d = document.createElement('div'); d.className = 'dial'; d.tabIndex = 0; d.setAttribute('role', 'slider'); d.setAttribute('aria-label', label);
  d.setAttribute('aria-valuemin', min); d.setAttribute('aria-valuemax', max); d.appendChild(document.createElement('i'));
  var sp = document.createElement('span'); sp.textContent = label;
  var span = max - min;
  function fmtVal(x) { return span >= 10 ? Math.round(x) : Math.round(x * 100) / 100; }
  var input = document.createElement('input'); input.type = 'number'; input.className = 'kval';
  input.min = min; input.max = max; input.step = span >= 10 ? 1 : .01; input.inputMode = 'decimal';
  input.setAttribute('aria-label', label + ' Wert');
  w.appendChild(d); w.appendChild(sp); w.appendChild(input); host.appendChild(w);
  var v = val, y0, v0, cx, cy, mode;
  function set(x, fire) {
    v = Math.max(min, Math.min(max, x));
    d.style.setProperty('--a', (-135 + 270 * (v - min) / (max - min)) + 'deg');
    d.setAttribute('aria-valuenow', Math.round(v * 100) / 100);
    if (document.activeElement !== input) input.value = fmtVal(v);
    if (fire) cb(v);
  }
  input.addEventListener('input', function () { var n = parseFloat(input.value); if (!isNaN(n)) set(n, true); });
  input.addEventListener('change', function () { input.value = fmtVal(v); });
  input.addEventListener('keydown', function (e) { if (e.key === 'Enter') input.blur(); });
  input.addEventListener('focus', function () { input.select(); });
  function angleToValue(clientX, clientY) {
    var deg = Math.atan2(clientX - cx, cy - clientY) * 180 / Math.PI;
    if (deg > 135) deg = deg > 157.5 ? -135 : 135;
    else if (deg < -135) deg = deg < -157.5 ? 135 : -135;
    return min + (deg + 135) / 270 * (max - min);
  }
  d.addEventListener('pointerdown', function (e) {
    d.setPointerCapture(e.pointerId);
    mode = e.pointerType === 'mouse' ? 'rotary' : 'drag';
    if (mode === 'rotary') {
      var r = d.getBoundingClientRect(); cx = r.left + r.width / 2; cy = r.top + r.height / 2;
      set(angleToValue(e.clientX, e.clientY), true);
    } else { y0 = e.clientY; v0 = v; }
    e.preventDefault();
  });
  d.addEventListener('pointermove', function (e) {
    if (!d.hasPointerCapture(e.pointerId)) return;
    if (mode === 'rotary') set(angleToValue(e.clientX, e.clientY), true);
    else set(v0 + (y0 - e.clientY) / 140 * (max - min), true);
  });
  d.addEventListener('keydown', function (e) {
    var s = (max - min) / 50;
    if (e.key === 'ArrowUp' || e.key === 'ArrowRight') { set(v + s, true); e.preventDefault(); }
    if (e.key === 'ArrowDown' || e.key === 'ArrowLeft') { set(v - s, true); e.preventDefault(); }
  });
  d.addEventListener('wheel', function (e) {
    var s = (max - min) / 50;
    set(v - Math.sign(e.deltaY) * s, true);
    e.preventDefault();
  }, { passive: false });
  set(val, false);
  return { set: function (x) { set(x, false); } };
}
var kT = knob($('kTempo'), 'TEMPO', 60, 200, 120, function (v) { bpm = Math.round(v); $('bpmv').textContent = bpm; fx(); }, true);
var kM = knob($('kMaster'), 'MASTER', 0, 1, .8, function (v) {
  mv = v;
  if (mg) mg.gain.setTargetAtTime(mv, ac ? ac.currentTime : 0, .015);
});

var ac, mg, dm, bm, eg, ef, ed, el, mr, tlAnalyser, chunks = [], takes = [];
var recording = false, recPaused = false, stopIntent = null, segStartedAt = 0;
var tlBuffer = null, tlZoom = 1;
var tlPlaying = false, tlAudioSrc = null, tlPlayOffset = 0, tlPlayStartedAt = 0, tlPlayCap = null, tlRAF = null, tlLiveRAF = null, exRAF = null;
var selectMode = false, selStart = null, selEnd = null;
var tlCtx = $('tlwave').getContext('2d');
var DP_META = {
  BD: [['LVL', 'lvl', 0, 1], ['TUNE', 'tune', 0, 1]],
  SD: [['LVL', 'lvl', 0, 1], ['TUNE', 'tune', 0, 1]],
  LT: [['LVL', 'lvl', 0, 1], ['TUNE', 'tune', 0, 1]],
  HT: [['LVL', 'lvl', 0, 1], ['TUNE', 'tune', 0, 1]],
  CP: [['LVL', 'lvl', 0, 1], ['TUNE', 'tune', 0, 1]],
  CH: [['LVL', 'lvl', 0, 1], ['TUNE', 'tune', 0, 1]],
  OH: [['LVL', 'lvl', 0, 1], ['TUNE', 'tune', 0, 1]],
  CY: [['LVL', 'lvl', 0, 1], ['TUNE', 'tune', 0, 1]]
};
var dKnobs = {};

function ensureAudio() {
  if (ac) { if (ac.state === 'suspended') ac.resume(); return; }
  var Ctx = window.AudioContext || window.webkitAudioContext;
  ac = new Ctx();
  mg = ac.createGain(); mg.gain.value = mv;
  dm = ac.createGain(); dm.gain.value = .85;
  bm = ac.createGain(); bm.gain.value = .85;
  eg = ac.createGain(); eg.gain.value = .35;
  ef = ac.createBiquadFilter(); ef.type = 'lowpass'; ef.frequency.value = 2600;
  ed = ac.createDelay(1); ed.delayTime.value = 3 * (60 / bpm) / 4;
  el = ac.createGain(); el.gain.value = .4;
  var comp = ac.createDynamicsCompressor();

  dm.connect(comp); bm.connect(comp);
  dm.connect(ef); bm.connect(ef);
  ef.connect(ed); ed.connect(el); el.connect(ef); el.connect(eg); eg.connect(comp);
  comp.connect(mg); mg.connect(ac.destination);
  tlAnalyser = ac.createAnalyser(); tlAnalyser.fftSize = 512; mg.connect(tlAnalyser);

  if (window.MediaRecorder) {
    var dest = ac.createMediaStreamDestination();
    mg.connect(dest);
    try { mr = new MediaRecorder(dest.stream); } catch (_) { mr = null; }
    if (mr) {
      mr.ondataavailable = function (e) { if (e.data && e.data.size) chunks.push(e.data); };
      mr.onstop = function () {
        var mime = mr.mimeType || 'audio/webm';
        var blob = new Blob(chunks, { type: mime });
        chunks = [];
        var intent = stopIntent; stopIntent = null;
        recording = false;
        if (intent === 'discard') { resetTimeline(); return; }
        if (!blob.size) {
          recPaused = !!tlBuffer; syncRecUI();
          if (intent === 'finalize') exportAndPush();
          return;
        }
        foldSegment(blob).then(function () {
          recPaused = true;
          resizeTlCanvas(); updateTlHead(); updateTlTime(); renderSelection(); syncRecUI();
          if (intent === 'finalize') exportAndPush();
        }).catch(function () {
          recPaused = !!tlBuffer;
          $('msg').textContent = 'Segment konnte nicht dekodiert werden.';
          syncRecUI();
          if (intent === 'finalize') exportAndPush();
        });
      };
    }
  }
}

function fx() {
  if (!ac) return;
  var stepSec = 60 / bpm / 4;
  ed.delayTime.setTargetAtTime(Math.min(.95, stepSec * 3), ac.currentTime, .02);
}

function noiseBuf(dur) {
  var len = Math.max(1, Math.floor(ac.sampleRate * dur));
  var buf = ac.createBuffer(1, len, ac.sampleRate);
  var d = buf.getChannelData(0);
  for (var i = 0; i < len; i++) d[i] = Math.random() * 2 - 1;
  return buf;
}

function trigDrum(id, t) {
  ensureAudio();
  var p = DP[id] || { lvl: .8, tune: .5 };
  var g = ac.createGain(), lvl = p.lvl * (id === 'BD' ? 1 : .65);
  var fBase = 60 + p.tune * 180;
  if (id === 'BD') {
    var o = ac.createOscillator(); o.type = 'sine';
    o.frequency.setValueAtTime(fBase * 2.4, t);
    o.frequency.exponentialRampToValueAtTime(Math.max(32, fBase * .65), t + .14);
    g.gain.setValueAtTime(lvl, t); g.gain.exponentialRampToValueAtTime(.001, t + .36);
    o.connect(g); g.connect(dm); o.start(t); o.stop(t + .38);
  } else if (id === 'SD' || id === 'CP') {
    var n = ac.createBufferSource(); n.buffer = noiseBuf(id === 'CP' ? .22 : .18);
    var hp = ac.createBiquadFilter(); hp.type = id === 'CP' ? 'bandpass' : 'highpass';
    hp.frequency.value = id === 'CP' ? 1100 + p.tune * 900 : 900 + p.tune * 1200;
    g.gain.setValueAtTime(lvl * .8, t); g.gain.exponentialRampToValueAtTime(.001, t + (id === 'CP' ? .22 : .17));
    n.connect(hp); hp.connect(g); g.connect(dm); n.start(t);
    if (id === 'SD') {
      var o2 = ac.createOscillator(); o2.type = 'triangle';
      o2.frequency.setValueAtTime(160 + p.tune * 90, t); o2.frequency.exponentialRampToValueAtTime(75, t + .09);
      var g2 = ac.createGain(); g2.gain.setValueAtTime(lvl * .55, t); g2.gain.exponentialRampToValueAtTime(.001, t + .1);
      o2.connect(g2); g2.connect(dm); o2.start(t); o2.stop(t + .11);
    }
  } else if (id === 'CH' || id === 'OH') {
    var dur = id === 'OH' ? .34 : .055;
    var n2 = ac.createBufferSource(); n2.buffer = noiseBuf(dur);
    var hp2 = ac.createBiquadFilter(); hp2.type = 'highpass'; hp2.frequency.value = 6500 + p.tune * 3000;
    g.gain.setValueAtTime(lvl * .55, t); g.gain.exponentialRampToValueAtTime(.001, t + dur);
    n2.connect(hp2); hp2.connect(g); g.connect(dm); n2.start(t);
  } else {
    var o3 = ac.createOscillator(); o3.type = 'sine';
    var pitch = (id === 'LT' ? 110 : id === 'HT' ? 210 : 340) * (0.75 + p.tune * .6);
    o3.frequency.setValueAtTime(pitch * 1.5, t); o3.frequency.exponentialRampToValueAtTime(pitch * .7, t + .16);
    g.gain.setValueAtTime(lvl * .75, t); g.gain.exponentialRampToValueAtTime(.001, t + .18);
    o3.connect(g); g.connect(dm); o3.start(t); o3.stop(t + .19);
  }
  flashInst(id);
}

function m2f(m) { return 440 * Math.pow(2, (m - 69) / 12); }

function trigBass(st, t, stepDur) {
  if (!st) return;
  ensureAudio();
  var freq = m2f(st.n);
  var o = ac.createOscillator(); o.type = P.wave;
  o.frequency.setValueAtTime(freq, t);
  if (st.s) o.frequency.linearRampToValueAtTime(freq * 1.06, t + stepDur * .85);

  var flt = ac.createBiquadFilter(); flt.type = 'lowpass'; flt.Q.value = P.res;
  var peak = Math.min(14000, P.cut + (st.a ? P.env * 1.35 : P.env));
  var decSec = Math.max(.04, P.dec / 100);
  flt.frequency.setValueAtTime(Math.max(40, P.cut), t);
  flt.frequency.exponentialRampToValueAtTime(peak, t + .012);
  flt.frequency.exponentialRampToValueAtTime(Math.max(50, P.cut), t + decSec);

  var g = ac.createGain();
  var amp = (st.a ? .52 : .34);
  var len = st.s ? stepDur * 1.25 : Math.min(stepDur * .95, decSec + .06);
  g.gain.setValueAtTime(.001, t);
  g.gain.linearRampToValueAtTime(amp, t + .008);
  g.gain.exponentialRampToValueAtTime(.0008, t + Math.max(.03, len));

  o.connect(flt); flt.connect(g); g.connect(bm);
  o.start(t); o.stop(t + Math.max(.04, len + .02));
  flashInst('BASS');
}

function flashInst(id) {
  var elBtn = document.querySelector('.ib[data-id="' + id + '"]');
  if (!elBtn) return;
  elBtn.classList.add('hit');
  setTimeout(function () { elBtn.classList.remove('hit'); }, 110);
}

function buildDrumKnobs() {
  var host = $('kd'); host.innerHTML = ''; dKnobs = {};
  var meta = DP_META[drumSel] || DP_META.BD;
  meta.forEach(function (m) {
    dKnobs[m[1]] = knob(host, m[0], m[2], m[3], DP[drumSel][m[1]], function (v) { DP[drumSel][m[1]] = v; });
  });
  $('ptd').textContent = 'INSTRUMENT ' + drumSel;
}

function buildBassKnobs() {
  var host = $('kb'); host.innerHTML = '';
  knob(host, 'CUT', 60, 4000, P.cut, function (v) { P.cut = v; });
  knob(host, 'RES', 1, 24, P.res, function (v) { P.res = v; });
  knob(host, 'ENV', 0, 5000, P.env, function (v) { P.env = v; });
  knob(host, 'DEC', 5, 95, P.dec, function (v) { P.dec = v; });
}

function buildEchoKnobs() {
  var host = $('ke'); host.innerHTML = '';
  knob(host, 'SEND', 0, 1, .35, function (v) { if (eg && ac) eg.gain.setTargetAtTime(v, ac.currentTime, .02); });
  knob(host, 'FDBK', 0, .85, .4, function (v) { if (el && ac) el.gain.setTargetAtTime(v, ac.currentTime, .02); });
  knob(host, 'TONE', 300, 8000, 2600, function (v) { if (ef && ac) ef.frequency.setTargetAtTime(v, ac.currentTime, .02); });
}

function buildInsts() {
  var host = $('insts'); host.innerHTML = '';
  TR.forEach(function (id) {
    var b = document.createElement('button'); b.type = 'button';
    b.className = 'ib' + (id === sel ? ' sel' : ''); b.dataset.id = id;
    b.innerHTML = '<span class="il"></span><span>' + id + '</span>';
    b.addEventListener('click', function () {
      sel = id; $('trk').textContent = id;
      document.querySelectorAll('.ib').forEach(function (x) { x.classList.toggle('sel', x.dataset.id === id); });
      var isBass = id === 'BASS';
      $('bedit').classList.toggle('show', isBass);
      if (!isBass) { drumSel = id; buildDrumKnobs(); trigDrum(id, ac ? ac.currentTime : 0); }
      else { var cur = bass[0] || { n: 36 + oct * 12 }; trigBass({ n: cur.n, a: 0, s: 0 }, ac ? ac.currentTime : 0, .2); }
      renderSteps();
    });
    host.appendChild(b);
  });
}

function buildKeys() {
  var host = $('keys'); host.innerHTML = '';
  var blacks = [1, 3, 6, 8, 10];
  for (var i = 0; i < 12; i++) {
    var k = document.createElement('button'); k.type = 'button';
    k.className = 'k' + (blacks.indexOf(i) >= 0 ? ' sh' : '') + (i === bn ? ' act' : '');
    k.textContent = NN[i]; k.dataset.i = i;
    k.addEventListener('click', function () {
      bn = Number(this.dataset.i);
      document.querySelectorAll('#keys .k').forEach(function (x) { x.classList.toggle('act', Number(x.dataset.i) === bn); });
      var midi = 24 + (oct + 1) * 12 + bn;
      ensureAudio();
      trigBass({ n: midi, a: acc, s: sld }, ac.currentTime, .25);
    });
    host.appendChild(k);
  }
  updateOctLabel();
}

function updateOctLabel() {
  $('ov').textContent = 'OCT ' + (oct + 2);
  $('acc').classList.toggle('act', !!acc);
  $('sld').classList.toggle('act', !!sld);
}

var stepEls = [];
function buildSteps() {
  var host = $('steps'); host.innerHTML = ''; stepEls = [];
  for (var i = 0; i < 16; i++) {
    var w = document.createElement('div'); w.className = 'sw g' + Math.floor(i / 4);
    var led = document.createElement('div'); led.className = 'led';
    var btn = document.createElement('button'); btn.type = 'button'; btn.className = 'st';
    btn.innerHTML = '<span>' + (i + 1) + '</span><u></u>';
    (function (idx) {
      btn.addEventListener('click', function () {
        if (sel === 'BASS') {
          var midi = 24 + (oct + 1) * 12 + bn;
          if (bass[idx] && bass[idx].n === midi && !acc && !sld) { bass[idx] = null; }
          else { bass[idx] = { n: midi, a: acc ? 1 : 0, s: sld ? 1 : 0 }; trigBass(bass[idx], ac ? ac.currentTime : 0, .22); }
        } else {
          pat[sel][idx] = pat[sel][idx] ? 0 : 1;
          if (pat[sel][idx]) trigDrum(sel, ac ? ac.currentTime : 0);
        }
        renderSteps();
      });
    })(i);
    w.appendChild(led); w.appendChild(btn); host.appendChild(w); stepEls.push(w);
  }
  renderSteps();
}

function renderSteps() {
  for (var i = 0; i < 16; i++) {
    var w = stepEls[i];
    var sub = w.querySelector('u');
    if (sel === 'BASS') {
      var b = bass[i];
      w.classList.toggle('on', !!b);
      sub.textContent = b ? nm(b.n) + (b.a ? '!' : '') + (b.s ? '~' : '') : '';
    } else {
      var on = !!pat[sel][i];
      w.classList.toggle('on', on);
      sub.textContent = on ? 'ON' : '';
    }
  }
}

var playing = false, curStep = 0, timer = null;
function setPlayHead(idx) {
  stepEls.forEach(function (w, i) { w.classList.toggle('cur', i === idx); });
}

function tick() {
  if (!playing) return;
  var stepDur = 60 / bpm / 4;
  var now = ac ? ac.currentTime : 0;
  setPlayHead(curStep);
  DR.forEach(function (d) { if (pat[d][curStep]) trigDrum(d, now); });
  if (bass[curStep]) trigBass(bass[curStep], now, stepDur);
  curStep = (curStep + 1) % 16;
  timer = setTimeout(tick, stepDur * 1000);
}

$('play').addEventListener('click', function () {
  ensureAudio();
  playing = !playing;
  $('play').classList.toggle('on', playing);
  $('pt').textContent = playing ? 'STOP' : 'START';
  document.querySelector('.unit').classList.toggle('pl', playing);
  if (playing) { curStep = 0; tick(); }
  else { clearTimeout(timer); setPlayHead(-1); }
});

function fmtTime(s) {
  s = Math.max(0, s || 0);
  var m = Math.floor(s / 60), r = Math.floor(s % 60);
  return m + ':' + (r < 10 ? '0' : '') + r;
}
function fmtPrecise(s) { return Math.max(0, s || 0).toFixed(2) + 's'; }

function tlCanvasTargetWidth() {
  var wrap = $('tlscroll');
  return Math.max(1, Math.round((wrap.clientWidth || 300) * tlZoom));
}

function resizeTlCanvas() {
  var c = $('tlwave'), w = tlCanvasTargetWidth(), h = c.clientHeight || 54;
  c.style.width = w + 'px';
  if (c.width !== w || c.height !== h) { c.width = w; c.height = h; }
  if (tlBuffer) drawWave(tlBuffer); else clearTlCanvas();
  renderSelection(); updateTlHead();
}
window.addEventListener('resize', resizeTlCanvas);

function clearTlCanvas() {
  var c = $('tlwave');
  tlCtx.fillStyle = '#0a0605'; tlCtx.fillRect(0, 0, c.width, c.height);
}

function drawWave(buffer) {
  var c = $('tlwave'), w = c.width, h = c.height, mid = h / 2;
  var data = buffer.getChannelData(0);
  var step = Math.max(1, Math.floor(data.length / w));
  tlCtx.fillStyle = '#0a0605'; tlCtx.fillRect(0, 0, w, h);
  tlCtx.strokeStyle = '#ff8a1f'; tlCtx.lineWidth = 1;
  tlCtx.beginPath();
  for (var x = 0; x < w; x++) {
    var idx = x * step, min = 1, max = -1;
    for (var j = 0; j < step && idx + j < data.length; j++) {
      var v = data[idx + j]; if (v < min) min = v; if (v > max) max = v;
    }
    tlCtx.moveTo(x, mid + min * mid * .9);
    tlCtx.lineTo(x, mid + max * mid * .9);
  }
  tlCtx.stroke();
}

function startLiveViz() {
  cancelAnimationFrame(tlLiveRAF);
  if (!tlAnalyser) return;
  var buf = new Uint8Array(tlAnalyser.fftSize);
  (function loop() {
    if (!recording || recPaused) return;
    var c = $('tlwave'), w = c.width, h = c.height, mid = h / 2;
    tlAnalyser.getByteTimeDomainData(buf);
    tlCtx.fillStyle = '#1a0a08'; tlCtx.fillRect(0, 0, w, h);
    tlCtx.strokeStyle = '#ff3a2a'; tlCtx.lineWidth = 1.2;
    tlCtx.beginPath();
    for (var x = 0; x < w; x++) {
      var i = Math.floor(x / w * buf.length);
      var v = (buf[i] - 128) / 128;
      var y = mid + v * mid * .9;
      if (x === 0) tlCtx.moveTo(x, y); else tlCtx.lineTo(x, y);
    }
    tlCtx.stroke();
    updateTlTime();
    tlLiveRAF = requestAnimationFrame(loop);
  })();
}

function concatBuffers(a, b) {
  var ch = Math.max(a.numberOfChannels, b.numberOfChannels), sr = ac.sampleRate;
  var out = ac.createBuffer(ch, a.length + b.length, sr);
  for (var c = 0; c < ch; c++) {
    var d = out.getChannelData(c);
    d.set(c < a.numberOfChannels ? a.getChannelData(c) : new Float32Array(a.length), 0);
    d.set(c < b.numberOfChannels ? b.getChannelData(c) : new Float32Array(b.length), a.length);
  }
  return out;
}

function foldSegment(blob) {
  return blob.arrayBuffer().then(function (buf) { return ac.decodeAudioData(buf); }).then(function (segBuffer) {
    tlBuffer = tlBuffer ? concatBuffers(tlBuffer, segBuffer) : segBuffer;
  });
}

function exportBufferToBlob(buffer) {
  return new Promise(function (resolve, reject) {
    var dest = ac.createMediaStreamDestination(), rec;
    try { rec = new MediaRecorder(dest.stream); } catch (e) { reject(e); return; }
    var outChunks = [];
    rec.ondataavailable = function (e) { if (e.data && e.data.size) outChunks.push(e.data); };
    rec.onstop = function () { resolve(new Blob(outChunks, { type: rec.mimeType || 'audio/webm' })); };
    rec.onerror = function (e) { reject(e); };
    var src = ac.createBufferSource(); src.buffer = buffer;
    src.connect(dest); src.connect(ac.destination);
    rec.start();
    src.onended = function () { rec.stop(); };
    src.start();
  });
}

function tlPlayPos() {
  if (!tlPlaying || !ac) return tlPlayOffset;
  var cap = tlPlayCap != null ? tlPlayCap : tlBuffer.duration;
  return Math.min(cap, tlPlayOffset + (ac.currentTime - tlPlayStartedAt));
}

function updateTlHead() {
  var head = $('tlhead');
  if (!tlBuffer || !tlBuffer.duration) { head.style.display = 'none'; return; }
  head.style.display = 'block';
  head.style.left = (tlPlayPos() / tlBuffer.duration) * $('tlwave').clientWidth + 'px';
}

function timeToPx(t) {
  var c = $('tlwave');
  return (tlBuffer ? (t / tlBuffer.duration) : 0) * c.clientWidth;
}

function updateTlSelTime() {
  var el = $('tlseltime');
  if (selStart == null || selEnd == null) { el.textContent = '–'; return; }
  el.textContent = fmtPrecise(selStart) + ' – ' + fmtPrecise(selEnd) + ' (' + fmtPrecise(selEnd - selStart) + ')';
}

function renderSelection() {
  var show = selectMode && tlBuffer && selStart != null && selEnd != null;
  var h1 = $('tlh1'), h2 = $('tlh2'), hl = $('tlsel');
  if (!show) { h1.style.display = h2.style.display = hl.style.display = 'none'; updateTlSelTime(); $('tldel').disabled = true; return; }
  var x1 = timeToPx(selStart), x2 = timeToPx(selEnd);
  h1.style.display = h2.style.display = hl.style.display = 'block';
  h1.style.left = x1 + 'px'; h2.style.left = x2 + 'px';
  hl.style.left = x1 + 'px'; hl.style.width = Math.max(0, x2 - x1) + 'px';
  updateTlSelTime();
  $('tldel').disabled = !(selEnd - selStart > .02) || (recording && !recPaused);
}

function updateTlTime() {
  var base = tlBuffer ? tlBuffer.duration : 0;
  var liveElapsed = (recording && ac) ? (ac.currentTime - segStartedAt) : 0;
  var curRecElapsed = base + liveElapsed;
  var total = tlBuffer ? tlBuffer.duration : curRecElapsed;
  var cur = (recording || recPaused) ? curRecElapsed : tlPlayPos();
  $('tltime').textContent = fmtTime(cur) + ' / ' + fmtTime(total);
}

function stopTlPlaybackInternal() {
  if (tlAudioSrc) { try { tlAudioSrc.onended = null; tlAudioSrc.stop(); } catch (_) {} tlAudioSrc = null; }
  cancelAnimationFrame(tlRAF);
}

function tickTlPlayhead() {
  if (!tlPlaying) return;
  updateTlHead(); updateTlTime();
  var endAt = tlPlayCap != null ? tlPlayCap : tlBuffer.duration;
  if (tlPlayPos() >= endAt - .02) {
    tlPlaying = false; tlPlayOffset = 0; tlPlayCap = null; $('tlpt').textContent = 'PLAY';
    updateTlHead(); updateTlTime(); return;
  }
  tlRAF = requestAnimationFrame(tickTlPlayhead);
}

function playTimeline(fromSec, toSec) {
  if (!tlBuffer || !ac) return;
  stopTlPlaybackInternal();
  tlAudioSrc = ac.createBufferSource(); tlAudioSrc.buffer = tlBuffer; tlAudioSrc.connect(ac.destination);
  tlPlayOffset = Math.max(0, Math.min(tlBuffer.duration, fromSec || 0));
  tlPlayCap = (typeof toSec === 'number') ? Math.min(tlBuffer.duration, toSec) : null;
  tlPlayStartedAt = ac.currentTime;
  if (tlPlayCap != null) tlAudioSrc.start(0, tlPlayOffset, Math.max(.01, tlPlayCap - tlPlayOffset));
  else tlAudioSrc.start(0, tlPlayOffset);
  tlPlaying = true; $('tlpt').textContent = 'STOP';
  tickTlPlayhead();
}

function pauseTimeline() {
  if (!tlPlaying) return;
  tlPlayOffset = tlPlayPos();
  stopTlPlaybackInternal();
  tlPlaying = false; tlPlayCap = null; $('tlpt').textContent = 'PLAY';
  updateTlHead(); updateTlTime();
}

function syncRecUI() {
  var active = recording && !recPaused;
  $('rec').classList.toggle('on', recording || recPaused);
  $('rt').textContent = (recording || recPaused) ? 'REC●' : 'REC';
  $('tlrec').classList.toggle('on', active);
  $('tlrt').textContent = active ? 'PAUSE' : (recPaused ? 'WEITER' : 'REC');
  $('tlplay').disabled = active || !tlBuffer;
  $('tlclear').disabled = !(recording || recPaused);
  $('tlsmode').disabled = active || !tlBuffer;
  $('tlzin').disabled = $('tlzout').disabled = !tlBuffer;
  $('tlst').textContent = active ? 'AUFNAHME' : recPaused ? 'PAUSIERT' : 'LEER';
}

function startSegment() {
  chunks = [];
  mr.start();
  recording = true; recPaused = false;
  segStartedAt = ac.currentTime;
  if (!playing) $('play').click();
  syncRecUI(); startLiveViz();
}

function startRecording() {
  tlBuffer = null; tlZoom = 1; selStart = selEnd = null; selectMode = false;
  $('tlsmode').classList.remove('act');
  resizeTlCanvas(); clearTlCanvas();
  startSegment();
}

function pauseRecording() {
  if (!mr || mr.state !== 'recording') return;
  cancelAnimationFrame(tlLiveRAF);
  stopIntent = 'pause';
  mr.stop();
}

function resumeRecording() {
  if (!mr || mr.state !== 'inactive') return;
  if (tlPlaying) pauseTimeline();
  startSegment();
}

function finalizeRecording() {
  if (mr && mr.state === 'recording') { cancelAnimationFrame(tlLiveRAF); stopIntent = 'finalize'; mr.stop(); }
  else exportAndPush();
}

function openExportModal() { $('exportModal').classList.add('open'); }
function closeExportModal() { $('exportModal').classList.remove('open'); cancelAnimationFrame(exRAF); }

function exportAndPush() {
  recording = false; recPaused = false;
  if (!tlBuffer) { resetTimeline(); return; }
  $('tlst').textContent = 'RENDERT…';
  $('tlrec').disabled = true; $('tlplay').disabled = true; $('tlclear').disabled = true; $('tlsmode').disabled = true;
  $('tlzin').disabled = true; $('tlzout').disabled = true;
  var exDur = tlBuffer.duration, exT0 = ac.currentTime;
  openExportModal();
  (function exTick() {
    var el = Math.min(exDur, Math.max(0, ac.currentTime - exT0));
    $('exfill').style.width = (exDur ? (el / exDur * 100) : 100) + '%';
    $('extime').textContent = fmtTime(el) + ' / ' + fmtTime(exDur);
    if (el < exDur) exRAF = requestAnimationFrame(exTick);
  })();
  exportBufferToBlob(tlBuffer).then(function (blob) {
    closeExportModal();
    var ext = (blob.type.split('/')[1] || 'webm').split(';')[0];
    takes.unshift({ url: URL.createObjectURL(blob), name: 'TAKE ' + (takes.length + 1) + ' · ' + bpm + ' BPM', file: 'rohan-t-dollar-take-' + (takes.length + 1) + '.' + ext });
    renderTakes();
    resetTimeline();
  }).catch(function () {
    closeExportModal();
    $('msg').textContent = 'Export fehlgeschlagen.';
    resetTimeline();
  });
}

function discardRecording() {
  stopIntent = 'discard';
  if (mr && mr.state === 'recording') { cancelAnimationFrame(tlLiveRAF); mr.stop(); }
  else resetTimeline();
}

function deleteSelection() {
  if (!tlBuffer || selStart == null || selEnd == null) return;
  var sr = tlBuffer.sampleRate;
  var s = Math.max(0, Math.floor(selStart * sr)), e = Math.min(tlBuffer.length, Math.ceil(selEnd * sr));
  if (e <= s) return;
  var keepLen = Math.max(1, tlBuffer.length - (e - s));
  var out = ac.createBuffer(tlBuffer.numberOfChannels, keepLen, sr);
  for (var c = 0; c < tlBuffer.numberOfChannels; c++) {
    var src = tlBuffer.getChannelData(c), dst = out.getChannelData(c);
    dst.set(src.subarray(0, s), 0);
    if (e < tlBuffer.length) dst.set(src.subarray(e), s);
  }
  tlBuffer = out;
  if (tlPlaying) pauseTimeline();
  tlPlayOffset = Math.min(tlPlayOffset, tlBuffer.duration);
  selStart = selEnd = null;
  resizeTlCanvas(); updateTlHead(); updateTlTime(); renderSelection(); syncRecUI();
}

function resetTimeline() {
  recording = false; recPaused = false; tlBuffer = null; tlPlayOffset = 0; tlPlaying = false; tlPlayCap = null;
  selectMode = false; selStart = selEnd = null; tlZoom = 1;
  stopTlPlaybackInternal(); cancelAnimationFrame(tlLiveRAF);
  $('tlpt').textContent = 'PLAY';
  $('tlsmode').classList.remove('act');
  resizeTlCanvas(); clearTlCanvas(); updateTlHead(); updateTlTime(); renderSelection(); syncRecUI();
}

function openSelectWarn() { $('selectWarnModal').classList.add('open'); }
function closeSelectWarn() { $('selectWarnModal').classList.remove('open'); }
$('swStay').addEventListener('click', closeSelectWarn);
$('swExit').addEventListener('click', function () {
  selectMode = false; $('tlsmode').classList.remove('act'); renderSelection();
  closeSelectWarn();
});

$('rec').addEventListener('click', function () {
  ensureAudio();
  if (!mr) { $('msg').textContent = 'MediaRecorder wird von diesem Browser nicht unterstützt.'; return; }
  if (selectMode) { openSelectWarn(); return; }
  if (!recording && !recPaused) startRecording(); else finalizeRecording();
});

$('tlrec').addEventListener('click', function () {
  ensureAudio();
  if (!mr) { $('msg').textContent = 'MediaRecorder wird von diesem Browser nicht unterstützt.'; return; }
  if (selectMode) { openSelectWarn(); return; }
  if (!recording && !recPaused) startRecording();
  else if (recording && !recPaused) pauseRecording();
  else resumeRecording();
});

$('tlplay').addEventListener('click', function () {
  if (!tlBuffer) return;
  ensureAudio();
  if (tlPlaying) { pauseTimeline(); return; }
  if (selectMode && selStart != null && selEnd != null && selEnd > selStart) playTimeline(selStart, selEnd);
  else playTimeline(tlPlayOffset >= tlBuffer.duration - .02 ? 0 : tlPlayOffset);
});

$('tlview').addEventListener('click', function (e) {
  if (!tlBuffer || e.target.classList.contains('tlhandle')) return;
  var r = $('tlview').getBoundingClientRect();
  var t = Math.max(0, Math.min(tlBuffer.duration, ((e.clientX - r.left) / r.width) * tlBuffer.duration));
  if (selectMode) {
    var span = Math.min(tlBuffer.duration, Math.max(.3, tlBuffer.duration * .12));
    selStart = Math.max(0, t - span / 2); selEnd = Math.min(tlBuffer.duration, selStart + span);
    if (selEnd - selStart < span) selStart = Math.max(0, selEnd - span);
    renderSelection();
    return;
  }
  if (tlPlaying) playTimeline(t); else { tlPlayOffset = t; updateTlHead(); updateTlTime(); }
});

function bindTlHandle(id, which) {
  var el = $(id);
  el.addEventListener('pointerdown', function (e) { el.setPointerCapture(e.pointerId); e.preventDefault(); });
  el.addEventListener('pointermove', function (e) {
    if (!tlBuffer || !el.hasPointerCapture(e.pointerId)) return;
    var r = $('tlview').getBoundingClientRect();
    var t = Math.max(0, Math.min(tlBuffer.duration, ((e.clientX - r.left) / r.width) * tlBuffer.duration));
    if (which === 1) selStart = Math.max(0, Math.min(t, (selEnd || tlBuffer.duration) - .03));
    else selEnd = Math.min(tlBuffer.duration, Math.max(t, (selStart || 0) + .03));
    renderSelection();
  });
}
bindTlHandle('tlh1', 1);
bindTlHandle('tlh2', 2);

$('tlsmode').addEventListener('click', function () {
  if (!tlBuffer) return;
  selectMode = !selectMode;
  if (selectMode && selStart == null) {
    var mid = tlPlayOffset || tlBuffer.duration / 2;
    var span = Math.min(tlBuffer.duration, Math.max(.3, tlBuffer.duration * .12));
    selStart = Math.max(0, mid - span / 2); selEnd = Math.min(tlBuffer.duration, selStart + span);
  }
  $('tlsmode').classList.toggle('act', selectMode);
  renderSelection();
});

$('tldel').addEventListener('click', function () {
  if ($('tldel').disabled) return;
  deleteSelection();
});

$('tlzin').addEventListener('click', function () { tlZoom = Math.min(6, tlZoom * 1.6); resizeTlCanvas(); });
$('tlzout').addEventListener('click', function () { tlZoom = Math.max(1, tlZoom / 1.6); resizeTlCanvas(); });

$('tlscroll').addEventListener('wheel', function (e) {
  if (Math.abs(e.deltaY) > Math.abs(e.deltaX)) { $('tlscroll').scrollLeft += e.deltaY; e.preventDefault(); }
}, { passive: false });

$('tlclear').addEventListener('click', function () {
  if (!recording && !recPaused) return;
  discardRecording();
});

function renderTakes() {
  var host = $('takes');
  if (!takes.length) { host.innerHTML = '<div class="msg">Noch keine Aufnahme.</div>'; return; }
  host.innerHTML = '';
  takes.forEach(function (tk) {
    var box = document.createElement('div'); box.className = 'take';
    var row = document.createElement('div'); row.className = 'tkrow';
    var lbl = document.createElement('b'); lbl.textContent = tk.name;
    var dl = document.createElement('a'); dl.className = 'tbtn'; dl.textContent = 'DOWNLOAD';
    dl.href = tk.url; dl.download = tk.file;
    var au = document.createElement('audio'); au.controls = true; au.src = tk.url;
    row.appendChild(lbl); row.appendChild(dl);
    box.appendChild(row); box.appendChild(au); host.appendChild(box);
  });
}

$('rnd').addEventListener('click', function () {
  DR.forEach(function (d) {
    pat[d] = pat[d].map(function (_, i) {
      if (d === 'BD') return (i % 4 === 0) || (i === 14 && Math.random() < .35) ? 1 : 0;
      if (d === 'SD' || d === 'CP') return (i === 4 || i === 12) || (Math.random() < .12) ? 1 : 0;
      if (d === 'CH') return Math.random() < .55 ? 1 : 0;
      return Math.random() < .18 ? 1 : 0;
    });
  });
  var scale = [0, 3, 5, 7, 10, 12];
  for (var i = 0; i < 16; i++) {
    if (Math.random() < .55) {
      var deg = scale[Math.floor(Math.random() * scale.length)];
      bass[i] = { n: 24 + (oct + 1) * 12 + deg, a: Math.random() < .3 ? 1 : 0, s: Math.random() < .25 ? 1 : 0 };
    } else bass[i] = null;
  }
  renderSteps();
});

function P16(map) { var a = new Array(16).fill(0); for (var k in map) a[+k] = map[k]; return a; }
var hatRoll = {}; for (var hri = 0; hri < 16; hri++) hatRoll[hri] = .55;

var GENRES = {
  TECHNO: {
    bpm: [128, 140], bass: { wave: 'sawtooth', cut: 300, res: 14, env: 2600, dec: 22 },
    prob: { BD: { 0: 1, 4: 1, 8: 1, 12: 1, 14: .3 }, CP: { 12: .2 },
      CH: { 0: .9, 2: 1, 4: .9, 6: 1, 8: .9, 10: 1, 12: .9, 14: 1 }, OH: { 14: .6 } },
    scale: [0, 3, 5, 7, 10], bassDensity: .55, accent: .3, slide: .3, octShift: 0
  },
  HOUSE: {
    bpm: [122, 128], bass: { wave: 'sawtooth', cut: 500, res: 8, env: 1800, dec: 38 },
    prob: { BD: { 0: 1, 4: 1, 8: 1, 12: 1 }, CP: { 4: .85, 12: .85 },
      CH: { 0: .8, 4: .8, 8: .8, 12: .8 }, OH: { 2: .9, 6: .9, 10: .9, 14: .9 } },
    scale: [0, 5, 7, 10, 12], bassDensity: .45, accent: .25, slide: .2, octShift: 0
  },
  REGGAE: {
    bpm: 71, bass: { wave: 'triangle', cut: 650, res: 4, env: 650, dec: 65 },
    prob: { BD: { 8: 1 }, SD: { 8: 1 }, CH: { 0: 1, 2: 1, 4: 1, 6: 1, 8: 1, 10: 1, 12: 1, 14: 1 } },
    notes: [{ step: 1, note: 'G1', accent: true, slide: false }]
  },
  HARDSTYLE: {
    bpm: [150, 160], bass: { wave: 'sawtooth', cut: 200, res: 23, env: 4800, dec: 10 },
    prob: { BD: { 0: 1, 4: 1, 8: 1, 12: 1 }, CP: { 12: .25 }, CH: { 6: .35, 14: .35 } },
    scale: [0, 0, 7, 0], bassDensity: .6, accent: .6, slide: .5, octShift: 0
  },
  DNB: {
    bpm: [168, 176], bass: { wave: 'sawtooth', cut: 250, res: 10, env: 1400, dec: 40 },
    prob: { BD: { 0: 1, 10: 1 }, SD: { 4: 1, 12: 1 }, CH: hatRoll, OH: { 14: .5 } },
    scale: [0, 3, 5, 7, 8, 10], bassDensity: .5, accent: .35, slide: .3, octShift: -1
  },
  HIPHOP: {
    bpm: [85, 95], bass: { wave: 'sine', cut: 350, res: 6, env: 1100, dec: 45 },
    prob: { BD: { 0: 1, 6: .7, 10: .6 }, SD: { 4: 1, 12: 1 },
      CH: { 0: .6, 2: .6, 4: .6, 6: .6, 8: .6, 10: .6, 12: .6, 14: .6 } },
    scale: [0, 3, 5, 7, 10], bassDensity: .3, accent: .15, slide: .15, octShift: 0
  },
  TRAP: {
    bpm: [130, 150], bass: { wave: 'sine', cut: 200, res: 5, env: 900, dec: 50 },
    prob: { BD: { 0: 1, 7: .5, 10: .6, 13: .3 }, CP: { 8: 1 }, CH: hatRoll },
    scale: [0, 1, 3, 5, 7], bassDensity: .35, accent: .2, slide: .55, octShift: -1
  }
};

function applyGenre(key) {
  var g = GENRES[key];
  if (!g) return;
  bpm = Array.isArray(g.bpm) ? Math.round(g.bpm[0] + Math.random() * (g.bpm[1] - g.bpm[0])) : g.bpm;
  $('bpmv').textContent = bpm; kT.set(bpm); fx();
  P.wave = g.bass.wave; P.cut = g.bass.cut; P.res = g.bass.res; P.env = g.bass.env; P.dec = g.bass.dec;
  buildBassKnobs();
  DR.forEach(function (id) {
    var p = P16(g.prob[id] || {});
    pat[id] = p.map(function (chance) { return Math.random() < chance ? 1 : 0; });
  });
  if (g.notes) {
    bass.fill(null);
    g.notes.forEach(function (nt) { bass[nt.step] = { n: noteToMidi(nt.note), a: nt.accent ? 1 : 0, s: nt.slide ? 1 : 0 }; });
  } else {
    for (var i = 0; i < 16; i++) {
      if (Math.random() < g.bassDensity) {
        var deg = g.scale[Math.floor(Math.random() * g.scale.length)];
        bass[i] = { n: 24 + (oct + 1 + g.octShift) * 12 + deg, a: Math.random() < g.accent ? 1 : 0, s: Math.random() < g.slide ? 1 : 0 };
      } else bass[i] = null;
    }
  }
  renderSteps();
}

$('genre').addEventListener('change', function () {
  var val = this.value; this.value = '';
  if (val) applyGenre(val);
});

$('clr').addEventListener('click', function () {
  DR.forEach(function (d) { pat[d].fill(0); });
  bass.fill(null);
  renderSteps();
});

$('om').addEventListener('click', function () { oct = Math.max(-2, oct - 1); updateOctLabel(); });
$('op').addEventListener('click', function () { oct = Math.min(2, oct + 1); updateOctLabel(); });
$('acc').addEventListener('click', function () { acc = acc ? 0 : 1; updateOctLabel(); });
$('sld').addEventListener('click', function () { sld = sld ? 0 : 1; updateOctLabel(); });

var memMode = 'load', memSlot = 0, MEM_KEY = 'rohan_t_dollar_mem_v1';
function loadMemStore() { try { return JSON.parse(localStorage.getItem(MEM_KEY)) || {}; } catch (_) { return {}; } }
function saveMemStore(o) { try { localStorage.setItem(MEM_KEY, JSON.stringify(o)); } catch (_) {} }

function buildSlots() {
  var host = $('slots'); host.innerHTML = '';
  var store = loadMemStore();
  for (var i = 0; i < 8; i++) {
    var b = document.createElement('button'); b.type = 'button';
    b.className = 'ib' + (i === memSlot ? ' sel' : '') + (store[i] ? ' full' : '');
    b.innerHTML = '<span class="il"></span><span>' + (i + 1) + '</span>';
    (function (idx) {
      b.addEventListener('click', function () {
        memSlot = idx; buildSlots();
        var st = loadMemStore();
        if (memMode === 'load') {
          if (st[idx]) {
            pat = st[idx].pat; bass = st[idx].bass; bpm = st[idx].bpm || bpm;
            $('bpmv').textContent = bpm; kT.set(bpm); fx(); renderSteps();
            $('msg').textContent = 'Slot ' + (idx + 1) + ' geladen.';
          } else $('msg').textContent = 'Slot ' + (idx + 1) + ' ist leer.';
        } else if (memMode === 'save') {
          st[idx] = { pat: pat, bass: bass, bpm: bpm }; saveMemStore(st); buildSlots();
          $('msg').textContent = 'In Slot ' + (idx + 1) + ' gespeichert.';
        } else {
          delete st[idx]; saveMemStore(st); buildSlots();
          $('msg').textContent = 'Slot ' + (idx + 1) + ' gelöscht.';
        }
      });
    })(i);
    host.appendChild(b);
  }
}

['mLoad', 'mSave', 'mDel'].forEach(function (id) {
  $(id).addEventListener('click', function () {
    memMode = id === 'mLoad' ? 'load' : id === 'mSave' ? 'save' : 'del';
    ['mLoad', 'mSave', 'mDel'].forEach(function (x) { $(x).classList.toggle('act', x === id); });
    $('msg').textContent = 'Modus: ' + memMode.toUpperCase() + ' – Slot 1–8 wählen.';
  });
});

$('memb').addEventListener('click', function () { $('cb').classList.toggle('open'); });
$('cbx').addEventListener('click', function () { $('cb').classList.remove('open'); });

var touchUI = false;
try { touchUI = window.matchMedia('(pointer: coarse)').matches; } catch (_) {}
$('tlhelp').textContent = touchUI
  ? 'Tippe REC zum Aufnehmen, nochmal für PAUSE, WEITER zum Fortsetzen. PLAY hört die Aufnahme an. SELECT antippen, dann die blauen Griffe ziehen oder auf die Welle tippen, um einen Bereich zu markieren – mit ZOOM +/− und Wischen lässt er sich genauer treffen. DELETE schneidet die Auswahl heraus, CLEAR verwirft die ganze Aufnahme.'
  : 'Klicke REC zum Aufnehmen, nochmal für PAUSE, WEITER zum Fortsetzen. PLAY hört die Aufnahme an. SELECT anklicken, dann die blauen Griffe mit der Maus ziehen oder in die Welle klicken, um einen Bereich zu markieren – mit ZOOM +/− und dem Mausrad lässt er sich genauer treffen. DELETE schneidet die Auswahl heraus, CLEAR verwirft die ganze Aufnahme.';

function openInfo() { $('info').classList.add('open'); $('infoBtn').setAttribute('aria-expanded', 'true'); }
function closeInfo() {
  $('info').classList.remove('open'); $('infoBtn').setAttribute('aria-expanded', 'false');
  try { localStorage.setItem('t8help', '1'); } catch (_) {}
}
$('infoBtn').addEventListener('click', openInfo);
$('infox').addEventListener('click', closeInfo);
$('info').addEventListener('click', function (e) { if (e.target === $('info')) closeInfo(); });
document.addEventListener('keydown', function (e) { if (e.key === 'Escape' && $('info').classList.contains('open')) closeInfo(); });
var seenHelp; try { seenHelp = localStorage.getItem('t8help'); } catch (_) { seenHelp = '1'; }
if (!seenHelp) openInfo();

buildDrumKnobs(); buildBassKnobs(); buildEchoKnobs(); buildInsts(); buildKeys(); buildSteps(); buildSlots(); resetTimeline();
})();
