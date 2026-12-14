window.t8err = function (m) {
  function add() {
    var d = document.createElement('div');
    d.style.cssText = 'position:fixed;left:0;right:0;top:0;z-index:99;background:#b00020;color:#fff;font:12px monospace;padding:6px 10px';
    d.textContent = 'Fehler: ' + m;
    document.body.appendChild(d);
  }
  if (document.body) add();
  else document.addEventListener('DOMContentLoaded', add);
};
window.onerror = function (m, s, l) {
  window.t8err(m + ' (Zeile ' + l + ')');
};
