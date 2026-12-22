// Mobile nav toggle
document.addEventListener('DOMContentLoaded', () => {
  const toggle = document.querySelector('.nav-toggle');
  const links = document.querySelector('.nav-links');
  if (toggle && links) {
    toggle.addEventListener('click', () => links.classList.toggle('open'));
    links.querySelectorAll('a').forEach(a =>
      a.addEventListener('click', () => { links.classList.remove('open'); a.blur(); })
    );
  }

  // Init homepage quote if present
  if (document.getElementById('quoteText') && typeof getRandomQuote === 'function') {
    nextQuote();
  }

  // Spawn particles in hero
  const particleBox = document.getElementById('particles');
  if (particleBox) {
    function spawnParticle() {
      const p = document.createElement('div');
      p.className = 'particle';
      p.style.left = Math.random() * 100 + '%';
      p.style.top = 40 + Math.random() * 50 + '%';
      p.style.animationDuration = (3 + Math.random() * 3) + 's';
      p.style.animationDelay = '0s';
      const hue = Math.random() > 0.5 ? '43,70%,55%' : '0,60%,45%';
      p.style.background = 'hsl(' + hue + ')';
      p.style.width = p.style.height = (2 + Math.random() * 3) + 'px';
      particleBox.appendChild(p);
      setTimeout(() => p.remove(), 6000);
    }
    setInterval(spawnParticle, 200);
  }

  // Subject filter (research page): buttons, and research.html#physics from the menu
  const filterBtns = document.querySelectorAll('.filter-btn');
  if (filterBtns.length) {
    const cats = Array.from(filterBtns, b => b.dataset.cat);
    const applyCat = cat => {
      if (!cats.includes(cat)) cat = 'all';
      filterBtns.forEach(b => b.classList.toggle('active', b.dataset.cat === cat));
      document.querySelectorAll('.card[data-cat]').forEach(card => {
        card.style.display = (cat === 'all' || card.dataset.cat === cat) ? '' : 'none';
      });
    };
    const fromHash = scroll => {
      const cat = location.hash.replace('#', '');
      applyCat(cat);
      const bar = document.querySelector('.filter-bar');
      if (scroll && cats.includes(cat) && bar) bar.scrollIntoView({ block: 'start' });
    };
    filterBtns.forEach(btn => btn.addEventListener('click', () => {
      history.replaceState(null, '', '#' + btn.dataset.cat);
      applyCat(btn.dataset.cat);
    }));
    window.addEventListener('hashchange', () => fromHash(true));
    fromHash(!!location.hash);
  }
});

// Quote widget
function nextQuote(category) {
  if (typeof getRandomQuote !== 'function') return;
  const q = getRandomQuote(category || 'all');
  if (!q) return;
  const t = document.getElementById('quoteText');
  const a = document.getElementById('quoteAuthor');
  const e = document.getElementById('quoteEra');
  if (t) t.textContent = '\u201C' + q.q + '\u201D';
  if (a) a.textContent = '\u2014 ' + q.a.toUpperCase();
  if (e) e.textContent = q.era + ' \u00B7 ' + q.civ;
}
