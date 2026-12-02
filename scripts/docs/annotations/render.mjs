// Generic static annotation renderer. No Lean, project text, DOM, or network dependency.
export function validateAnnotations(document) {
  if (document.schemaVersion !== 1 || !document.declaration?.name || !document.declaration?.sourceVersion) throw Error('Annotation declaration identity/version missing');
  const seen = new Set();
  for (const entry of document.entries) {
    if (!/^[a-z][a-z0-9-]*$/.test(entry.id) || seen.has(entry.id)) throw Error('Duplicate/invalid annotation id');
    seen.add(entry.id);
    if (typeof entry.scope !== 'string' || !entry.scope || typeof entry.label !== 'string' || !entry.label || !Array.isArray(entry.symbols) || entry.symbols.length === 0 || entry.symbols.some(s => typeof s !== 'string' || !s)) throw Error('Explicit scope and symbols required');
    if (!['source-reviewed','pending','unknown'].includes(entry.reviewStatus)) throw Error('Unknown review status');
    for (const field of ['meaning','constraints','choiceOrder','motivation']) {
      if (entry[field] !== null && typeof entry[field] !== 'string') throw Error(`Invalid ${field}`);
      if (entry.reviewStatus === 'source-reviewed' && !entry[field]) throw Error(`Reviewed entry missing ${field}`);
    }
    for (const ref of [...entry.uses, ...entry.references]) {
      if (!ref.label || !/^(?:#[A-Za-z0-9_-]+|https:\/\/[^\s]+)$/.test(ref.href)) throw Error('Invalid annotation reference');
    }
  }
  return document;
}
export function createAnnotationRenderer(document, {renderMath, renderText, escapeHtml, prefix = 'proof'}) {
  validateAnnotations(document);
  if (!/^[a-z][a-z0-9-]*$/.test(prefix)) throw Error('Invalid anchor prefix');
  const anchor = entry => `${prefix}-parameter-${entry.id}`;
  const entries = new Map(document.entries.map(e => [e.id,e]));
  function links(ids) {
    return `<nav class="symbol-links" aria-label="Parameter explanations">${ids.map(id => {
      const entry = entries.get(id); if (!entry) throw Error(`Unresolved annotation scope: ${id}`);
      return `<span class="parameter-scope">${escapeHtml(entry.label)}: ${entry.symbols.map(symbol => `<a href="#${anchor(entry)}">${renderMath(symbol)}<span class="sr-only"> (${escapeHtml(entry.label)} scope)</span></a>`).join(' ')}</span>`;
    }).join(' ')}</nav>`;
  }
  const reference = ref => `<a href="${escapeHtml(ref.href)}">${escapeHtml(ref.label)}</a>`;
  function glossary(ids) {
    return `<section class="parameter-guide" id="${prefix}-parameters"><h2>Parameter glossary</h2><p>Choose a symbol beside a proof step to jump here. Entries remain visible without JavaScript. Identical letters in different scopes need not mean the same parameter.</p>${ids.map(id => {
      const entry = entries.get(id); if (!entry) throw Error(`Unresolved annotation scope: ${id}`);
      const status = {'source-reviewed':'Source reviewed (explanatory text)','pending':'Pending review','unknown':'Meaning unknown'}[entry.reviewStatus];
      return `<article id="${anchor(entry)}" tabindex="-1"><h3>${entry.symbols.map(renderMath).join(' ')} <small>(${escapeHtml(entry.label)} scope)</small></h3><p class="annotation-status">${status}</p><dl>${[['meaning','Meaning'],['constraints','Range and constraints'],['choiceOrder','Order of choice'],['motivation','Role and scale']].map(([key,label]) => `<dt>${label}</dt><dd>${entry[key] === null ? 'Not yet documented or reviewed.' : renderText(entry[key])}</dd>`).join('')}</dl><p>Used in: ${entry.uses.length ? entry.uses.map(reference).join(' · ') : 'No use step has been assigned.'}</p><p>References: ${entry.references.length ? entry.references.map(reference).join(' · ') : 'No reference assigned.'}</p></article>`;
    }).join('')}</section>`;
  }
  return {links,glossary};
}
