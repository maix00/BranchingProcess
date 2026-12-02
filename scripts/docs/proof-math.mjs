import fs from 'node:fs';
import { fileURLToPath } from 'node:url';
import { escapeHtml } from './site-layout.mjs';
const cache = JSON.parse(fs.readFileSync(fileURLToPath(new URL('../../docs/proofs/math.json', import.meta.url))));
export function renderMath(tex) { const html=cache.entries[tex]; if (!html || !html.includes('application/x-tex') || /<script|<iframe|javascript:/i.test(html)) throw Error(`Missing/unsafe pre-rendered math: ${tex}`); return html; }
export function renderProofText(text) { return text.split(/(\$[^$]+\$)/g).map(p=>p.startsWith('$') && p.endsWith('$') ? renderMath(p.slice(1,-1)) : escapeHtml(p)).join(''); }
