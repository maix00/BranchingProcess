import {renderResearchArtifact} from './docs/research-assets.mjs';
import fs from 'node:fs';
import {renderInstant} from './docs/time.mjs';
import {siteHeader, breadcrumbs,sitePath,discoveryMetadata} from './docs/site-layout.mjs';
import {renderExperiment} from './docs/experiment-embed.mjs';
import {renderMath,renderProofText} from './docs/proof-math.mjs';
import { createAnnotationRenderer } from './docs/annotations/render.mjs';
import path from 'node:path';
import crypto from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const directory = path.join(root, 'docs/visualizer/proofs');
const bundle = JSON.parse(fs.readFileSync(path.join(root, 'docs/proofs/sources.json')));
const {pages} = JSON.parse(fs.readFileSync(path.join(root, 'docs/proofs/pilot.json')));
const mathBundle = JSON.parse(fs.readFileSync(path.join(root, 'docs/proofs/math.json')));
const parameters = JSON.parse(fs.readFileSync(path.join(root, 'docs/proofs/parameters.json')));
const captions = JSON.parse(fs.readFileSync(path.join(root, 'docs/proofs/figure-captions.json')));
const assumptionText = fs.readFileSync(path.join(root, 'docs/proofs/assumptions.txt'), 'utf8');
const records = JSON.parse(execFileSync('python3', ['-B', path.join(root, 'scripts/docs/proof-source-records.py')], { encoding: 'utf8' }));
const site = 'https://maix00.github.io/BranchingProcess/';
const repo = 'https://github.com/maix00/BranchingProcess';
const esc = s => String(s).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');
function check(ok,message) { if (!ok) throw Error(message); }
check(/^[a-f0-9]{40}$/.test(bundle.commit), 'source commit must be pinned');
for (const s of Object.values(bundle.sources)) {
  check(crypto.createHash('sha256').update(s.text).digest('hex') === s.sha256, `snapshot hash mismatch: ${s.path}`);
  check(!/^\s*(?:axiom|.*\bsorry\b)/m.test(s.text), `unreviewed axiom/sorry in ${s.path}`);
}
const math = renderMath;
const prose = renderProofText;
function source(key,needle) {
  const s = bundle.sources[key]; check(s,`unknown source ${key}`);
  const lines = s.text.split('\n');
  const start = needle ? lines.findIndex(line => line.includes(needle)) : 0;
  check(start >= 0, `missing source anchor: ${needle}`);
  return { ...s, line:start+1, url:`${repo}/blob/${bundle.commit}/${s.path}#L${start+1}`, excerpt:lines.slice(start,start+14).join('\n') };
}
function figure(id) {
  if(id==='entrance') {
    const destination=path.join(directory,'diagrams');fs.mkdirSync(destination,{recursive:true});
    fs.copyFileSync(path.join(root,'docs/proofs/figures/entrance-window.svg'),path.join(destination,'entrance-window.svg'));
    return `<figure><img class="proof-static-diagram" src="${sitePath}proofs/diagrams/entrance-window.svg" width="760" height="600" alt="Two static panels: stopped entrance with fresh continuation; the containing deterministic window of remaining durations."><figcaption>Schematic, not to scale. ${prose(captions[id])} <a href="${sitePath}proofs/diagrams/entrance-window.svg">Open the static diagram</a>.</figcaption></figure>`;
  }

  const shared = 'viewBox="0 0 760 260" role="img"';
  const diagrams = {
    tube: ['An auxiliary affine corridor with logarithmic width', 'An affine center and parallel boundaries enclose an auxiliary spinal path. Width is L = w log N. Root, capacity and terminal margins are checked separately; this is not a constraint on the full selected population.', '<path d="M65 215H710M65 215V30"/><polygon points="90,185 680,70 680,30 90,145" class="shade"/><path d="M90 165L680 50" stroke-dasharray="7 5"/><path d="M90 165L150 160L205 130L260 134L340 113L410 110L480 80L550 79L620 61L680 50"/><text x="115" y="55">auxiliary spine corridor</text><text x="410" y="170">logarithmic width</text><text x="170" y="245">root margin; capacity margin; terminal margin</text>'],
    tails: ['Negative-tail control and the upper mean close L¹', 'The error is split at c minus epsilon and c. A polynomial lower tail and an exponential far negative tail control the negative part; an upper mean estimate controls the total first moment.',
      '<path d="M55 170H715M360 150V190M460 150V190"/><rect x="55" y="85" width="305" height="55" class="shade"/><text x="70" y="115">lower tail + far-negative tail</text><text x="330" y="220">lower threshold</text><text x="455" y="220">target</text><text x="490" y="115">upper mean estimate</text><text x="100" y="45">first-moment identity (formula below)</text>'],
    entrance: ['Two stages on one pre-sampled environment', 'Entrance ends at a stopping time tau no later than T_N. Continuation runs for H_N minus tau using a fresh reserve field. Failure is treated separately by first-moment truncation.',
      '<path d="M50 150H710M220 130V170M320 130V170M710 130V170"/><rect class="shade" x="50" y="65" width="170" height="60"/><rect class="shade2" x="220" y="65" width="490" height="60"/><text x="60" y="100">growth trials</text><text x="350" y="100">stopped fresh continuation</text><text x="50" y="190">0</text><text x="210" y="190">entrance</text><text x="300" y="190">deadline</text><text x="685" y="190">horizon</text><text x="70" y="35">small entrance budget</text><text x="160" y="230">short entrance window; negligible failure mean</text>'],
    blocks: ['Finite-horizon comparisons sandwich the same speed', 'The lower block starts at full capacity. The upper restart block starts at one root. The expectation inequalities compare both blocks to the same fixed-capacity speed.',
      '<rect class="shade" x="35" y="30" width="690" height="75"/><rect class="shade2" x="35" y="130" width="690" height="75"/><text x="55" y="60">full-capacity block: lower comparison</text><text x="55" y="90">rescaled speed bounded from below</text><text x="55" y="160">single-root restart: upper comparison</text><text x="55" y="190">rescaled speed bounded from above</text><text x="145" y="245">first the time limit, then the capacity limit</text>']
  };
  const d = diagrams[id]; check(d,`unknown diagram ${id}`);
  return `<figure><svg ${shared} aria-labelledby="${id}-title ${id}-desc"><title id="${id}-title">${d[0]}</title><desc id="${id}-desc">${d[1]}</desc>${d[2]}</svg><figcaption>Schematic, not simulation data; not drawn to scale. ${prose(captions[id])}</figcaption></figure>`;
}
const assumptions = `<section id="assumptions"><h2>Model and hypotheses</h2>${assumptionText.trim().split(/\n\n/).map(p => `<p>${prose(p)}</p>`).join('')}<p><a href="${source('weight','def HasSpinalWeightTail').url}">Exact weak-tail predicate</a> · <a href="${source('moments','def HasLeftmostFirstMoment').url}">Exact moment predicate</a></p></section>`;
function annotationContext(page) {
  const ids = new Set(['model','scales',...page.steps.flatMap(step => step.parameters)]);
  const declarationSource = source(page.source, `theorem ${page.declaration}`);
  const document = {schemaVersion:1, declaration:{name:page.leanName,sourceVersion:bundle.commit,sourceUri:declarationSource.url}, entries:parameters.rows.filter(row => ids.has(row.id)).map(row => ({
    id:row.id,label:row.id,scope:`${bundle.commit}:${bundle.sources[row.source].path}:${row.scope}`,symbols:row.symbols,reviewStatus:row.reviewStatus,
    meaning:row.meaning,constraints:row.constraints,choiceOrder:row.choiceOrder,motivation:row.motivation,
    uses:page.steps.flatMap((step,i) => step.parameters.includes(row.id) ? [{label:step.title+(step.figure ? ' (with diagram)' : ''),href:`#step-${i+1}`,kind:'step'}] : []),
    references:[{label:'Lean lemma/source for this choice',href:source(row.source,row.needle).url,kind:'lemma'},...page.steps.flatMap((step,i) => step.figure && step.parameters.includes(row.id) ? [{label:`Diagram for step ${i+1}`,href:`#step-${i+1}`,kind:'figure'}] : [])]
  }))};
  return {document,renderer:createAnnotationRenderer(document,{renderMath:math,renderText:prose,escapeHtml:esc,prefix:page.id})};
}
function shell(title,description,route,body) {
 return `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>${esc(title)} — BranchingProcess</title><meta name="description" content="${esc(description)}"><meta name="robots" content="index,follow"><link rel="canonical" href="${site}proofs/${route}">${discoveryMetadata(title,description,`proofs/${route}`)}<link rel="stylesheet" href="${route ? '../../' : '../'}site.css"><link rel="stylesheet" href="${sitePath}catalogue.css"><link rel="stylesheet" href="${route ? '../' : './'}katex/katex.min.css"><link rel="stylesheet" href="${route ? '../' : './'}proofs.css"></head><body><a class="skip-link" href="#main">Skip to content</a>${siteHeader()}<main id="main" class="proof-page"><p class="eyebrow">Source-mapped mathematical exposition · pilot</p><h1>${esc(title)}</h1>${body}</main><footer class="site-footer"><a href="${repo}">GitHub source</a> · <a href="${site}proofs/">Proof index</a><p>Mathematical source snapshot: ${renderInstant(bundle.sourceInstant)}</p></footer><script src="${sitePath}local-time.js" defer></script>${body.includes('data-sequence')?`<script src="${sitePath}sequence-player.js" defer></script>`:''}</body></html>`;
}
const catalogue = JSON.parse(fs.readFileSync(path.join(root,'docs/site/catalogue.json')));
const provenance = `<aside class="provenance"><strong>Preflight snapshot, not the published main theorem version.</strong><p>Source commit <a href="${repo}/tree/${bundle.commit}"><code>${bundle.commit}</code></a> · <a href="${bundle.ci}">successful Lean CI at that commit</a>. Compared with main <code>${bundle.mainCompared.slice(0,10)}</code>. Lean checks the formal declarations; it does not certify the semantic equivalence of this prose. The mathematical exposition and selected dependency links were reviewed against the source; they are not an automatic proof translation or a complete dependency graph.</p></aside>`;
fs.mkdirSync(directory,{recursive:true});
for (const p of pages) {
 check(/^[a-z-]+$/.test(p.id),'invalid proof route');
 const annotations = annotationContext(p);
 const context = breadcrumbs([{title:'Topics',href:sitePath+'topics/'},{title:p.title,href:sitePath+'results/proof-'+p.id+'/'},{title:'Proof'}]) + `<p>Related topics: ${p.topics.map(id => {const t=catalogue.topics.find(t=>t.id===id);if(!t)throw Error('Unknown topic '+id);return `<a href="${sitePath}topics/${id}/">${esc(t.title)}</a>`;}).join(' · ')}</p>`;
 const experiments = catalogue.experiments.filter(x=>x.proofs.includes(p.id)).map(x=>renderResearchArtifact(x,sitePath)).join('');
 const matched = records[p.source].filter(r => r.name === p.declaration && r.type === 'theorem');
 check(matched.length === 1 && matched[0].full_name === p.leanName, `MerLean census missing/ambiguous or wrong namespace: ${p.declaration}`);
 const theorem=source(p.source,`theorem ${p.declaration}`);
 check(matched[0].line === theorem.line, 'MerLean/source line mismatch');
 check(!theorem.identicalToMain,'update provenance for main-identical theorem');
 const lines = theorem.text.split('\n'); const end = lines.findIndex((l,i)=>i>=theorem.line-1 && l.includes(':= by'));
 check(end >= theorem.line-1,'missing theorem body boundary');
 const statement=lines.slice(theorem.line-1,end+1).join('\n');
 const steps=p.steps.map((step,i)=>{
  const s=source(step.source,step.needle);

  return `<section id="step-${i+1}"><h2>${esc(step.title)}</h2>${annotations.renderer.links(step.parameters)}<p>${prose(step.text)}</p>${step.link ? `<p><a href="../${step.link}/">Read the ${esc(step.link)} proof →</a></p>` : ''}${step.figure ? figure(step.figure) : ''}<details><summary>Lean source mapping: ${esc(s.path.split('/').slice(-3).join('/'))}, line ${s.line}</summary><p><a href="${s.url}">Open immutable source at this step</a>. Selected reference, not a kernel-extracted dependency.</p><pre><code>${esc(s.excerpt)}</code></pre></details></section>`;
 }).join('');
 const toc=p.steps.map((s,i)=>`<li><a href="#step-${i+1}">${esc(s.title.replace(/^\d+\. /, ""))}</a></li>`).join('');
 const body=`${context}${provenance}<p class="lead">${prose(p.statement)}</p><div class="formula">${math(p.formula)}</div><p class="scope">${prose(p.scope)}</p>${annotations.renderer.links(["model","scales"])}${assumptions}<nav aria-label="Proof steps"><ol>${toc}</ol></nav>${steps}${annotations.renderer.glossary(annotations.document.entries.map(entry => entry.id))}<p><a href="annotations.json">Download scoped parameter annotations</a> · <a href="../annotation-schema.json">Annotation schema</a></p><section><h2>Exact formal statement</h2><p><a href="${theorem.url}">${esc(p.declaration)}</a></p><details><summary>Show all formal hypotheses and the conclusion</summary><pre><code>${esc(statement)}</code></pre></details></section>${experiments}`;
 fs.mkdirSync(path.join(directory,p.id),{recursive:true});
 fs.writeFileSync(path.join(directory,p.id,'annotations.json'),JSON.stringify(annotations.document,null,2)+'\n');
 fs.writeFileSync(path.join(directory,p.id,'index.html'),shell(p.title,p.description,`${p.id}/`,body));
}
fs.writeFileSync(path.join(directory,'index.html'),shell('Readable mathematical proofs','Source-mapped proofs of the first-moment endpoint limit, the single-root entrance and the asymptotic speed of N-branching random walks.','',`${provenance}<p class="lead">Read the argument in mathematical order, then open the exact Lean statement or the source behind each step. The diagrams explain estimates and stopping-time structure. They are not sampled paths.</p><ol class="proof-index">${pages.map(p=>`<li><h2><a href="${p.id}/">${esc(p.title)}</a></h2><p>${esc(p.description)}</p></li>`).join('')}</ol><h2>How these pages are produced</h2><p>A single structured proof record supplies the statements, steps, selected source mappings and diagrams. The static build reuses the pinned Apache-2.0 MerLean declaration census, validates snapshot hashes and source anchors and generates the HTML and exact formal-statement panels. Proof exposition remains an editorial mathematical task. No model API is called during the build.</p><p><a href="${repo}/blob/main/docs/proofs/README.md">Reproduction and upstream reuse audit</a> · <a href="sources.json">Download the pinned source snapshot and hashes</a> · <a href="pilot.json">Download the structured proof record</a></p>`));
fs.copyFileSync(path.join(root,'docs/proofs/sources.json'),path.join(directory,'sources.json'));
fs.copyFileSync(path.join(root,'docs/proofs/pilot.json'),path.join(directory,'pilot.json'));
console.log(`Generated ${pages.length} source-mapped proof pages from ${bundle.commit}.`);

fs.copyFileSync(path.join(root,'docs/proofs/schemas/proof-annotations.schema.json'),path.join(directory,'annotation-schema.json'));
