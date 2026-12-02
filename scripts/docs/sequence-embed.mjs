import {escapeHtml as escape} from './html.mjs';

// Producer-independent: consumes existing frames, never computes a model.
export function validateSequence(data) {
  if (data.schema !== 'mathematical-sequence-v1' || !/^[a-z0-9-]+$/.test(data.id)) throw Error('Unknown sequence schema or id');
  if (!['proof-schematic','simulation'].includes(data.kind)) throw Error('Sequence needs an explicit mathematical kind');
  if (!data.title || !data.question || !data.provenance?.sourceRef || !data.provenance?.description) throw Error('Sequence needs a question and provenance');
  if (!Array.isArray(data.frames) || data.frames.length < 2) throw Error('Sequence needs at least two frames');
  for (const frame of data.frames) {
    if (!/^[A-Za-z0-9_-]+\.svg$/.test(frame.asset) || !frame.alt || !frame.caption) throw Error('Invalid sequence frame or missing explanation');
  }
  return data;
}

export function renderSequence(data, {base, renderText=escape, staticFrame='all', manifestFile='sequence.json'}={}) {
  validateSequence(data);
  const id=`sequence-${data.id}`;
  return `<section class="math-sequence" id="${id}" data-sequence data-static-frame="${staticFrame}">
    <h3>${escape(data.title)}</h3>
    <p class="sequence-kind">${data.kind==='proof-schematic'?'Proof schematic':'Precomputed simulation'}</p>
    <p>${renderText(data.question)}</p>
    <div class="sequence-controls" hidden>
      <button type="button" data-sequence-prev aria-label="Previous frame">Previous</button>
      <button type="button" data-sequence-play>Play</button>
      <button type="button" data-sequence-next aria-label="Next frame">Next</button>
      <label for="${id}-frame">Frame</label>
      <input id="${id}-frame" data-sequence-range type="range" min="1" max="${data.frames.length}" value="1" step="1">
      <output data-sequence-status for="${id}-frame">1 / ${data.frames.length}</output>
      <p data-sequence-motion hidden>Reduced motion: use Previous, Next, or the frame slider.</p>
    </div>
    <ol class="sequence-frames">${data.frames.map((frame,index)=>`<li data-sequence-frame ${staticFrame==='last' && index!==data.frames.length-1?'hidden':''}><figure><img src="${escape(base)}/${escape(frame.asset)}" loading="lazy" decoding="async" width="${Number(frame.width)||760}" height="${Number(frame.height)||300}" alt="${escape(frame.alt)}"><figcaption><strong>${data.kind==='proof-schematic'?'Step':'Frame'} ${index+1}.</strong> ${renderText(frame.caption)} <a class="frame-original" href="${escape(base)}/${escape(frame.asset)}">Open full-size SVG</a>${frame.links?.length?`<p>${frame.links.map(link=>`<a href="${escape(link.href)}">${escape(link.label)}</a>`).join(' · ')}</p>`:''}</figcaption></figure></li>`).join('')}</ol>
    <details><summary>Source and interpretation</summary><p>${renderText(data.provenance.description)}</p><p>Source version: <code>${escape(data.provenance.sourceRef)}</code>. ${data.provenance.sourceUri?`<a href="${escape(data.provenance.sourceUri)}">Open exact source</a>`:''}</p><p><a href="${escape(base)}/${escape(manifestFile)}">${data.kind==='simulation'?'Download the numerical artifact':'Download the portable sequence manifest'}</a></p></details>
  </section>`;
}
