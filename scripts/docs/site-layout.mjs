import fs from 'node:fs';
import {escapeHtml} from './html.mjs';
export {escapeHtml} from './html.mjs';
import {renderInstant} from './time.mjs';
export const siteUrl = 'https://maix00.github.io/BranchingProcess/';
export const sitePath = '/BranchingProcess/';
export const repositoryUrl = 'https://github.com/maix00/BranchingProcess';
// Reuse package metadata; homepage code does not maintain a second domain list.
export const projectDescription = JSON.parse(fs.readFileSync(new URL('../../lakefile.toml',import.meta.url),'utf8').match(/^description\s*=\s*(".*")$/m)[1]);
export function discoveryMetadata(title,description,route) {
 const structured = route === '' ? `<script type="application/ld+json">${JSON.stringify({'@context':'https://schema.org','@type':'SoftwareSourceCode',name:'BranchingProcess',description:projectDescription,codeRepository:repositoryUrl,programmingLanguage:'Lean 4',runtimePlatform:'Lean 4 with Mathlib',license:'https://www.apache.org/licenses/LICENSE-2.0'}).replaceAll('<','\\u003c')}</script>` : '';
 return `<link rel="icon" href="${sitePath}favicon.svg" type="image/svg+xml"><meta property="og:type" content="website"><meta property="og:title" content="${escapeHtml(title)} — BranchingProcess"><meta property="og:description" content="${escapeHtml(description)}"><meta property="og:url" content="${siteUrl}${route}"><meta property="og:image" content="${siteUrl}assets/branching-walk.png"><meta name="twitter:card" content="summary_large_image">${structured}`;
}

export function siteHeader() { return `<header class="site-header"><a class="wordmark" href="${sitePath}">Branching<span>Process</span></a><nav aria-label="Main navigation"><a href="${sitePath}topics/">Topics</a><a href="${sitePath}search/">Find a result</a><a href="${sitePath}install/">Install and use</a><a href="${repositoryUrl}">GitHub ↗</a></nav></header>`; }
export function breadcrumbs(items) { return `<nav aria-label="Breadcrumb"><ol class="breadcrumbs"><li><a href="${sitePath}">Home</a></li>${items.map(i=>`<li>${i.href ? `<a href="${i.href}">${escapeHtml(i.title)}</a>` : `<span aria-current="page">${escapeHtml(i.title)}</span>`}</li>`).join('')}</ol></nav>`; }
export function sitePage({title,description,route,body,script='',sourceInstant}) { return `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>${escapeHtml(title)} — BranchingProcess</title><meta name="description" content="${escapeHtml(description)}"><meta name="robots" content="index,follow"><link rel="canonical" href="${siteUrl}${route}">${discoveryMetadata(title,description,route)}<link rel="stylesheet" href="${sitePath}site.css"><link rel="stylesheet" href="${sitePath}catalogue.css"><link rel="stylesheet" href="${sitePath}proofs/katex/katex.min.css"></head><body><a class="skip-link" href="#main">Skip to content</a>${siteHeader()}<main id="main" class="catalogue-page">${body}</main><footer class="site-footer"><a href="${sitePath}topics/">Mathematical topics</a> · <a href="${sitePath}install/">Install and use</a> · <a href="${repositoryUrl}">Source and issue tracker</a> · <a href="${repositoryUrl}/blob/main/CITATION.cff">Cite this software</a>${sourceInstant ? `<p>Tools source snapshot: ${renderInstant(sourceInstant)}</p>` : ''}</footer><script src="${sitePath}local-time.js" defer></script>${script}</body></html>`; }
