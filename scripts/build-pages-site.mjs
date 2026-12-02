import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import './build-proof-pages.mjs';
import {catalogueRoutes} from './build-catalogue.mjs';
import {sitePage,sitePath as S,siteUrl,repositoryUrl as R,escapeHtml as e,breadcrumbs} from './docs/site-layout.mjs';
const root=path.resolve(path.dirname(fileURLToPath(import.meta.url)),'..');
const site=path.join(root,'docs/visualizer');
const catalogue=JSON.parse(fs.readFileSync(path.join(root,'docs/site/catalogue.json')));
const manifest=JSON.parse(fs.readFileSync(path.join(site,'manifest.json')));
const entries=manifest.objects.map(item=>{
 if(item.status!=='verified' || !fs.existsSync(path.join(root,item.source)))throw Error(`Unverified/missing API source ${item.id}`);
 return `<article class="result-card" id="${e(item.id)}"><p class="eyebrow">${e(item.kind)}</p><h2>${e(item.title)}</h2><p class="source-name"><code>${e(item.leanName)}</code></p><p>${e(item.summary)}</p><pre><code>${e(item.statement)}</code></pre><p><a href="${S}results/${item.id}/">Statement, topics and dependencies</a> · <a href="${R}/blob/main/${item.source}">Lean source</a></p><details><summary>Selected declaration dependencies</summary><ul>${item.dependencies.map(name=>`<li><code>${e(name)}</code></li>`).join('')}</ul></details></article>`;
}).join('');
fs.writeFileSync(path.join(site,'api/index.html'),sitePage({title:'Lean declaration index',description:'Source-linked Lean declarations, formal statement sketches and selected dependencies.',route:'api/',sourceInstant:catalogue.packages.sourceInstant,body:`${breadcrumbs([{title:'Lean declaration index'}])}<h1>Lean declaration index</h1><p>These selected declarations are checked by Lean in the required build. <a href="${S}search/">Find by name or topic</a>. Statement sketches below are raw formal notation; result pages give context and catalogue links.</p>${entries}`}));
const proofRoutes=JSON.parse(fs.readFileSync(path.join(root,'docs/proofs/pilot.json'))).pages.map(p=>`proofs/${p.id}/`);
const routes=[...new Set([...catalogueRoutes,'api/','proofs/',...proofRoutes])];
fs.writeFileSync(path.join(site,'robots.txt'),`User-agent: *\nAllow: /\nSitemap: ${siteUrl}sitemap.xml\n`);
fs.writeFileSync(path.join(site,'sitemap.xml'),`<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n${routes.map(route=>`  <url><loc>${siteUrl}${route}</loc></url>`).join('\n')}\n</urlset>\n`);
for(const route of routes){
 const file=path.join(site,route,'index.html');
 if(!fs.existsSync(file))throw Error('Missing page '+route);
 const html=fs.readFileSync(file,'utf8');
 if(!html.includes('property="og:url"') || !html.includes('rel="icon"'))throw Error('Missing discovery/share metadata '+route);
 if(!/<title>[^<]+<\/title>/.test(html) || !html.includes('name="description"') || !html.includes('name="robots" content="index,follow"') || !html.includes(`rel="canonical" href="${siteUrl}${route}"`))throw Error('Missing SEO metadata '+route);
 for(const [,target] of html.matchAll(/(?:href|src)="([^"]+)"/g)){
  const url=new URL(target,siteUrl+route);
  if(url.origin!==new URL(siteUrl).origin)continue;
  const prefix=new URL(siteUrl).pathname;
  if(!url.pathname.startsWith(prefix))throw Error('Internal URL escapes project: '+target);
  const relative=decodeURIComponent(url.pathname.slice(prefix.length));
  const destination=path.join(site,relative,url.pathname.endsWith('/')?'index.html':'');
  if(!fs.existsSync(destination))throw Error(`Broken link from ${route}: ${target}`);
  if(url.hash && destination.endsWith('.html')){
   const destinationHtml=fs.readFileSync(destination,'utf8');
   if(!destinationHtml.includes(`id="${decodeURIComponent(url.hash.slice(1))}"`))throw Error(`Broken fragment from ${route}: ${target}`);
  }
 }
}
for(const route of ['lab','simulation'])if(fs.existsSync(path.join(site,route,'index.html')))throw Error(`Retired standalone page was regenerated: ${route}`);
const home=fs.readFileSync(path.join(site,'index.html'),'utf8');
if(!home.includes('Lean 4 + Mathlib') || !home.includes('Browse topics'))throw Error('Homepage lacks library/catalogue entry points');
const structured=JSON.parse(home.match(/<script type="application\/ld\+json">(.*?)<\/script>/s)?.[1] || 'null');
if(structured?.['@type']!=='SoftwareSourceCode' || structured.codeRepository!==R)throw Error('Homepage lacks source software metadata');
console.log(`Built and checked ${routes.length} static routes; retired simulation pages absent.`);
