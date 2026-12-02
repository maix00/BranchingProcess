// Optional documentation tool. Normal site builds need no npm packages.
const fs = require('node:fs');
const path = require('node:path');
const root = path.resolve(__dirname, '../..');
const katex = require(path.resolve(process.argv[2] || path.join(__dirname, 'math-renderer/node_modules/katex')));
if (katex.version !== '0.19.1') throw Error('Use pinned KaTeX 0.19.1');
const assetRoot = path.join(root,'docs/visualizer/proofs/katex');
fs.mkdirSync(assetRoot,{recursive:true});
const packageRoot = path.dirname(require.resolve(path.resolve(process.argv[2] || path.join(__dirname,'math-renderer/node_modules/katex')) + '/package.json'));
fs.copyFileSync(path.join(packageRoot,'dist/katex.min.css'),path.join(assetRoot,'katex.min.css'));
fs.cpSync(path.join(packageRoot,'dist/fonts'),path.join(assetRoot,'fonts'),{recursive:true});
fs.copyFileSync(path.join(packageRoot,'LICENSE'),path.join(assetRoot,'LICENSE'));
const formulas = new Set();
function collect(value) {
  if (typeof value === 'string') for (const m of value.matchAll(/\$([^$]+)\$/g)) formulas.add(m[1]);
  else if (Array.isArray(value)) value.forEach(collect);
  else if (value && typeof value === 'object') Object.values(value).forEach(collect);
}
for (const file of ['pilot.json', 'parameters.json']) collect(JSON.parse(fs.readFileSync(path.join(root, 'docs/proofs', file))));
collect(fs.readFileSync(path.join(root, 'docs/proofs/assumptions.txt'), 'utf8'));
collect(JSON.parse(fs.readFileSync(path.join(root, 'docs/proofs/figure-captions.json'), 'utf8')));
for (const row of JSON.parse(fs.readFileSync(path.join(root, 'docs/proofs/parameters.json'))).rows) { formulas.add(row.symbol); for (const symbol of row.symbols || []) formulas.add(symbol); }
const pilot = JSON.parse(fs.readFileSync(path.join(root, 'docs/proofs/pilot.json')));
for (const page of pilot.pages) formulas.add(page.formula);
const entries = Object.fromEntries([...formulas].sort().map(tex => [tex, katex.renderToString(tex, {output:'htmlAndMathml',throwOnError:true,strict:'error',trust:false})]));
fs.writeFileSync(path.join(root,'docs/proofs/math.json'), JSON.stringify({renderer:'KaTeX',version:katex.version,output:'HTML+MathML',entries},null,2)+'\n');
console.log(`Pre-rendered ${formulas.size} TeX expressions to semantic MathML.`);
