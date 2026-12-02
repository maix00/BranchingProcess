import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import { createAnnotationRenderer, validateAnnotations } from './render.mjs';
const adapters = {renderMath:s=>`<math>${s}</math>`,renderText:s=>s,escapeHtml:s=>String(s).replaceAll('<','&lt;')};
const entry = (id,scope) => ({id,label:scope,scope,symbols:['\\rho'],reviewStatus:'unknown',meaning:null,constraints:null,choiceOrder:null,motivation:null,uses:[],references:[]});
const fixture = {schemaVersion:1,declaration:{name:'Example.proof',sourceVersion:'test-version'},entries:[entry('growth','entrance.growth'),entry('window','corridor.window')]};
test('identical printed symbols in different scopes have distinct native targets',()=>{
 const r=createAnnotationRenderer(fixture,{...adapters,prefix:'first'});
 assert.match(r.links(['growth','window']),/#first-parameter-growth/);
 assert.match(r.links(['growth','window']),/#first-parameter-window/);
 const other=createAnnotationRenderer(fixture,{...adapters,prefix:'second'});
 assert.match(other.links(['growth']),/#second-parameter-growth/);
});
test('unknown annotation stays unknown and visible without JavaScript',()=>{
 const html=createAnnotationRenderer(fixture,adapters).glossary(['growth']);
 assert.match(html,/Meaning unknown/);assert.match(html,/Not yet documented or reviewed/);
 assert.doesNotMatch(html,/<script|<details|Source reviewed/);
});
test('reviewed entries need explanations; missing explicit scope links fail',()=>{
 const invalid=structuredClone(fixture);invalid.entries[0].reviewStatus='source-reviewed';
 assert.throws(()=>validateAnnotations(invalid),/Reviewed entry missing/);
 assert.throws(()=>createAnnotationRenderer(fixture,adapters).links(['guessed']),/Unresolved/);
});
test('real endpoint and speed proofs use the same schema with full source identity',()=>{
 const docs=['endpoint','speed'].map(name=>JSON.parse(fs.readFileSync(new URL(`../../../docs/visualizer/proofs/${name}/annotations.json`,import.meta.url))));
 docs.forEach(validateAnnotations);assert.notEqual(docs[0].declaration.name,docs[1].declaration.name);
 for(const d of docs){assert.match(d.declaration.name,/^ProbabilityTheory\./);assert.match(d.declaration.sourceVersion,/^[a-f0-9]{40}$/);assert(d.entries.length>=3);}
});
