import test from 'node:test';
import assert from 'node:assert/strict';
import {renderExperiment,validateExperiment} from './experiment-embed.mjs';
import {renderInstant} from './time.mjs';
import {discoveryMetadata,projectDescription} from './site-layout.mjs';
import {renderSequence,validateSequence} from './sequence-embed.mjs';
import fs from 'node:fs';
import {renderTrajectory,validateTrajectory} from './numerical-trajectory.mjs';

const fixture = {artifact_schema:'research-experiment-v1',id:'unit-fixture',title:'Renderer fixture',question:'Does the renderer preserve metadata?',software:{name:'fixture-producer',version:'1',source_ref:'pinned-fixture'},parameters:{seed:1,replicates:2},units:{value:'dimensionless'},model_conditions:['Unit fixture only'],uncertainty:'Fixture uncertainty',limitations:'Not scientific data',reproduce:'fixture-command',table:{columns:[{key:'value',label:'Value'}],rows:[{value:1},{value:2}]},assets:{svg:'fixture.svg',alt:'Unit-test fixture'}};
test('numerical adapter retains numerical methods, raw data and complete static fallbacks',()=>{
 const data=JSON.parse(fs.readFileSync(new URL('../../docs/visualizer/experiments/early-time-endpoint/trajectory.json',import.meta.url)));
 const html=renderTrajectory(data,'/artifacts/numerical');
 assert.match(html,/frontier/);
 assert.match(html,/Raw|raw/);
 assert.match(html,/replicate seeds/);
 assert.match(html,/Realized scaled time/);
 assert.equal((html.match(/data-static-frame="last"/g)||[]).length,2);
 assert.equal((html.match(/data-sequence-frame /g)||[]).length,20);
 assert.doesNotMatch(html,/Proof schematic/);
 assert.throws(()=>validateTrajectory({...data,schema:'mathematical-sequence-v1'}),/Numerical artifact/);
 assert.throws(()=>validateTrajectory({...data,uncertainty:undefined}),/Missing numerical/);
});
test('portable sequence exposes every explained frame without JS and no autoplay',()=>{
 const data={schema:'mathematical-sequence-v1',id:'two-stages',title:'Two stages',kind:'proof-schematic',question:'Why split the horizon?',provenance:{sourceRef:'pinned-source',description:'Reviewed schematic.'},frames:[{asset:'entrance.svg',alt:'Entrance interval',caption:'Grow the population.'},{asset:'continue.svg',alt:'Remaining interval',caption:'Continue from the stopping time.'}]};
 const html=renderSequence(data,{base:'/frames'});
 assert.equal((html.match(/data-sequence-frame/g)||[]).length,2);
 assert.match(html,/class="sequence-controls" hidden/);
 assert.match(html,/Grow the population/);
 assert.match(html,/Continue from the stopping time/);
 assert.doesNotMatch(html,/autoplay|setInterval|<script/);
 assert.throws(()=>validateSequence({...data,kind:'unknown'}),/explicit mathematical kind/);
 assert.throws(()=>validateSequence({...data,frames:[data.frames[0]]}),/at least two/);
 assert.throws(()=>validateSequence({...data,frames:[data.frames[0],{...data.frames[1],asset:'../escape.svg'}]}),/Invalid sequence frame/);
});
test('homepage discovery metadata preserves package identity without featured results',()=>{
 const html=discoveryMetadata('Library','A description','');
 const data=JSON.parse(html.match(/<script type="application\/ld\+json">(.*?)<\/script>/s)[1]);
 assert.equal(data['@type'],'SoftwareSourceCode');
 assert.equal(data.description,projectDescription);
 assert.equal(data.programmingLanguage,'Lean 4');
 assert.match(html,/property="og:url" content="https:\/\/maix00.github.io\/BranchingProcess\/"/);
 assert.doesNotMatch(discoveryMetadata('Result','Description','results/example/'),/ld\+json/);
});
test('portable artifact renders static data and deliberate optional motion',()=>{
 const data=structuredClone(fixture);
 data.assets.video='diagnostic.mp4';
 const html=renderExperiment(data,'/artifacts/test');
 assert.match(html,/<tbody>/);
 assert.match(html,/loading="lazy"/);
 assert.match(html,/<video controls preload="none"/);
 assert.doesNotMatch(html,/autoplay|<script/);
 assert.match(html,/schema.json/);
 assert.match(html,/replicate seeds/);
});
test('unknown schema, missing provenance and unsafe asset paths fail',()=>{
 assert.throws(()=>validateExperiment({...fixture,artifact_schema:'unknown'}),/Unversioned/);
 assert.throws(()=>validateExperiment({...fixture,software:{version:'1'}}),/Unversioned/);
 assert.throws(()=>validateExperiment({...fixture,uncertainty:undefined}),/Missing/);
 assert.throws(()=>renderExperiment({...fixture,assets:{...fixture.assets,svg:'../escape.svg'}},'/artifacts'),/Invalid artifact/);
});
test('instant fallback retains source offset and normalized UTC; calendar dates are rejected',()=>{
 const html=renderInstant('2026-12-02T15:55:02+08:00');
 assert.match(html,/datetime="2026-12-02T07:55:02.000Z"/);
 assert.match(html,/2026-12-02 07:55:02 UTC/);
 assert.match(html,/Source timestamp: 2026-12-02T15:55:02\+08:00/);
 assert.throws(()=>renderInstant('2026-12-02'),/explicit source offset/);
 assert.throws(()=>renderInstant('2026-12-02T07:55:02'),/explicit source offset/);
});
