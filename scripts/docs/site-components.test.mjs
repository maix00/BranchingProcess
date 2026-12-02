import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import {renderExperiment,validateExperiment} from './experiment-embed.mjs';
import {renderInstant} from './time.mjs';
import {discoveryMetadata,projectDescription} from './site-layout.mjs';

const fixture = JSON.parse(fs.readFileSync(new URL('../../docs/visualizer/experiments/initial-exponents/experiment.json',import.meta.url)));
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
