// Export a reusable offline HTML component; no site server or model is needed.
import fs from 'node:fs';
import path from 'node:path';
import {renderSequence} from './docs/sequence-embed.mjs';
import {escapeHtml} from './docs/html.mjs';
import {renderTrajectory} from './docs/numerical-trajectory.mjs';

const args=process.argv.slice(2);
const option=name=>args[args.indexOf(name)+1];
if(!args.includes('--input') || !args.includes('--output')) throw Error('Usage: node scripts/export-math-sequence.mjs --input FRAME_DIRECTORY --output COMPONENT.html');
const input=path.resolve(option('--input')), output=path.resolve(option('--output'));
const manifest=fs.existsSync(path.join(input,'trajectory.json'))?'trajectory.json':'sequence.json';
const data=JSON.parse(fs.readFileSync(path.join(input,manifest)));
const frames=manifest==='trajectory.json'?data.cases.flatMap(item=>item.frames):data.frames;
let component=manifest==='trajectory.json'?renderTrajectory(data,'sequence-assets',{componentDownload:false}):renderSequence(data,{base:'sequence-assets'});
for(const frame of frames){
 const embedded='data:image/svg+xml;base64,'+fs.readFileSync(path.join(input,frame.asset)).toString('base64');
 component=component.replace(`src="sequence-assets/${frame.asset}"`,`src="${embedded}"`);
 component=component.replace(`href="sequence-assets/${frame.asset}"`,`href="${embedded}" download="${frame.asset}"`);
}
for(const filename of [manifest,'schema.json']) { const content=filename===manifest?JSON.stringify(data,null,2):fs.readFileSync(path.join(input,filename),'utf8'); component=component.replaceAll(`href="sequence-assets/${filename}"`,`href="data:application/json;base64,${Buffer.from(content).toString('base64')}" download="${filename}"`); }
const css=fs.readFileSync(new URL('../docs/visualizer/catalogue.css',import.meta.url),'utf8');
const js=fs.readFileSync(new URL('../docs/visualizer/sequence-player.js',import.meta.url),'utf8');
const html=`<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>${escapeHtml(data.title)}</title><style>body{max-width:900px;margin:auto;padding:16px;font-family:system-ui;color:#183138;line-height:1.7}a{color:#165c71}button:focus-visible,input:focus-visible{outline:3px solid #9b5e16;outline-offset:3px}${css}</style></head><body>${component}<script>${js}</script></body></html>`;
fs.mkdirSync(path.dirname(output),{recursive:true});fs.writeFileSync(output,html);
console.log(`Exported ${frames.length} SVG frames into one offline HTML component: ${output}`);
