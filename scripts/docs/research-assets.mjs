import fs from 'node:fs';
import path from 'node:path';
import os from 'node:os';
import {fileURLToPath} from 'node:url';
import {execFileSync} from 'node:child_process';
import {renderTrajectory} from './numerical-trajectory.mjs';
import {renderExperiment} from './experiment-embed.mjs';

const root=fileURLToPath(new URL('../../',import.meta.url));
const prepared=new Set();
export function renderResearchArtifact(record,sitePrefix) {
 const file=path.join(root,'docs/visualizer',record.artifact);
 const data=JSON.parse(fs.readFileSync(file));
 const directory=path.dirname(file),base=sitePrefix+path.posix.dirname(record.artifact);
 if(data.schema!=='frontier-trajectory-v1')return renderExperiment(data,base);
 if(!prepared.has(file)) {
  const temp=fs.mkdtempSync(path.join(os.tmpdir(),'trajectory-component-'));
  try {
   const html=path.join(temp,'component.html');
   execFileSync(process.execPath,[path.join(root,'scripts/export-math-sequence.mjs'),'--input',directory,'--output',html]);
   execFileSync('python3',['-B','-c',`import sys,zipfile,pathlib
info=zipfile.ZipInfo('component.html',(1980,1,1,0,0,0))
info.create_system=3
info.external_attr=0o100644 << 16
with zipfile.ZipFile(sys.argv[2],'w',compression=zipfile.ZIP_STORED) as archive:
 archive.writestr(info,pathlib.Path(sys.argv[1]).read_bytes())`,html,path.join(directory,'component.zip')]);
  } finally {fs.rmSync(temp,{recursive:true,force:true});}
  prepared.add(file);
 }
 return renderTrajectory(data,base);
}
