// Playback only: all mathematical frames are produced before publication.
for (const component of document.querySelectorAll('[data-sequence]')) {
  const frames=[...component.querySelectorAll('[data-sequence-frame]')];
  const controls=component.querySelector('.sequence-controls');
  const previous=component.querySelector('[data-sequence-prev]');
  const next=component.querySelector('[data-sequence-next]');
  const play=component.querySelector('[data-sequence-play]');
  const slider=component.querySelector('[data-sequence-range]');
  const status=component.querySelector('[data-sequence-status]');
  const motion=component.querySelector('[data-sequence-motion]');
  const reduced=matchMedia('(prefers-reduced-motion: reduce)');
  let index=component.dataset.staticFrame==='last'?frames.length-1:0, timer;
  function pause() { clearInterval(timer);timer=undefined;play.textContent='Play';play.setAttribute('aria-pressed','false'); }
  function show(value) {
    index=Math.max(0,Math.min(frames.length-1,value));
    frames.forEach((frame,i)=>{frame.hidden=i!==index;});
    previous.disabled=index===0;next.disabled=index===frames.length-1;
    slider.value=String(index+1);slider.setAttribute('aria-valuetext',`Frame ${index+1} of ${frames.length}`);
    status.textContent=`${index+1} / ${frames.length}`;
  }
  function applyMotionPreference() { pause();play.disabled=reduced.matches;motion.hidden=!reduced.matches; }
  previous.addEventListener('click',()=>{pause();show(index-1);});
  next.addEventListener('click',()=>{pause();show(index+1);});
  slider.addEventListener('input',()=>{pause();show(Number(slider.value)-1);});
  play.addEventListener('click',()=>{
    if(timer){pause();return;}
    if(reduced.matches)return;
    if(index===frames.length-1)show(0);
    play.textContent='Pause';play.setAttribute('aria-pressed','true');
    timer=setInterval(()=>{show(index+1);if(index===frames.length-1)pause();},1500);
  });
  reduced.addEventListener('change',applyMotionPreference);
  document.addEventListener('visibilitychange',()=>{if(document.hidden)pause();});
  controls.hidden=false;applyMotionPreference();show(index);
}
