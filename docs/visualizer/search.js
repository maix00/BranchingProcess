// Progressive enhancement only: the complete static index is readable without JS.
const controls=document.querySelector('#search-controls');
const input=document.querySelector('#result-query');
const count=document.querySelector('#result-count');
const cards=[...document.querySelectorAll('[data-search]')];
controls.hidden=false;
input.addEventListener('input',()=>{
 const words=input.value.toLowerCase().trim().split(/\s+/).filter(Boolean);
 let shown=0;
 for(const card of cards){card.hidden=!words.every(word=>card.dataset.search.includes(word));if(!card.hidden)shown++;}
 count.textContent=`${shown} of ${cards.length} results`;
});
