(() => {
// Convert only explicitly marked instants. Date-only values are never inferred.
const visitorZone=Intl.DateTimeFormat().resolvedOptions().timeZone;
for(const element of document.querySelectorAll('time[data-local-time]')){
 const source=element.getAttribute('datetime');
 if(!/^\d{4}-\d\d-\d\dT.*(?:Z|[+-]\d\d:\d\d)$/.test(source))continue;
 const instant=new Date(source);if(!Number.isFinite(instant.getTime()))continue;
 const formatter=new Intl.DateTimeFormat(undefined,{timeZone:visitorZone,year:'numeric',month:'short',day:'2-digit',hour:'2-digit',minute:'2-digit',second:'2-digit',timeZoneName:'longOffset'});
 element.textContent=`${formatter.format(instant)} (${visitorZone})`;
}

})();
