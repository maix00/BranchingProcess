import {escapeHtml} from './html.mjs';
export function renderInstant(iso) {
 if(!/^\d{4}-\d\d-\d\dT.*(?:Z|[+-]\d\d:\d\d)$/.test(iso))throw Error('An instant needs an explicit source offset');
 const utc=new Date(iso).toISOString();
 return `<time data-local-time datetime="${utc}" data-utc-original="${utc}" title="Source timestamp: ${escapeHtml(iso)}">${utc.replace('T',' ').replace('.000Z',' UTC')}</time>`;
}
