"""Optional browser QA: pip install playwright; supply an installed Chromium.
Run against a local preview or the deployed project URL. Not a Lean dependency.
"""
from pathlib import Path
import argparse
from playwright.sync_api import sync_playwright,expect
import json,xml.etree.ElementTree as ET,urllib.request
parser=argparse.ArgumentParser()
parser.add_argument('--base',default='http://127.0.0.1:18772/BranchingProcess/')
parser.add_argument('--chromium',required=True)
args=parser.parse_args()
base=args.base.rstrip('/')+'/'
with urllib.request.urlopen(base+'sitemap.xml') as r:
 routes=[x.text.split('/BranchingProcess/')[1] for x in ET.fromstring(r.read()).iter('{http://www.sitemaps.org/schemas/sitemap/0.9}loc')]
assert 'lab/' not in routes and 'simulation/' not in routes
with sync_playwright() as p:
 browser=p.chromium.launch(executable_path=args.chromium,headless=True)
 for width in [1440,390]:
  ctx=browser.new_context(viewport={'width':width,'height':1000},java_script_enabled=False,reduced_motion='reduce')
  page=ctx.new_page();errors=[];page.on('pageerror',lambda e:errors.append(str(e)))
  for route in routes:
   res=page.goto(base+route);assert res.status==200,(route,res.status)
   assert page.locator('h1').inner_text()
   assert page.evaluate('document.documentElement.scrollWidth<=innerWidth'),(width,route,'overflow')
   assert not page.locator('a[href*="/BranchingProcess/lab/"],a[href*="/BranchingProcess/simulation/"]').count()
   times=page.locator('time[data-local-time]');assert times.count()==1
   assert 'UTC' in times.first.inner_text()
  assert not errors
  page.goto(base);page.get_by_role('link',name='Convergence and integrability',exact=True).click()
  page.get_by_role('link',name='The L¹ endpoint limit, including a = 0',exact=True).click()
  assert '/results/proof-endpoint/' in page.url
  page.get_by_role('link',name='Read the mathematical proof',exact=True).click()
  assert '/proofs/endpoint/' in page.url
  chip=page.locator('.symbol-links a').first;target=chip.get_attribute('href');chip.focus();page.keyboard.press('Enter');expect(page.locator(target)).to_be_in_viewport()
  page.locator(target+' a[href^="#step-"]').first.focus();page.keyboard.press('Enter');assert '#step-' in page.url
  page.goto(base+'results/proof-endpoint/');page.get_by_role('link',name='The a = 0 entrance and continuation argument',exact=True).click();assert '/results/proof-single-root/' in page.url
  page.goto(base+'topics/convergence-and-integrability/');assert page.locator('.trajectory-experiment tbody tr').count()==20;assert page.locator('.trajectory-experiment [data-sequence-frame]:visible').count()==2;assert page.locator('.trajectory-experiment img').first.get_attribute('loading')=='lazy'
  page.goto(base);page.screenshot(path='/tmp/topic-home-'+str(width)+'.png',full_page=False)
  print(width,'all',len(routes),'routes; no-JS navigation, glossary, dependency and embedded experiment passed',flush=True)
  ctx.close()
 for reduced in ['no-preference','reduce']:
  ctx=browser.new_context(viewport={'width':1000,'height':900},reduced_motion=reduced);page=ctx.new_page();page.clock.install();page.goto(base+'topics/convergence-and-integrability/')
  widget=page.locator('.math-sequence').first;status=widget.locator('[data-sequence-status]');expect(status).to_have_text('10 / 10');page.clock.fast_forward(5000);expect(status).to_have_text('10 / 10');widget.locator('input[type=range]').focus();page.keyboard.press('Home');expect(status).to_have_text('1 / 10')
  widget.get_by_role('button',name='Next frame').click();expect(status).to_have_text('2 / 10')
  slider=widget.locator('input[type=range]');slider.focus();page.keyboard.press('ArrowRight');expect(status).to_have_text('3 / 10')
  play=widget.locator('[data-sequence-play]')
  if reduced=='reduce':expect(play).to_be_disabled()
  else:
   play.click();expect(play).to_have_text('Pause');page.clock.fast_forward(1500);expect(status).to_have_text('4 / 10');play.click();expect(play).to_have_text('Play')
  page.screenshot(path='/tmp/numerical-widget-'+reduced+'.png',full_page=False)
  ctx.close()
 print('Numerical player: no autoplay, keyboard scrubbing, play/pause and reduced-motion passed',flush=True)
 ctx=browser.new_context(viewport={'width':1440,'height':1000},timezone_id='Asia/Taipei');page=ctx.new_page();page.goto(base+'search/');page.fill('#result-query','singleRootEndpointMinimum');expect(page.locator('#result-count')).to_have_text('1 of 9 results');page.fill('#result-query','no-such-result');expect(page.locator('#result-count')).to_have_text('0 of 9 results');ctx.close()
 for zone,winter,summer in [('Asia/Taipei','GMT+08:00','GMT+08:00'),('Europe/Paris','GMT+01:00','GMT+02:00'),('America/New_York','GMT-05:00','GMT-04:00')]:
  ctx=browser.new_context(timezone_id=zone,locale='en-US');page=ctx.new_page()
  for stamp,offset in [('2026-12-02T12:00:00Z',winter),('2026-07-01T12:00:00Z',summer)]:
   page.set_content(f'<time data-local-time datetime="{stamp}">{stamp} UTC</time><time id="date-only" datetime="2026-07-01">2026-07-01 (calendar date)</time>')
   page.add_script_tag(path=str(Path(__file__).resolve().parents[1]/'docs/visualizer/local-time.js'))
   text=page.locator('time[data-local-time]').inner_text();assert zone in text and offset in text,(zone,text,offset)
   assert page.locator('time[data-local-time]').get_attribute('datetime')==stamp
   assert page.locator('#date-only').inner_text()=='2026-07-01 (calendar date)'
  ctx.close();print(zone,'winter/summer offsets and date-only preservation passed',flush=True)
 browser.close()
for retired in ['lab/','simulation/']:
 try:urllib.request.urlopen(base+retired);raise AssertionError('retired page exists')
 except urllib.error.HTTPError as e:assert e.code==404
print('Retired URLs return 404; search enhancement passed.')
