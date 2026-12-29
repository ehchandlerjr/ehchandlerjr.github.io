import sys,csv,gzip,re,html,json,time,urllib.request,pathlib
O=pathlib.Path(sys.argv[1]);O.mkdir(exist_ok=True)
U=sorted({r['source_url'] for r in csv.DictReader(gzip.open(sys.argv[2],'rt')) if r['type']=='sanctions_action' and r['date_occurred']>='2025-01-20'},reverse=True);bad=0
for u in U:
    p=O/(u.split('/')[-1]+'.txt')
    if p.exists(): continue
    try: b=urllib.request.urlopen(urllib.request.Request(u,headers={'User-Agent':'research-collector/1.0'}),timeout=60).read().decode('utf8','replace');bad=0
    except Exception as e:
        print('FAIL',u,e,flush=True);bad+=1
        if bad>=5: break
        time.sleep(5);continue
    b=b[b.find('<main'):] if '<main' in b else b;p.write_text(re.sub(r'\s+',' ',html.unescape(re.sub(r'<(script|style).*?</\1>|<[^>]+>',' ',b,flags=re.S)))[:6000]);time.sleep(.4)
print('DONE',len(list(O.glob('*.txt'))),'of',len(U))
