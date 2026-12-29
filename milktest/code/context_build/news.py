import json,glob,re,html,sys
seen={}
for y in (2025,2026):
    for f in glob.glob(f'/tmp/claude-0/s/949254820378/scratchpad/dl/rss{y}/repo/**/*_entries.json',recursive=True):
        try: a=json.load(open(f))
        except Exception as e: print('bad',f);continue
        a=a if isinstance(a,list) else a.get('entries',[])
        for e in a:
            l=(e.get('link') or '').split('?')[0]
            if l and l not in seen: seen[l]=[ (e.get('date_published') or '')[:25],f.split('/')[-2],html.unescape(e.get('title') or ''),re.sub('<[^>]+>','',html.unescape(e.get('description') or ''))[:400],l]
r=sorted(seen.values(),key=lambda x:x[1]);json.dump(r,open('/tmp/claude-0/s/949254820378/scratchpad/ec/news.json','w'))
import collections;c=collections.Counter(x[1][:7] for x in r);print(len(r),sorted(c.items()));print(r[0],r[-1])
