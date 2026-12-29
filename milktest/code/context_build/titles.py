import re,html,json,glob,os
M='January February March April May June July August September October November December'.split()
out=[]
for f in sorted(glob.glob('/tmp/claude-0/s/949254820378/scratchpad/ec/dcpd/*.htm')):
    t=open(f,encoding='utf8',errors='replace').read()
    b=re.search(r'<body.*',t,re.S); 
    if not b: continue
    ps=[re.sub(r'\s+',' ',html.unescape(re.sub(r'<[^>]+>','',p))).strip() for p in re.findall(r'<(?:p|h\d)\b[^>]*>(.*?)</(?:p|h\d)>',b[0],re.S)]
    ps=[p for p in ps if p][:9]
    full=re.sub(r'\s+',' ',html.unescape(re.sub(r'<[^>]+>',' ',b[0])))
    d=None;ti=[]
    for p in ps[1:]:
        m=re.search(r'\b(%s) (\d{1,2}), (\d{4})$'%'|'.join(M),p)
        if m and not d:
            d='%s-%02d-%02d'%(m[3],M.index(m[1])+1,int(m[2]));
            x=p[:m.start()].strip()
            if x: ti.append(x)
            break
        ti.append(p)
    nm=re.search(r'Names?: (.*?)(?:Subjects?:|DCPD Number)',full);
    loc=re.search(r'Locations?: (.*?)(?:Names?:|Subjects?:|DCPD Number|Notes?:)',full)
    out.append([os.path.basename(f)[:-4],d,' '.join(ti)[:300],nm[1].strip()[:600] if nm else '',loc[1].strip()[:200] if loc else ''])
json.dump(out,open('/tmp/claude-0/s/949254820378/scratchpad/ec/gov/titles.json','w'))
print(len(out),sum(1 for o in out if not o[1]));
import random;random.seed(2)
for o in random.sample(out,14):print(o)
print([o for o in out if re.search('Returning Without|[Vv]eto',o[2])])
