import re,html,json,glob,os,sys
G='/tmp/claude-0/s/949254820378/scratchpad/ec/gov/'
M='January February March April May June July August September October November December'.split()
out=[]
for f in sorted(glob.glob(G+'DCPD-*DIGEST*.htm')):
    t=open(f,encoding='utf8',errors='replace').read()
    id=os.path.basename(f)[:-4]; y=int(id[5:9])
    ps=[re.sub(r'\s+',' ',html.unescape(re.sub(r'<[^>]+>','',p))).strip() for p in re.findall(r'<(?:p|h\d|li)\b[^>]*>(.*?)</(?:p|h\d|li)>',t,re.S)]
    d=None;n=0
    for p in ps:
        m=re.fullmatch(r'(%s) (\d{1,2})'%'|'.join(M),p)
        if m: d='%d-%02d-%02d'%(y,M.index(m[1])+1,int(m[2]));continue
        if p.startswith('Categories:'):break
        if d and p: out.append(dict(id=id,d=d,t=p));n+=1
    ds=[o['d'] for o in out if o['id']==id]
    print(id,n,min(ds),max(ds),len(set(ds)))
json.dump(out,open(G+'digest.json','w'))
j=[]
for x in out:
    if j and j[-1]['d']==x['d'] and j[-1]['id']==x['id'] and not re.search(r'[.:"”)]$',j[-1]['t']): j[-1]['t']+=' '+x['t']
    else: j.append(dict(x))
for x in j: x['t']=re.sub(r'(\w)- (\w)',r'\1-\2',x['t'])
json.dump(j,open(G+'dj.json','w'))
