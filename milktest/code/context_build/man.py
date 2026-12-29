import json,re
B='/tmp/claude-0/s/949254820378/scratchpad/ec/'
UR=open(B+'urls.txt').read().split('\n')
bad=[];out=[]
def U(f):
    if not f: return ''
    if f.startswith('http') and f in S: return f
    c=[u for u in UR if f in u]
    if not c: bad.append(f);return ''
    n=[u for u in c if u in NEWS]
    if n: return n[0]
    c=[re.sub(r'[\\.,;]+$','',u) for u in c]
    c=[u for u in dict.fromkeys(c) if not any(v!=u and v.startswith(u) and v[len(u):] not in('/',) and v[len(u)] not in '?#/;' for v in c)]
    c.sort(key=lambda u:(('...' in u or '…' in u),len(u)));c=[re.sub(r'[\\.,;]+$','',u) for u in c]
    return c[0]
S=set(UR);NEWS={x[4] for x in json.load(open(B+'news.json'))}
dom=lambda u:'.'.join(u.split('/')[2].lower().replace('.co.uk','.com').split('.')[-2:]) if u else ''
def A(d,ty,sub,desc,u,u2='',**k):
  u,u2=U(u),U(u2)
  if dom(u)==dom(u2): u2=''
  out.append(dict(d=d,ty=ty,sub=sub,desc=desc,u=u,u2=u2,**k))
E_=dict(actor='Voters',dep='Elections',c='United States',sch='yes')
def el(d,sub,desc,u,u2='',**k): A(d,'election',sub,desc,u,u2,**{**E_,**k})
def fa(d,sub,c,desc,u,u2='',**k): A(d,'foreign_attack',sub,desc,u,u2,**{**dict(actor='Foreign actor',dep='Foreign',c=c,sch=''),**k})
def tr(who,d,desc,c,u,u2='',ty='foreign_trip',**k):
    n,dep,sub=WHO[who]
    A(d,ty,sub,f'{n} '+desc,u,u2,**{**dict(actor=n,dep=dep,c=c,sch='yes'),**k})
WHO={'V':('Vice President JD Vance','Vice President','vice_presidential'),'H':('Vice President Kamala Harris','Vice President','vice_presidential'),'P':('Vice President Mike Pence','Vice President','vice_presidential'),
'R':('Secretary of State Marco Rubio','State','secretary_of_state'),'G':('Defense Secretary Pete Hegseth','Defense','secretary_of_defense'),'M':('Defense Secretary James Mattis','Defense','secretary_of_defense'),'E':('Defense Secretary Mark Esper','Defense','secretary_of_defense'),'A':('Defense Secretary Lloyd Austin','Defense','secretary_of_defense')}
def pe(d,sub,desc,u,u2='',**k): A(d,'personnel',sub,desc,u,u2,**{**dict(actor='',dep='Defense',c='United States'),**k})
def sh(d,sub,desc,u,u2='',**k): A(d,'shutdown',sub,desc,u,u2,**{**dict(actor='Congress and President',dep='Congress',c='United States'),**k})
exec(open(B+'code/rows.py').read())
print('bad',bad)
with open(B+'code/manual.jsonl','w') as f:
    for r in out:
        if r['u']: f.write(json.dumps(r)+'\n')
        else: print('NO URL',r['d'],r['desc'][:80])
print(len(out))
for r in out: print(r.get('u'),r.get('u2'),'#',r['d'],r['ty'][:9],r['desc'][:60],'|',r['u'][8:110],'|',r['u2'][8:90])
