import json,collections
G='/tmp/claude-0/s/949254820378/scratchpad/ec/gov/'
f=lambda n:{(r['d'],r['type'],r['actor'],r['country'],r['name'].split()[-1]):r for r in json.load(open(G+n)) if r['d']>='2017-01-20'}
a=f('leaders_old.json');b=f('leaders.json')
print(len(a),len(b),'lost',len(a.keys()-b.keys()),'new',len(b.keys()-a.keys()))
for k in sorted(a.keys()-b.keys()): print('-',k,a[k]['txt'][:330])
for k in sorted(b.keys()-a.keys()): print('+',k,b[k]['txt'][:330])
