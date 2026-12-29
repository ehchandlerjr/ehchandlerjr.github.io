import json,re,sys,email.utils as eu
a=json.load(open('/tmp/claude-0/s/949254820378/scratchpad/ec/news.json'))
p=re.compile(sys.argv[1]);q=re.compile(sys.argv[2]) if len(sys.argv)>2 and sys.argv[2] else None;full=len(sys.argv)>3 and 'f' in sys.argv[3]
for d,f,t,s,l in a:
    x=t if not(len(sys.argv)>3 and 'd' in sys.argv[3]) else t+' '+s
    if p.search(x) and (not q or q.search(x)): print(f,'|',t[:150],('|'+s[:200]) if full else '','|',re.sub(r'https?://(www\.)?','',l)[:90])
