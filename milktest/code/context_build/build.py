import json,re,html,csv,glob,os,collections,datetime as dt,sys
B='/tmp/claude-0/s/949254820378/scratchpad/ec/';G=B+'gov/'
OUT='/home/user/ehchandlerjr.github.io/milktest/data/research/executive_context.csv'
COL='date_occurred,date_announced,date_first_reported,date_earliest_planning,scheduled_in_advance,actor,department,type,subtype,country,description,source_url,source_url_2,source_type,confidence'.split(',')
M='January February March April May June July August September October November December'.split()
MR='|'.join(M)
W0='2017-01-20'
LOW='low: single source'
R=[]
def add(d,ty,sub,desc,u,u2='',actor='President',dep='White House',country='',ann='',rep='',plan='',sch='',st='official_record',conf=None):
    if d and d<W0: return
    if len(desc)>298: desc=desc[:295].rsplit(' ',1)[0]+'...'
    R.append(dict(zip(COL,[d,ann,rep,plan,sch,actor,dep,ty,sub,country,desc,u,u2,st,conf or ('high: two sources' if u2 else LOW)])))
def pres(d): return 'President Trump' if ('2017-01-20'<=d<'2021-01-20' or d>='2025-01-20') else 'President Biden'
def gv(id): return f'https://www.govinfo.gov/content/pkg/{id}/html/{id}.htm'
def nd(d,n): return (dt.date.fromisoformat(d)+dt.timedelta(days=n)).isoformat()
def text(f):
    t=open(f,encoding='utf8',errors='replace').read()
    return re.sub(r'\s+',' ',html.unescape(re.sub(r'<[^>]+>',' ',re.sub(r'<(style|title|script).*?</\1>','',t,flags=re.S|re.I))))
news=collections.defaultdict(list)
for x in json.load(open(B+'news.json')): news[x[1]].append(x)
def headline(d,pats,span=1,neg=None):
    for k in range(span+1):
        for x in news.get(nd(d,k),[]):
            if all(re.search(p,x[2]) for p in pats) and not(neg and re.search(neg,x[2])) and '/opinion/' not in x[4]: return x[4]
    return ''
import unicodedata
def asc(s): return ''.join(c for c in unicodedata.normalize('NFD',s) if not unicodedata.combining(c))
# ---- announcements
ann=json.load(open(G+'ann.json'))
def announced(d,key,verbs):
    y,m,dd=d.split('-');s=f'{M[int(m)-1]} {int(dd)}'
    c=[a for a,_,t in ann if a<=d and a>=nd(d,-75) and re.search(re.escape(s)+r'(?!\d)',t) and key in t and re.search(verbs,t)]
    return min(c) if c else ''
# ---- 1 trips
hs={}
for who in ('trump-donald-j','biden-joseph-r'):
    x=open(B+f'gh/travels/president-travels/{who}.xml').read()
    for t in re.findall(r'<trip .*?</trip>',x,re.S):
        g=lambda k:html.unescape(re.sub(r'\s+',' ',(re.search(rf'<{k}[^>]*>(.*?)</{k}>',t,re.S) or [0,''])[1])).strip()
        hs.setdefault(who,[]).append((g('start-date'),g('end-date'),g('country'),g('locale'),g('remarks')))
RES=re.compile(r'Palm Beach|Bedminster|Greenville, DE|Wilmington, DE|New Castle, DE|Rehoboth|Camp David|Jupiter, FL|Morristown|Dover|Doral|Thurmont|Newark, NJ|Joint Base Andrews')
used=set()
for t in json.load(open(G+'trips.json')):
    if t['local']: continue
    if t['start']=='2021-01-20':
        t['stops']=[q for q in t['stops'] if 'FL' in q[1]]
        add('2021-01-20','domestic_trip','presidential: residence or Camp David','President Trump left Washington for Palm Beach, FL, on the morning his term ended; no return to Washington as President',gv(t['src']),'','President Trump',country='United States');continue
    d=t['start'];who='trump-donald-j' if 'Trump' in pres(d) else 'biden-joseph-r'
    pl=list(dict.fromkeys(s[1] for s in t['stops'] if not re.match('Joint Base Andrews|Hickam|Joint Base Elmendorf',s[1])) )
    end=t['end']; ret='' if t['closed'] else ' (return date inferred)'
    a=''
    for sd,p,r in t['stops']:
        c=p.split(',')[0]
        a2=announced(sd,c,'travel|visit|attend|participate|host|deliver')
        if a2 and a2<=d and (not a or a2<a): a=a2
    if t['foreign']:
        cs=t['foreign'];u2=''
        for i,h in enumerate(hs[who]):
            if d<=h[0]<=end: used.add((who,i));u2=f'https://github.com/HistoryAtState/travels/blob/master/president-travels/{who}.xml'
        if not u2:
            for c in cs:
                for q in range(0,t['days']+1):
                    pat={'United Kingdom':r'U\.?K|UK|Britain|Scotland|Windsor|London|King Charles','Netherlands':'NATO|Hague|Netherlands','Switzerland':'Davos|Swiss|Geneva','Italy':'Rome|Vatican|[Ff]uneral','Canada':'G7|Canada','United Arab Emirates':'UAE|Emirates|Abu Dhabi','South Korea':'Korea','Turkey':'NATO|Ankara|Turkey','France':'G7|France|Evian|Versailles'}.get(c,c)
                    u2=headline(nd(d,q),['Trump',pat,'(?i)arriv|visit|summit|land|trip|travel|meet|funeral|speech|in '],0)
                    if u2:break
                if u2:break
        add(d,'foreign_trip','presidential',f"{pres(d)} trip abroad {d} to {end}{ret}; countries: {', '.join(cs)}; stops: {'; '.join(pl)}",gv(t['src']),u2,pres(d),country='; '.join(cs),ann=a,sch='yes' if a and a<d else '')
    else:
        ns=[p for p in pl]
        sub='presidential: residence or Camp David' if all(RES.search(p) for p in ns) else 'presidential'
        u2=''
        for p in ns:
            c=p.split(',')[0]
            if len(c)>4 and not u2:
                sd=[s[0] for s in t['stops'] if s[1]==p][0]
                u2=headline(sd,['Trump',re.escape(c)],0,'(?i)judge|court|ICE|guard') if not RES.search(p) else ''
        add(d,'domestic_trip',sub,f"{pres(d)} trip {d} to {end}{ret}; stops: {'; '.join(ns)}",gv(t['src']),u2,pres(d),country='United States',ann=a,sch='yes' if a and a<d else '')
for who in hs:
    for i,h in enumerate(hs[who]):
        if (who,i) not in used and h[0]>=W0: print('UNMATCHED historian trip',h[:4])
# ---- 1b Secretary of State from Office of the Historian: one row per trip (consecutive legs)
for who,nm in (('tillerson-rex-w','Tillerson'),('pompeo-michael-r','Pompeo'),('blinken-antony-j','Blinken'),('rubio-marco','Rubio')):
    x=open(B+f'gh/travels/secretary-travels/{who}.xml').read();L=[]
    for t in re.findall(r'<trip .*?</trip>',x,re.S):
        g=lambda k:html.unescape(re.sub(r'\s+',' ',(re.search(rf'<{k}[^>]*>(.*?)</{k}>',t,re.S) or [0,''])[1])).strip()
        L.append((g('start-date'),g('end-date') or g('start-date'),g('country'),g('locale'),g('remarks')))
    L.sort();T=[]
    for l in L:
        if T and l[0]<=nd(max(z[1] for z in T[-1]),1): T[-1].append(l)
        else: T.append([l])
    for t in T:
        e=max(z[1] for z in t)
        if who=='rubio-marco' and t[0][0]>='2025-02-01': continue   # taken from manual list below
        add(t[0][0],'foreign_trip','secretary_of_state',f"Secretary of State {nm} abroad {t[0][0]} to {e}; "+'; '.join(dict.fromkeys(f"{z[3]}, {z[2]}" if z[3] else z[2] for z in t)),
            f'https://github.com/HistoryAtState/travels/blob/master/secretary-travels/{who}.xml','',f'Secretary of State {nm}','State','; '.join(dict.fromkeys(z[2] for z in t)))
# ---- 2 leaders: digest + document titles
sys.path.insert(0,B+'code');sys.argv=['x']
import leaders as LE
rows={};fulltx={}
for r in json.load(open(G+'leaders.json')):
    if r['name'].startswith('of the'): continue
    k=(r['d'],r['type'],r['country'],asc(LE.last(r['name'])))
    dup=[q for q in rows if q[:3]==k[:3] and rows[q]['title']==r['title']]
    if dup: continue
    rows[k]=r
TT=json.load(open(G+'titles.json')) if os.path.exists(G+'titles.json') else []
for id,d,ti,nm,loc in TT:
    if not d: continue
    ty=None
    if re.search(r'(Prior to|Following|During|Before|After) (?:a|an|the|His|Their)?\s?.{0,40}(Meeting|Lunch|Luncheon|Dinner|Breakfast)|News Conference With|State (Dinner|Arrival)|Welcom|Joint Remarks|Arrival Ceremony|Remarks With|Meeting With|Exchange With Reporters With|Remarks at a (?:Trilateral|Bilateral|Working)',ti): ty='leader_meeting'
    if re.search(r'Telephone (Conversation|Call)|Phone Call|Virtual|Video',ti): ty='leader_call'
    if not ty: continue
    tm=re.search(r'\b(?:With|Welcoming|for|and|by|of|Hosted by) (?=(?:.{0,60}?)(?:President|Prime|King|Chancellor|Crown|Amir|Sultan|Pope|Secretary|Premier|Taoiseach|Queen))',ti)
    if not tm or not re.search(r'\bWith\b|Welcoming|Hosted by|(?:Dinner|Ceremony|Luncheon|Lunch|Arrival|Reception|Conversation|Call|Remarks) (?:for|by|and|of)',ti): continue
    for t,n,c in LE.find(ti[tm.end():]):
        k=(d,ty,c,asc(LE.last(n)))
        if any(q[:3]==k[:3] and rows[q]['title']==t for q in rows): continue
        if k not in rows and not(ty=='leader_meeting' and (d,'leader_call',c,k[3]) in rows and False):
            rows[k]=dict(d=d,type=ty,actor='President',title=t,name=n,country=c,src=id,txt=ti)
for k,r in sorted(rows.items()):
    d=r['d'];l=asc(LE.last(r['name']))
    if d<W0: continue
    if r.get('soft'): sub0='in-person greeting, ceremony or photo only'
    elif re.search(r'\bhad a (?:separate |sidebar )?conversation with',r['txt']) and not re.search('telephone',r['txt']): sub0='conversation, medium not stated'
    elif re.search(r'\bformer (?:%s) %s'%(r['title'],re.escape(r['name'].split()[0])),r['txt']): sub0='former or incoming leader'
    else: sub0='international organization' if r['country'] in('NATO','United Nations','European Union') else 'head of state or government'
    pat={'Saud':'(?i)Saudi|MBS|crown prince','Nahyan':'UAE|Emirat','Thani':'Qatar','Leyen':'Leyen'}.get(l,l[:7] if l not in('II','III','Francis','XIV') else r['name'].split()[0])
    pat=pat.replace('Zelenskyy'[:7],'Zelensk')
    if r['type']=='leader_call': u2=headline(d,[r'Trump|president',pat,r'(?i)\bcall|phone|spoke|speak|talk|conversation'],1,'(?i)will |to speak|set to|calls (for|on)')
    else: u2=headline(d,[r'Trump|White House|Oval',pat,r'(?i)meet|met |visit|host|summit|welcom|Oval|dinner|lunch|talks'],1,'(?i)will |to meet|set to|ahead of')
    a=announced(d,r['name'].split()[-1],'telephone|meet|welcome|host|call|visit') 
    act=pres(d) if r['actor']=='President' else 'Vice President'
    verb='telephone or video contact with' if r['type']=='leader_call' else 'greeted or appeared with' if sub0.startswith('in-person') else 'spoke with' if sub0.startswith('conv') else 'met with'
    tx=re.sub(r'\s+',' ',r['txt'])
    if len(tx)>170:
        i=tx.find(r['name'].split()[-1]);b=max(0,i-120)
        if b: b=tx.find(' ',b)+1;tx='...'+tx[b:]
    fulltx[(d,r['type'],r['country'],r['name'])]=(r['txt'],r['src'],sub0)
    add(d,r['type'],sub0,f"{act} {verb} {r['title']} {r['name']} ({r['country']}). Record: {tx}",gv(r['src']),u2,act,country=r['country'],ann=a,sch='yes' if a and a<d else '',rep='2025-11-28' if (d,r['type'],r['country'])==('2025-11-21','leader_call','Venezuela') else '')
    if (d,r['type'],r['country'])==('2025-11-21','leader_call','Venezuela'):
        R[-1].update(description="President Trump had a telephone conversation with President Nicolas Maduro Moros (Venezuela). Date is the official digest's day heading; press reports of Nov. 28 say only 'last week'; Trump confirmed it Nov. 30, Maduro on Dec. 3 ('about 10 days ago').",source_url_2='https://www.ksl.com/article/51411875/trump-venezuelas-nicolas-maduro-spoke-last-week-new-york-times-reports',confidence='medium: official record gives the day; press confirms only the week')
json.dump([list(k)+list(v) for k,v in fulltx.items()],open(G+'ltx.json','w'))
# ---- 3 personnel: nominations & confirmations
CABR=r"(?:the )?(?:Secretary of (?:State|the Treasury|Treasury|Defense|War|the Interior|Agriculture|Commerce|Labor|Health and Human Services|Housing and Urban Development|Transportation|Energy|Education|Veterans Affairs|Homeland Security)|Attorney General)\b"
LVR=r"(?:the )?(?:Administrator of the Environmental Protection Agency|Director of the Office of Management and Budget|Director of National Intelligence|Director of the Central Intelligence Agency|United States Trade Representative|Administrator of the Small Business Administration|(?:the )?(?:Permanent )?Representative of the United States of America to the United Nations|Chairman of the Council of Economic Advisers|Director of the Office of Science and Technology Policy)\b"
SNR=r"(?:the )?(?:Director of the Federal Bureau of Investigation|Chairman of the Board of Governors of the Federal Reserve System|Secretary of the (?:Army|Navy|Air Force)|Deputy Secretary of (?:State|Defense|War|Homeland Security)|Deputy Attorney General|Chairman of the Joint Chiefs of Staff|Commissioner of Food and Drugs|Commissioner of Internal Revenue|Administrator of the National Aeronautics and Space Administration|Administrator of the Federal Emergency Management Agency|Director of the National Security Agency)\b"
def lvl(p):
    p=p.strip()
    if re.match(CABR,p): return 'cabinet'
    if re.match(LVR,p): return 'cabinet_level'
    if re.match(SNR,p): return 'senior_official'
def surname(n):
    w=[z for z in re.sub(r',.*','',n).split() if not re.match(r'(Jr|Sr|II|III)\.?$',z)];return w[-1]
dj=json.load(open(G+'dj.json'))
nomann=[(x['d'],x['t'],x['id']) for x in dj if re.search(r'intention to nominate|the nomination of|will nominate|nominat',x['t'])]
for f in sorted(glob.glob(G+'DCPD-*NOMINATIONS*.htm'))+[B+'dcpd/DCPD-202500106.htm',B+'dcpd/DCPD-202500107.htm']:
    id=os.path.basename(f)[:-4];y=id[5:9];t=text(f)
    if '2025001' in id: t='Submitted January 20 '+t[t.find('I nominate')+10:]
    for s in re.split(r'(?=\b(?:Submitted|Withdrawn) (?:%s) \d{1,2}\b)'%MR,t)[1:]:
        h=re.match(r'(Submitted|Withdrawn) (\w+) (\d+)',s);d=f'{y}-{M.index(h[2])+1:02d}-{int(h[3]):02d}'
        for m in re.finditer(r"((?:Gen\. |Adm\. |Lt\. Gen\. )?[A-ZÀ-Ý][\w'’.\-]*(?: [A-ZÀ-Ý(\"“][\w'’.\-)\"”]*){1,5}(?:, (?:Jr\.|Sr\.|II|III|IV))?) ?, ?of (?:the )?([A-Z][\w ]+?), to be ([^.]{5,170})",s[h.end():]):
            L=lvl(m[3])
            if not L: continue
            nm=re.sub(r'^.*\. (?=[A-Z][a-z]+ )','',m[1]) if re.match(r'\w{4,}\. ',m[1]) else m[1]
            nm=re.sub(r'^(?:.*\b[a-z\w]{3,}\. |(?:Jr|Sr)\. )(?=[A-Z][\w.]* )','',nm) if not re.match(r'(?:Gen|Adm|Lt)\.',nm) else nm
            nm=re.sub(r'^(?:retired|resigned|resigning|retiring|deceased|term expired|to which.*?)\W*','',nm).strip();pos=re.split(r', vice| for (?:a|the) (?:term|remainder)',m[3])[0]
            sn=surname(nm);a=min([q[0] for q in nomann if q[0]<=d and q[0]>=nd(d,-120) and sn in q[1]] or [''])
            add(d,'personnel',f"{'nomination' if h[1]=='Submitted' else 'nomination_withdrawn'}: {L}",f"{h[1]} to the Senate: nomination of {nm} to be {pos}",gv(id),headline(d,[re.escape(sn),'(?i)nomin|pick|withdr'],1) if y>='2025' else '',pres(d),country='United States',ann=a)
Mab={m[:3]:i+1 for i,m in enumerate(M)}
for f in sorted(glob.glob(G+'votes_*.xml')):
    x=open(f,encoding='utf8').read();y=re.search(r'<congress_year>(\d+)',x)[1];c,s=re.findall(r'votes_(\d+)_(\d)',f)[0]
    for v in re.findall(r'<vote>.*?</vote>',x,re.S):
        g=lambda k:html.unescape(re.sub(r'<[^>]+>|\s+',' ',(re.search(rf'<{k}>(.*?)</{k}>',v,re.S) or [0,''])[1])).strip()
        ti=g('title');q=g('question')
        if 'Nomination' not in q or 'Cloture' in q or not re.search('Confirm|Reject',g('result')): continue
        m=re.search(r'Confirmation:? (.*?), (?:of|from) .*?to be (.*)',ti)
        if not m: continue
        L=lvl(m[2])
        if not L: continue
        dd,mm=re.match(r'(\d+)-(\w{3})',g('vote_date')).groups();d=f'{y}-{Mab[mm]:02d}-{int(dd):02d}'
        n=g('vote_number');sn=surname(m[1])
        u=f'https://www.senate.gov/legislative/LIS/roll_call_votes/vote{c}{s}/vote_{c}_{s}_{n}.htm'
        add(d,'personnel',('confirmation: ' if 'Confirm' in g('result') else 'rejection: ')+L,f"Senate {g('result').lower()} {m[1]} to be {m[2]}, {g('yeas')}-{g('nays')}",f'https://www.senate.gov/legislative/LIS/roll_call_lists/vote_menu_{c}_{s}.xml',headline(d,[re.escape(sn),'(?i)confirms?\\b|confirmed|sworn'],1,'(?i)to be confirmed|will |hearing'),'Senate','Senate','United States',sch='')
# digest departures
for x in dj:
    if not re.search(r'resign|terminat|relieved|dismiss',x['t']) or not re.search(r'announced|accepted',x['t']): continue
    for s in LE.T.sents(x['t']):
        if re.search('discussions|negotiations on|trade negotiations',s): continue
        if re.search(r'(?:the|requested and accepted the) (?:resignation|termination)|had relieved|had been terminated|will resign|decision to dismiss|\'s termination',s) and not re.match('In the .*(rally)',s) and re.search('announce|accept',s) and not re.search('tour guide|congressional candidate',s):
            pats=re.findall(r"[A-Z][a-z]+ (?:[A-Z]\. )?(?:\"[^\"]+\" )?([A-Z][\w'-]{3,})(?= as | effective|,|\.|$| and | on | will| of h)",s)
            pats=[w for w in pats if not re.search('Board|House|Staff|Security|Intelligence|Services|Affairs|Trump|Biden|General|State|Adviser|Center|Counsel|Labor|Twitter|Secretary|August|June|Arts|Drugs',w)]
            lv='cabinet' if re.search(r'Secretary of (?!the (?:Army|Navy|Air))|Attorney General',s) else 'cabinet_level' if re.search('National Intelligence|Environmental Protection|Representative to the United Nations|Economic Advisers|Chief of Staff(?! for)|National Security Adviser',s) else 'senior_official'
            u2=''
            for w in pats:
                u2=headline(x['d'],[r'\b'+re.escape(w)+r'\b','(?i)resign|fire[ds]?\\b|oust|\\bout\\b|step|depart|leav|remov|terminat|dismiss'],1)
                if u2: break
            if 'Deputy Director of National Intelligence' in s: lv='senior_official'
            if s.endswith('Secretary J.'): s=s+' Hogan Gidley.' if 'Hogan Gidley' in x['t'] else s
            add(x['d'],'personnel','departure announced: '+lv,s,gv(x['id']),u2,pres(x['d']),country='United States',ann=x['d'])
# ---- 4 bill signing
for f in sorted(glob.glob(G+'DCPD-*ACTSAPPROVED*.htm')):
    id=os.path.basename(f)[:-4];y=id[5:9];t=text(f)
    hd=list(re.finditer(r'(?:Approved )?\b(%s) (\d{1,2}) ?(?=(?:H\.|S\.|\d+ ?/))'%MR,t))
    for i,h in enumerate(hd):
        s=t[h.start():hd[i+1].start() if i+1<len(hd) else len(t)];d=f'{y}-{M.index(h[1])+1:02d}-{int(h[2]):02d}'
        for m in re.finditer(r'((?:H\.|S\.)[\w. ]*?\d+|\b\d+) ?/ ?(?:Public|Private) Law (?:No\. ?)?(\d+[–-]\d+) ?(.*?)(?=(?:(?:H\.|S\.)[\w. ]*?\d+|\b\d+) ?/ ?(?:Public|Private) Law|$)',s[h.end()-h.start():]):
            ti=re.sub(r' \*.*','',m[3]).strip().strip('.')
            sub='naming of facility' if re.search(r'(designate|name|rename) the',ti) else 'CRA disapproval' if 'congressional disapproval' in ti else 'appropriations' if re.search('Appropriations',ti) else 'NDAA' if 'National Defense Authorization' in ti else 'other public law'
            add(d,'bill_signing',sub,f"Approved Public Law {m[2]} ({m[1]}): {ti}",gv(id),'',pres(d),country='United States')
# ---- vetoes
V=text(G+'TrumpDJ.htm')
for m in re.finditer(r'((?:H|S)\.(?:J\.Res\.|R\.)?\d+) (.*?) ((?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]* \d{1,2})(?:, (\d{4}))? (?:S|H)\.Doc\. 116-(\d+)',V):
    y=m[4] or ('2019' if V.find('116th Congress, 1st')<m.start() else '2020')
    mm,dd=m[3].split();d=f'{y}-{Mab[mm[:3]]:02d}-{int(dd):02d}'
    add(d,'veto','regular veto',f"Vetoed {m[1]}: {m[2]}",'https://www.senate.gov/legislative/vetoes/TrumpDJ.htm','',pres(d),country='United States')
for id,d,ti,nm,loc in TT:
    if re.search(r'Returning Without|Veto|Withholding of Approval|Without Approval',ti) and not re.search('Fact',ti):
        ex=[r for r in R if r['type']=='veto' and r['date_occurred']==d and not(r['description'].startswith('Message') and ti.startswith('Message'))]
        if ex:
            for r in ex:
                if not r['source_url_2']: r['source_url_2']=gv(id);r['confidence']='high: two sources'
        else: add(d,'veto','veto message',ti,gv(id),headline(d,['(?i)veto'],1),pres(d),country='United States')
# ---- pardons: one row per date and kind from Justice Department lists
def dojtext(f):
    t=open(f,encoding='utf8').read();t=re.sub(r'<(script|style).*?</\1>','',t,flags=re.S)
    return re.sub(r'\s+',' ',html.unescape(re.sub(r'<[^>]+>',' ',t)))
for f,u,kind in (('pardon2.html','clemency-grants-president-donald-j-trump-2025-present',None),('p_pardons-granted-president-donald-j-trump-2017-2021.html','pardons-granted-president-donald-j-trump-2017-2021','Pardon'),('p_commutations-granted-president-donald-j-trump-2017-2021.html','commutations-granted-president-donald-j-trump-2017-2021','Commutation'),('p_pardons-granted-president-joseph-biden-2021-2025.html','pardons-granted-president-joseph-biden-2021-2025','Pardon'),('p_commutations-granted-president-joseph-biden-2021-2025.html','commutations-granted-president-joseph-biden-2021-2025','Commutation')):
    raw=open(G+f,encoding='utf8').read();raw=re.sub(r'<(script|style).*?</\1>','',raw,flags=re.S)
    n0=len(R);heads=[]
    for m in re.finditer(r'<(h[2-6]|strong|caption|p|b|td)[^>]*>(.{0,400}?)</\1>',raw,re.S):
        h=re.sub(r'\s+',' ',html.unescape(re.sub('<[^>]+>',' ',m[2]))).strip()
        q=re.match(r'(?:(?:%s) \d{1,2}, \d{4})'%MR,h)
        if q and len(h)<140 and ' - ' .strip() : heads.append((m.start(),m.end(),h,q[0]))
    for i,(a,b,h,ds) in enumerate(heads):
        x=re.match(r'(\w+) (\d+), (\d+)',ds);d=f'{x[3]}-{M.index(x[1])+1:02d}-{int(x[2]):02d}'
        seg=raw[b:heads[i+1][0] if i+1<len(heads) else len(raw)]
        rowsn=[re.sub(r'\s+',' ',html.unescape(re.sub('<[^>]+>',' ',c))).strip() for c in re.findall(r'<tr[^>]*>\s*<td[^>]*>(.*?)</td>',seg,re.S)]
        rowsn=[z for z in rowsn if z and not z.upper().startswith('NAME')]
        k=kind or ('Pardon/commutation')
        extra=re.sub(r'^.*?\d{4}\W*','',h)
        names=', '.join(rowsn[:4])+(f' and {len(rowsn)-4} more' if len(rowsn)>4 else '')
        add(d,'pardon',(kind or 'clemency').lower(),f"Clemency granted {d} ({k}; {extra or str(len(rowsn))+' listed'}): {names}".rstrip(': '),'https://www.justice.gov/pardon/'+u,(headline(d,['(?i)pardon|commut|clemency','|'.join(re.escape(surname(z)) for z in rowsn[:400] if len(surname(z))>3) or 'January 6|Jan. 6|Jan 6|riot'],2) if d>='2025-01-20' else ''),pres(d),'White House/Justice','United States')
    print(f,len(R)-n0)
# ---- recess
def runs(work,ch,src,first,lastday):
    ds=sorted(work)
    for a,b in zip(ds,ds[1:]):
        g=(dt.date.fromisoformat(b)-dt.date.fromisoformat(a)).days-1
        if g>=4:
            s,e=nd(a,1),nd(b,-1)
            sub=('recess of 7 or more days' if g>=7 else 'break of 4 to 6 days (includes long weekends)')
            add(s,'recess',f'{ch}: {sub}',f"{ch} recess {s} to {e} ({g} days without a working session; pro forma sessions are not counted as working). Last working day {a}, next {b}",src(a),src(b),ch,'Congress','United States',st='official_record',conf='medium: derived from official floor records of one publisher')
H=json.load(open(G+'house.json'));hw=set()
for d,ac in H.items():
    if len(ac)>=15 or any(re.search(r'DEBATE|MORNING-HOUR|Yea-Nay|recorded vote|SPECIAL ORDER|ONE MINUTE',a) for a in ac): hw.add(f'{d[:4]}-{d[4:6]}-{d[6:]}')
cs=lambda d:(115+(int(d[:4])-2017)//2, 1+(int(d[:4])-2017)%2)
runs(hw,'House',lambda d:'https://clerk.house.gov/floor/HDoc-%d-%d-FloorProceedings.xml'%cs(d),0,0)
S={}
for f in glob.glob(B+'sen/*.xml'):
    x=open(f,encoding='utf8',errors='replace').read();m=re.search(r'(\d\d)_(\d\d)_(\d{4})_',f)
    if m and '<daily_senate' in x: S[f'{m[3]}-{m[1]}-{m[2]}']=x
sw=set();sf={}
for l in open(B+'sen.list'):
    m=re.search(r'(\d\d)_(\d\d)_(\d{4})_',l)
    if m: sf[f'{m[3]}-{m[1]}-{m[2]}']=l.strip()
for d,x in S.items():
    tx=re.sub(r'<[^>]+>',' ',x);secs=re.findall(r'<section type="([^"]+)"',x)
    if len(re.sub(r'\s+',' ',tx))>1200 and set(secs)-{'adjournment','pro_forma','proforma'} and not re.search(r'pro forma session',tx[:1200]): sw.add(d)
for f in glob.glob(G+'votes_*.xml'):
    x=open(f,encoding='utf8').read();y=re.search(r'<congress_year>(\d+)',x)[1]
    for q in re.findall(r'<vote_date>(\d+-\w{3})',x):
        dd,mm=q.split('-');sw.add(f'{y}-{Mab[mm]:02d}-{int(dd):02d}')
print('senate',len(S),len(sw),'of',len(sf),'house',len(H),len(hw))
json.dump([sorted(sw),sorted(hw)],open(G+'work.json','w'))
sen_done=len(S)>=len(sf)-15
if sen_done: runs(sw,'Senate',lambda d:sf.get(d,'') or 'https://www.senate.gov/legislative/LIS/roll_call_lists/vote_menu_%d_%d.xml'%cs(d),0,0)
# ---- manual
import importlib
if os.path.exists(B+'code/manual.jsonl'):
    for l in open(B+'code/manual.jsonl'):
        if l.strip():
            r=json.loads(l);add(r['d'],r['ty'],r['sub'],r['desc'],r['u'],r.get('u2',''),r.get('actor',''),r.get('dep',''),r.get('c',''),r.get('ann',''),r.get('rep',''),r.get('plan',''),r.get('sch',''),r.get('st','news'),r.get('conf'))
for r in R: #MBZFIX
    if r['type']=='veto' and 'govinfo' in r['source_url'] and 'govinfo' in r['source_url_2']: r['source_url_2']='';r['confidence']=LOW
    if r['date_occurred']<'2022-05-14' and r['type'].startswith('leader'): r['description']=r['description'].replace('with President Muhammad bin Zay','with Crown Prince Muhammad bin Zay')
R.sort(key=lambda r:(r['date_occurred'] or '9',r['type']))
seen=set();Q=[]
for r in R:
    k=(r['date_occurred'],r['type'],r['subtype'],r['country'],r['description'])
    if k in seen: continue
    seen.add(k);Q.append(r)
with open(OUT,'w',newline='',encoding='utf8') as fo:
    w=csv.DictWriter(fo,COL,quoting=csv.QUOTE_ALL);w.writeheader();w.writerows(Q)
c=collections.Counter((r['type'],(r['date_occurred'] or 'none')[:4]) for r in Q);ys=sorted({k[1] for k in c})
print('type',*ys,'tot')
for t in sorted({k[0] for k in c}): print(t,*[c[t,y] for y in ys],sum(c[t,y] for y in ys))
print(len(Q),sum(1 for r in Q if r['source_url_2']))
