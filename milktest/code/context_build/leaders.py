import json,re,sys,collections
sys.argv=['x'];sys.path.insert(0,'/tmp/claude-0/s/949254820378/scratchpad/ec/code')
import trips as T
o=T.o;Cre=T.Cre
TI=r"(?:Interim President|Acting President|President-elect|President|Prime Minister|Caretaker Prime Minister|King|Queen|Chancellor|Crown Prince|Amir|Emir|Sultan|Chairman(?: of the State Affairs Commission)?|General Secretary|Taoiseach|Pope|Premier|Grand Duke|Prince|Supreme Leader|Chief Executive|State Counsellor|Secretary[- ]General|Chairman of the Presidency)"
ORG=r"(?:the )?(?:North Atlantic Treaty Organization(?: \(NATO\))?|NATO|United Nations(?: \(U\.N\.\))?|European Union|European Council|European Commission|the European Council|the European Commission)"
NAME=r"(?:[A-ZÀ-ÝŁŚŞÇİÖÜČŠŽ][\w'’.\-–]*|al-[\w-]+|bin|bint|bin Abd|de|del|van|von|der|la|al|el|da|dos|ibn|\"[^\"]+\"|“[^”]+”|II|III|I|VI)(?: (?:[A-ZÀ-ÝŁŚŞÇİÖÜČŠŽ][\w'’.\-–]*|al-[\w-]+|bin|bint|de|del|van|von|der|la|al|el|da|dos|ibn|\"[^\"]+\"|“[^”]+”)){0,9}"
full=re.compile(r"\b(%s) (%s) of (?:the )?(%s|%s)\b"%(TI,NAME,Cre,ORG))
full2=re.compile(r"\b(European Council President|European Commission President|NATO Secretary General|United Nations Secretary-General|U\.N\. Secretary[- ]General) (%s)"%NAME)
full3=re.compile(r"\b(%s) of (?:the )?(%s) (%s)"%('Secretary General',ORG,NAME))
full4=re.compile(r"\bPope (Francis|Leo XIV)")
short=re.compile(r"\b(%s) (%s)"%(TI,NAME))
US=re.compile(r'\b(Trump|Biden|Obama|Pence|Harris|Bush|Clinton|Carter|Vance)\b')
CT={'England':'United Kingdom','Türkiye':'Turkey','Burma':'Burma (Myanmar)','Macedonia':'North Macedonia','Holy See':'Vatican City'}
def last(n):
    w=[z for z in re.sub(r"[,’']s?$",'',n).split() if z not in('Jr.','Sr.','II','III')]
    if re.search(r' (?:II|III|VI|I|XIV)$',n.strip()): return n.strip()   # regnal numbers: keep the whole name, so Felipe VI is not Mohammed VI
    return w[-1] if w else n
known=collections.defaultdict(collections.Counter);keymap={}
for x in o:
    for m in full.finditer(x['t']):
        n=m[2]; known[last(n)][(m[1],n,m[3])]+=1
known['Charles'][('King','Charles III','United Kingdom')]=1
known['Philippe'][('King','Philippe','Belgium')]=1
def norm(ttl,n,c):
    if re.match('(the )?(North|NATO)',c): c='NATO'
    elif 'United Nations' in c: c='United Nations'
    elif 'European' in c: c='European Union'
    return CT.get(c,c)
NOT=re.compile('Kim Yong Chol|Karwacki|Benny Gantz|Kitamura|Liu He|Khalid bin Salman|Tony Blair|Hollande')
def find(seg):
    r=[]
    used=[]
    for m in full.finditer(seg):
        n=m[2]
        # handle "President A and Prime Minister B of C"
        r.append((m[1],n,norm(m[1],n,m[3])));used.append(m.span())
    for m in full2.finditer(seg):
        r.append((m[1],m[2],'NATO' if 'NATO' in m[1] else 'United Nations' if 'N' in m[1][:3] or 'United' in m[1] else 'European Union'));used.append(m.span())
    for m in full3.finditer(seg): r.append((m[1],m[3],norm('',m[3],m[2])));used.append(m.span())
    for m in full4.finditer(seg): r.append(('Pope',m[1],'Vatican City'));used.append(m.span())
    for m in short.finditer(seg):
        if any(a<=m.start()<b for a,b in used) or US.search(m[2]): continue
        l=last(m[2]); 
        if l in known:
            (t,n,c),_=known[l].most_common(1)[0]
            r.append((t,n,norm(t,n,c)))
    out={}
    r=[(t,n,'North Korea' if 'Kim Jong' in n else c) for t,n,c in r]
    for t,n,c in r:
        i=seg.find(t+' '+n)
        if i>0 and re.search(r"(?:envoy|Envoy|letter|message|behalf|son|daughter|wife|adviser|aide|chief of staff|government|Government|capture|visit) (?:of |from |to |by )?$|(?:capture|against|regarding|about|about former|former) $",seg[:i]): continue
        if NOT.search(n) : continue
        if t=='Queen' and not re.search('Elizabeth|Margrethe|Mary',n): continue
        if i>0 and re.search(r"(?:Vice|Deputy|vice|deputy|First Deputy) $",seg[:i]): continue
        if i>0 and re.search(r"(?:meetings?|conversations?|remarks|note|tomb|residence|birthday|death|portrait|speech|address|visit|inauguration|funeral|update|briefing) (?:of|by|for|from|with|on) (?:former |late )?$",seg[:i]) and re.search(r"(?:recent|remarks by|note for|tomb of|residence of|birthday|death|portrait|speech by|address by|inauguration of|funeral|briefing|update)",seg[:i]): continue
        if re.search(r'\bof the (Senate|House)',n): continue
        out.setdefault((c,last(n)),(t,n,c))
    return list(out.values())
CALL=re.compile(r'(?:telephone conversation|telephone call|phone call|video teleconference|videoconference|video conference|virtual(?:ly)? (?:bilateral |trilateral |multilateral )?(?:meeting|met|summit|participated)|secure video|conference call|spoke by (?:tele)?phone|teleconference)s?')
MEET=re.compile(r'\b(?:met (?:briefly |privately |separately |again |jointly )?with|(?:bilateral|trilateral|quadrilateral|expanded|restricted|one-on-one|private|brief|pull-aside|informal|working|multilateral|separate)(?: [a-z\-]+){0,2} (?:meetings?|lunch|dinner|breakfast)|had (?:a |separate |an )?(?:[\w-]+ ){0,3}(?:meetings?|lunch|dinner|breakfast|tea)|dropped by a meeting|participated in (?:a |an )[\w\- ]{0,40}(?:meeting|lunch|dinner)|hosted|met)\b')
SKIP=re.compile(r'^The White House announced|announced that|will (?:travel|meet|have|host|welcome)|recorded an? |message|letter')

# STRICT RULE (v2): in ONE sentence: SUBJECT (President/he/they/Vice President) + contact verb phrase + leader as object;
# or leader joined to the subject ("he and Prime Minister X participated in/held/had a meeting", "they met").
SUBJ=r"(?:\b(?:[Tt]he President(?: and the Vice President| and Vice President [A-Z][\w. ]+?| and Mrs\. \w+| and Dr\. Biden| and First Lady [A-Z][\w. ]+?)?|[Hh]e(?: and (?:the Vice President|Vice President [A-Z][\w. ]+?|Mrs\. \w+|Dr\. Biden|the First Lady|First Lady [A-Z][\w. ]+?))?|[Tt]hey|(?<=, )President(?= (?:had|participated|has|met))|President (?:Trump|Biden|Obama)|[Tt]he Vice President|Vice President [A-Z][\w. ]+?))"
ADV=r"(?: also| then| each| again| separately| jointly| briefly| privately| later| both| formally| all| first| virtually)*"
EV=r"(?:meetings?|lunch(?:eon)?|dinner|breakfast|tea|summit|talks|audience|discussions?|conversations?|reception|pull-asides?|greeting|welcom\w+|exchange|visit|session|arrival ceremony|departure ceremony|signing ceremony|photograph\w*|walk|tour|coffee|round of golf|call)"
CEV=r"(?:telephone (?:conversations?|calls?)|(?:tele)?phone calls?|(?:secure |virtual )?video ?(?:tele)?conferences?|video (?:calls?|meetings?)|conference calls?|teleconferences?|virtual [\w\- ]{0,40}?(?:meetings?|summit|conversation)|(?:meeting|summit|conversation)[\w\- ]{0,25} (?:via|by) (?:video|tele)[\w ]*)"
VC=re.compile(SUBJ+ADV+r" (?:had|has|a|held|participated in|participated via|hosted|joined|led|convened|made|received|placed|spoke by|spoke via|spoke on|attended|took part in)\b(?P<gap>[^.;]{0,170}?)\b"+CEV+r"\b|"+SUBJ+ADV+r" (?:called|telephoned|spoke (?:by|on|over) (?:the )?(?:tele)?phone with|virtually met with|met virtually with|met via (?:secure )?(?:video ?|tele)conference with)\b")
VM=re.compile(SUBJ+ADV+r" (?:(?:had|held|hosted|participated in|attended|joined|convened|took part in|dropped by|began|concluded|continued|shared)\b(?P<gap>[^.;]{0,170}?)\b"+EV+r"\b|met(?: (?:briefly|privately|separately|again|jointly|informally|one-on-one|with|and|on|at|in)\b)|(?:greeted|welcomed|spoke with|spoke briefly with|received(?= (?:President|Prime|King|Chancellor|Pope|Amir|Crown|Sultan))|hosted|were (?:greeted|welcomed|received)|was (?:greeted|welcomed|received))(?: (?:by|at|on|in)\b)?|visited with|(?:\w+ )?(?:toured|walked|dined|golfed|played golf|had (?:dinner|lunch|breakfast|tea|coffee)) )")
JOIN=re.compile(r"\b[Hh]e and |\b[Tt]he President and |\b[Tt]he two leaders|\b[Tt]hey ")
NEG=re.compile(r"\b(?:cancell?ed|cancell?ation|postponed?|not met|scheduled|planned|was unable|declined|rescheduled|decision to|will)\b")
SUBCL=re.compile(r"\b(?:to discuss|regarding|concerning|about|to (?!the\b|a\b|an\b|his\b|their\b|al\b)[a-z]{3,}|who |which |whose |that |where |prior to|ahead of|following (?:his|the|a)|while |before |after |on behalf of)\b")
def obj(s,pos):
    """object part of the contact phrase: up to the first purpose/relative clause"""
    m=SUBCL.search(s,pos); return s[pos:m.start()] if m else s[pos:]
# a new verb after the object starts another action, e.g. "..., and announced ..."
NEWV=re.compile(r"(?:,| and| then) (?:he |they |the President )?(?:announced|signed|traveled|returned|delivered|toured|visited|recorded|participated|attended|had|met|held|issued|nominated|spoke|posted|played|watched)\b")
def spans(s,rx):
    for m in rx.finditer(s):
        g=(m.groupdict().get('gap') or '')
        if re.search(r"\b(?:announced|signed|traveled|returned|to discuss|recorded|briefings?|recent|letter|posted|update on)\b",g): continue
        if NEG.search(s[max(0,m.start()-40):m.end()+15]): continue
        # subject must not be someone else's pronoun inside a purpose clause
        yield m
def contact(s):
    r=[];cs=[]
    for m in spans(s,VC):
        o2=obj(s,m.end());n=NEWV.search(o2);o2=o2[:n.start()] if n else o2
        # gap may itself hold the leader ("had separate conversations with X")
        r.append(('leader_call',m,o2+' '+(m.groupdict().get('gap') or '')));cs.append(m.span())
    for m in spans(s,VM):
        if any(a<=m.start()<b or a<m.end()<=b for a,b in cs): continue
        o2=obj(s,m.end());n=NEWV.search(o2);o2=o2[:n.start()] if n else o2
        k='leader_call' if re.search(r'\b(?:virtual|video ?conference|videoconference|teleconference|by (?:tele)?phone|telephone)\b',m.group(0)+o2,re.I) else 'leader_meeting'
        r.append((k,m,(m.groupdict().get('gap') or '')+' '+o2))
    return r
# leader joined to the subject
J2=re.compile(r"\b(?:[Tt]he President|[Hh]e|[Tt]hey|President (?:Trump|Biden))(?:,| and| with|, along with|, together with|, accompanied by|, joined by)(?P<l>[^;]{3,400}?)(?:,)? (?:(?:also |then |each |both |jointly |all |again )*(?:participated in|held|had|attended|met\b|toured|walked|dined|took part|delivered remarks|signed|posed|visited|shared|greeted|observed|watched|played))")
def SS(t): return [q for z in T.sents(t) for q in re.sub(r'\b(U\.S\.|U\.K\.|D\.C\.|U\.N\.|Jr\.|p\.m\.|a\.m\.) (?=(?:He|They|She|Later|Then|Also|In the|During the|After|On the|Upon|At the|While)\b)',r'\1\0',z).split('\0')]
SUBJ1=re.compile(SUBJ)
CO=re.compile(r"(?:,| and|, and)(?: then| also| later)? (?:met(?: briefly| privately)? with|(?:had|held) [\w\-– ,']{0,60}?"+EV+r"(?: [\w ]{1,25})? with|had [\w\-– ,']{0,60}?bilateral meeting|spoke (?:briefly )?with|had (?:dinner|tea|lunch|breakfast|coffee) [\w ]{0,20}?with|were greeted by|was greeted by)")
OWN=re.compile(r"\b(?:[Dd]uring|[Ff]ollowing|[Aa]fter) his (?:bilateral |trilateral |working )?(?:meetings?|telephone conversations?|lunch|dinner) with")
out={};ann=[]
for x in o:
    for s in SS(x['t']):
        if re.match(r'^The White House announced',s) or 'announced that' in s[:60]:
            ann.append((x['d'],x['id'],s)); continue
        hits=[(k,o2,m.group(0)) for k,m,o2 in contact(s)]
        for m in J2.finditer(s):
            if re.search(r'\b(?:announced|to discuss|traveled|returned|signed)\b',m['l']) or NEG.search(s[max(0,m.start()-30):m.end()+20]): continue
            e=re.match(r'(?:[^.;]{0,80}?\bwith)',s[m.end():])
            if e and re.search(r'(?:held|had|participated in|met)$',m.group(0)):
                q=obj(s,m.end()+e.end());hits.append(('leader_call' if re.search('call|telephone|video|virtual',e.group(0)) else 'leader_meeting',q,'met '+e.group(0)))
            hits.append(('leader_call' if re.search(r'virtual|videoconf|video conf|video tele|telephone|teleconf|conference call|phone call',s[m.start():m.end()+80]) else 'leader_meeting',m['l'],m.group(0)[-60:]))
        # coordinated verbs sharing the President as subject: "he participated in X, met with Y, and ..."
        for m in CO.finditer(s):
            b=s[:m.start()]
            if not SUBJ1.search(b) or re.search(r"\b(?:who|whose|which)\b",b[-160:]) or NEG.search(s[max(0,m.start()-30):m.end()+10]): continue
            o2=obj(s,m.end());n=NEWV.search(o2);o2=o2[:n.start()] if n else o2
            hits.append(('leader_call' if re.search('telephone|video|virtual|conference call',m.group(0)+o2[:60]) else 'leader_meeting',o2,m.group(0)))
        for m in OWN.finditer(s):
            if SUBJ1.search(s): hits.append(('leader_call' if 'conversation' in m.group(0) or 'call' in m.group(0) else 'leader_meeting',re.split(r', (?:the President|he|they)\b',obj(s,m.end()))[0],m.group(0)))
        for kind,seg,v in hits:
            seg=re.sub(r'\s+',' ',seg)
            actor='Vice President' if re.search(r'^(?:the )?Vice President\b',v,re.I) else 'President'
            for t,n,c in find(seg):
                k=(x['d'],kind,actor,c,last(n))
                out.setdefault(k,dict(d=x['d'],type=kind,actor=actor,title=t,name=n,country=c,src=x['id'],txt=s,soft=bool(re.search(r'greet|welcom|ceremony|photograph|reception|toured|walk',v) and not re.search(r'\bmet\b|meeting|dinner|lunch|talks|breakfast|tea\b',v)) ))
                if out[k]['soft'] and (not re.search(r'greet|welcom|ceremony|photograph|reception|toured|walk',v) or re.search(r'\bmet\b|meeting|dinner|lunch|talks|breakfast|tea\b',v)): out[k]['soft']=False;out[k]['txt']=s
rows=list(out.values())
json.dump(rows,open(T.G+'leaders.json','w'));json.dump(ann,open(T.G+'ann.json','w'))
if __name__=='__main__': print(len(rows))
