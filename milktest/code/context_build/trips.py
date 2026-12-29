import json,re,datetime as dt
G='/tmp/claude-0/s/949254820378/scratchpad/ec/gov/'
o=json.load(open(G+'dj.json'))
o=[x for x in o if not re.match(r'(Subjects|Names|Categories|Locations):',x['t'])]
o.sort(key=lambda x:x['d'])
HOME=re.compile(r'(?:in|on|at) the (?:Oval Office|White House\b(?! Conf)|South Lawn|Cabinet Room|Roosevelt Room|East Room|Rose Garden|State Dining Room|Blue Room|Situation Room|South Portico|West Wing|Private Dining|Diplomatic Reception)')
ST=set('AL AK AZ AR CA CO CT DE FL GA HI ID IL IN IA KS KY LA ME MD MA MI MN MS MO MT NE NV NH NJ NM NY NC ND OH OK OR PA RI SC SD TN TX UT VT VA WA WV WI WY PR VI GU AS MP'.split())
C='''Afghanistan Albania Algeria Angola Argentina Armenia Australia Austria Azerbaijan Bahrain Bangladesh Belarus Belgium Belize Bolivia Botswana Brazil Bulgaria Cambodia Cameroon Canada Chad Chile China Colombia Cuba Cyprus Denmark Ecuador Egypt Estonia Ethiopia Fiji Finland France Gabon Georgia Germany Ghana Greece Greenland Guatemala Guinea Guyana Haiti Honduras Hungary Iceland India Indonesia Iran Iraq Ireland Israel Italy Jamaica Japan Jordan Kazakhstan Kenya Kosovo Kuwait Kyrgyzstan Laos Latvia Lebanon Liberia Libya Lithuania Luxembourg Madagascar Malawi Malaysia Maldives Mali Malta Mauritania Mauritius Mexico Moldova Monaco Mongolia Montenegro Morocco Mozambique Namibia Nepal Netherlands Nicaragua Niger Nigeria Norway Oman Pakistan Palau Panama Paraguay Peru Philippines Poland Portugal Qatar Romania Russia Rwanda Samoa Senegal Serbia Singapore Slovakia Slovenia Somalia Spain Sudan Suriname Sweden Switzerland Syria Taiwan Tajikistan Tanzania Thailand Togo Tonga Tunisia Turkey Türkiye Turkmenistan Tuvalu Uganda Ukraine Uruguay Uzbekistan Venezuela Vietnam Yemen Zambia Zimbabwe England Scotland Bahamas Barbados Micronesia Nauru'''.split()+['Vatican City','West Bank','Saudi Arabia','United Kingdom','South Korea','North Korea','South Africa','United Arab Emirates','New Zealand','Sri Lanka','Costa Rica','El Salvador','Dominican Republic','Northern Ireland','Papua New Guinea','Marshall Islands','Cook Islands','Trinidad and Tobago','Czech Republic','Bosnia and Herzegovina','North Macedonia','Macedonia','Ivory Coast','Côte d\'Ivoire','Burkina Faso','Sierra Leone','Saint Lucia','Cabo Verde','Holy See','Palestinian Authority','Republic of the Congo','Democratic Republic of the Congo','Equatorial Guinea','Guinea-Bissau','Comoros','Seychelles','Antigua and Barbuda','Grenada','Dominica','Solomon Islands','Vanuatu','Kiribati','Benin','Burundi','Eswatini','Lesotho','Djibouti','Eritrea','Gambia','Croatia','Burma','Brunei','Timor-Leste','Bhutan','Liechtenstein','Andorra','San Marino','South Sudan','Central African Republic']
Cre='|'.join(sorted(map(re.escape,C),key=len,reverse=True))
METRO=['Arlington, VA','Potomac Falls','Sterling, VA','McLean','Bethesda','Joint Base Andrews','National Harbor','Oxon Hill','Alexandria, VA','Joint Base Myer','Langley','Landover','Chevy Chase','Largo, MD','Upper Marlboro','Silver Spring','Fort Belvoir','Mount Vernon','Camp Springs','Falls Church','Rockville','Fairfax','Suitland','Springfield, VA','Tysons','Greenbelt','Fort Meade','Bowie','Chantilly','Dulles','Reston','Lanham','Hyattsville','Gaithersburg','Beltsville','Accokeek','Prince George','Vienna, VA','Germantown, MD','Leesburg','Ashburn','Fort McNair','Pentagon','Capitol Heights']
RES=['Palm Beach','Bedminster','Greenville, DE','Wilmington, DE','New Castle, DE','Rehoboth','Camp David','Jupiter, FL','Morristown','Dover, DE','Mar-a-Lago','Doral','Thurmont']
AB=r'\b([A-Z]|U\.S|St|Sen|Sens|Rep|Reps|Gov|Govs|Gen|Adm|Lt|Col|Jr|Sr|Mrs|Dr|Mr|Ms|Maj|Sgt|Capt|Brig|Vice Adm|Inc|Co|Corp|Ft|Mt|No|Cpl|Pfc|Spc|Cmdr|Del|D\.C|Rev|Msgr|Prof)\.'
def sents(t):
    t=re.sub(AB,lambda m:m[0].replace('.','\u2024'),t)
    return [s.replace('\u2024','.') for s in re.split(r'(?<=[.!?]["”)]) (?=[A-Z])|(?<=[.!?]) (?=[A-Z])',t)]
P=r"[A-ZÀ-ÝŁŚŞ][\w'’.\-–]*"
placere=re.compile(r"((?:%s|of|de|la|the|el|at|al|du|und|am|in|-)(?: (?:%s|of|de|la|le|the|el|al|du|am|sur|and))*), (%s|%s)\b"%(P,P,'|'.join(ST),Cre))
def main():
    trips=[];cur=None;log=[]
    for x in o:
        for s in sents(x['t']):
            if 'will travel' in s or re.match(r'The (White House|President) announced',s): continue
            s=s.replace('Washinton','Washington')
            if cur and all(r in ST for _,_,r in cur['stops']) and x['d']>cur['last'] and HOME.search(s) and not re.search('telephone|video|will ',s) and 'resident' in s:
                cur['end']=cur['last'];cur['closed']=False;trips.append(cur);cur=None
            if 'was released from detention' in s: continue
            if cur and 'crossed the border into Ukraine' in s: cur['stops'].append((x['d'],'Kyiv, Ukraine','Ukraine'));cur['last']=x['d']
            for m in re.finditer(r'\b(traveled|returned|flew|departed for|sailed)\b(?: back)?( to| for|)\b ?(.*?)(?=\b(?:traveled|returned|flew)\b|$)',s):
                pre=s[:m.start()]
                if re.search(r'\bwho (?:\w+ ){0,3}$',pre): continue
                # subject test
                subj=re.findall(r'\b(the President|[Hh]e|they|she|She|Vice President|Mrs\. \w+|President \w+|\w+ \w+)\b(?= (?:and [^,]{3,80} )?$)',pre)
                if re.search(r'Vice President (?:[A-Z][\w.]* ?){1,4}$|Mrs\. Trump $|The First Lady $',pre) and not re.search(r'([Hh]e|the President) and ',pre): continue
                seg=m[3]
                if re.match(r'(?:the )?(Washington, DC|White House|Washington, D)',seg) or re.search(r'^[^,]{0,60}, Washington, DC',seg) and False:
                    if cur: cur['end']=x['d'];cur['closed']=True;trips.append(cur);cur=None
                    continue
                if 'Washington, DC' in seg[:60] and m[1]=='returned':
                    if cur: cur['end']=x['d'];cur['closed']=True;trips.append(cur);cur=None
                    continue
                pl=None
                seg2=re.split(r', where|\. | while ',seg)[0]
                q=placere.search(seg2)
                if q:
                    pl=(q[1]+', '+q[2]); rg=q[2]
                elif 'New York City' in seg2: pl='New York City, NY';rg='NY'
                elif 'Camp David' in seg2: pl='Camp David, MD';rg='MD'
                elif 'into Ukraine' in seg: pl='Kyiv, Ukraine';rg='Ukraine'
                elif 'Vatican' in seg2: pl='Vatican City';rg='Vatican City'
                elif re.search(r'\b(Singapore|Guam)\b',seg2) : pl=re.search(r'\b(Singapore|Guam)\b',seg2)[0];rg='GU' if pl=='Guam' else pl
                else: continue
                pl=re.sub(r'^(the|in|at|of) ','',pl)
                if re.search(r'DC$|Washington',pl) and rg not in('WA',) and 'Crossing' not in pl and rg not in ST and rg not in C: continue
                if pl.startswith('Israel, Saudi'): continue
                if cur is None: cur=dict(start=x['d'],stops=[],src=x['id'],txt=s[:300],closed=False)
                cur['stops'].append((x['d'],pl,rg)); cur['last']=x['d']
        # stale guard
    if cur: cur['end']=cur['last'];trips.append(cur)
    return trips
if __name__=='__main__':
    T=main()
    for t in T:
        t['foreign']=[c for c in dict.fromkeys({'England':'United Kingdom','Scotland':'United Kingdom','Northern Ireland':'United Kingdom'}.get(r,r) for _,_,r in t['stops']) if c not in ST]
        ns=[s for s in t['stops'] if not any(k in s[1] for k in METRO)]
        t['local']=not ns
        t['days']=(dt.date.fromisoformat(t['end'])-dt.date.fromisoformat(t['start'])).days
    json.dump(T,open(G+'trips.json','w'))
    print(len(T),sum(t['local'] for t in T),sum(bool(t['foreign']) for t in T))
    for t in T:
        if t['foreign']: print(t['start'],t['end'],t['foreign'],[s[1] for s in t['stops']][:9])
    print('LONG');
    for t in T:
        if t['days']>7 and not t['local'] and not t['foreign']: print(t['start'],t['end'],[s[1] for s in t['stops']][:8])
