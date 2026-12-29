"use strict";
// ---------- utilidades ----------
let RND=Math.random;
const ri=(a,b)=>a+Math.floor(RND()*(b-a+1));
const pick=a=>a[Math.floor(RND()*a.length)];
const shuf=a=>{a=a.slice();for(let i=a.length-1;i>0;i--){const j=Math.floor(RND()*(i+1));[a[i],a[j]]=[a[j],a[i]]}return a};
const esc=s=>String(s).replace(/[&<>"]/g,m=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[m]));
const fmt=(n,d=0)=>{const r=Number(n.toFixed(d))+0,[i,f]=Math.abs(r).toFixed(d).split('.');return (r<0?'−':'')+i.replace(/\B(?=(\d{3})+(?!\d))/g,'.')+(f?','+f:'')};

// ---------- corrector de nombres ----------
const deac=s=>s.toLowerCase().normalize('NFD').replace(/[\u0300-\u036f]/g,'');
const PHR=[
 [/\ba a p p\b|\baa ?pp\b/g,'administraciones publicas'],[/\bip?s[fls]{2,3}h\b|\bislsh\b/g,'instituciones sin fines lucro servicio hogares'],[/\bsin (animo|fin) de lucro\b/g,'sin fines de lucro'],
 [/\bbce\b/g,'banco central europe'],[/\bue\b/g,'europe'],[/\bsifmi\b/g,'servicios intermediacion financiera medidos indirectamente'],
 [/\bimpuestos? (del |de )?(tipo )?(sobre )?(el )?valor (anadido|agregado)( iva)?\b/g,'iva'],
 [/\bderechos especiales de giro\b/g,'deg'],[/\bpib( ?pm)?\b/g,'producto interior bruto'],[/\bvab\b/g,'valor anadido bruto'],[/\bebe\b/g,'excedente explotacion bruto'],
 [/\brnbd\b/g,'renta nacional bruta disponible'],[/\brnb\b/g,'renta nacional bruta'],[/\bgcf\b/g,'gasto consumo final'],[/\bfbcf\b/g,'formacion bruta capital fijo'],[/\bfbc\b/g,'formacion bruta capital'],[/\bccf\b/g,'consumo capital fijo'],[/\bci\b/g,'consumo intermedio'],[/\bra\b/g,'remuneracion asalariados'],
 [/\bied\b|\binversion directa (exterior|extranjera)\b|\binversion extranjera directa\b/g,'inversion exterior directa'],[/\bsegs? social\b|\bss\b/g,'seguridad social'],
 [/\beurozona\b/g,'zona euro'],[/\b(por )?cuenta propia\b/g,'autonomo'],
 [/\bn ?c ?o ?p\b|\bno (comprendid|incluid)[oa]s en otr[oa]s? (partes?|partidas?|rubricas?|lugar(es)?)\b/g,'ncop'],
 [/\b(aseguradoras?|companias? aseguradoras?|empresas? aseguradoras?)\b/g,'empresas seguro'],[/\bfuera de\b/g,'no']];
const STOP=new Set('el la los las lo un una uno unos unas de del al a y e o u en por para con sobre su sus que se cargo etc entre atribuible atribuid tipo asociad derivad debid the vinculad ligad union carg pertenec pertenecen pertenecient son estan esta es para sobr entr'.split(' '));
const NEUTRO=new Set('cuent operacion sector subsector sald espan espanol conjunt codig total'.split(' '));
const EXC={pais:'pais',paises:'pais',interes:'interes',intereses:'interes',mas:'mas',menos:'menos',sin:'sin',no:'no',otros:'otr',otras:'otr',otro:'otr',otra:'otr',tras:'tras',ncop:'ncop',iva:'iva',deg:'deg',europe:'europe'};
const stem=w=>{if(EXC[w])return EXC[w];if(w.length>=4&&w.endsWith('s'))w=w.slice(0,-1);if(w.length>=4&&/[aeo]$/.test(w))w=w.slice(0,-1);return w};
const SYN={excluid:'except',exclusion:'except',salv:'except',excluyend:'except',distint:'except',organism:'organ',exterior:'exterior',extranjer:'exterior',tenedor:'tomador',asegurad:'tomador',retenid:'reinvertid',comprad:'adquirid',compr:'adquisicion',vent:'cesion',disposicion:'cesion',cobrad:'cobrar',recibid:'cobrar',cobr:'cobrar',recibir:'cobrar',pagad:'pagar',pag:'pagar',demas:'otr',suplement:'suplementari',empres:'sociedad',compan:'sociedad',compani:'sociedad',metalic:'efectiv',diner:'efectiv',titul:'valor',famili:'hogar',controlad:'control',empleador:'empleador',patron:'empleador',participant:'participe',participes:'participe',participe:'participe',particip:'participe',negativ:'menos'};
SYN.gast='gast';
const toks=s=>{let t=' '+deac(s).replace(/\(–\)|\(-\)/g,' ').replace(/[^a-z0-9]+/g,' ')+' ';for(const[r,x]of PHR)t=t.replace(r,x);
  const out=[];for(const w of t.split(' ')){if(!w)continue;const r=stem(w);if(STOP.has(w)||STOP.has(r))continue;out.push({w,r,t:SYN[r]||r})}return out};
const parseVar=v=>{const opt=new Set(),req=[],grp=[];for(const p of v.split(/(\[[^\]]*\])/)){if(p.startsWith('[')){const g=toks(p.slice(1,-1));g.forEach(x=>opt.add(x.t));if(g.some(x=>x.t==='no'))grp.push(g)}else req.push(...toks(p))}
  const r=new Map();req.forEach(x=>r.has(x.t)||r.set(x.t,x.w));r.forEach((_,k)=>opt.delete(k));return{req:r,opt,grp}};
const cacheV=new Map(),pv=v=>{let x=cacheV.get(v);if(!x)cacheV.set(v,x=parseVar(v));return x};
const dl=(a,b,max)=>{if(Math.abs(a.length-b.length)>max)return 99;const d=[];for(let i=0;i<=a.length;i++){d[i]=[i];for(let j=1;j<=b.length;j++){if(!i){d[0][j]=j;continue}
  d[i][j]=Math.min(d[i-1][j]+1,d[i][j-1]+1,d[i-1][j-1]+(a[i-1]===b[j-1]?0:1));if(i>1&&j>1&&a[i-1]===b[j-2]&&a[i-2]===b[j-1])d[i][j]=Math.min(d[i][j],d[i-2][j-2]+1)}}return d[a.length][b.length]};
const VOC=new Map();// raíz escrita → raíz con sinónimos resueltos
const vocAdd=s=>toks(s.replace(/[\[\]]/g,' ')).forEach(x=>VOC.set(x.r,x.t));
for(const k in SYN)VOC.set(k,SYN[k]);
for(const c in ITEMS){vocAdd(ITEMS[c].n);ITEMS[c].alt.forEach(vocAdd)}
CTA.forEach(c=>{vocAdd(c.n);c.s.concat(c.a?[c.a]:[]).forEach(s=>{vocAdd(s[1]);s[2].forEach(vocAdd)})});
vocAdd('interior exterior directo indirecto activo pasivo inicial final público privado corto largo plazo residente bruto neto nacional productor productos efectivo imputado individual colectivo real nominal neutral regular');
for(const w of STOP)if(w.length>4)VOC.set(w,'');
const NEAR=new Map();// palabra desconocida → palabras conocidas más parecidas
const near=r=>{let x=NEAR.get(r);if(x)return x;let bd=3,o=new Set();for(const[k,t]of VOC){if(k.length<4)continue;const mx=k.length>=8?2:1,d=dl(r,k,mx);if(d>mx||d>bd)continue;if(d<bd){bd=d;o=new Set()}o.add(t)}NEAR.set(r,o);return o};
// Compara lo escrito con una lista de variantes
function cmpName(txt,vars,chk){
  const all=toks(txt),U=new Map();all.forEach(x=>U.has(x.r)||U.set(x.r,x));let best=null;
  for(const v of vars){const{req,opt,grp}=pv(v),got=new Set(),extra=[],typo=[];
    for(const[r,x]of U){if(req.has(x.t)||opt.has(x.t)){got.add(x.t);continue}if(NEUTRO.has(x.t))continue;
      let hit=null;if(!VOC.has(r)&&r.length>=3)for(const k of near(r))if(k===''||req.has(k)||opt.has(k)){hit=k;break}
      if(hit===null)extra.push(x.w);else{got.add(hit);typo.push(x.w)}}
    const missing=[...req.keys()].filter(k=>!got.has(k)).map(k=>({t:k,w:req.get(k)}));
    for(const g of grp)if(g.some(x=>!req.has(x.t)&&got.has(x.t)))g.forEach(x=>{if(!got.has(x.t)&&!req.has(x.t))missing.push({t:x.t,w:x.w})});
    const sc=missing.length*1.01+extra.length;if(!best||sc<best.sc)best={sc,ok:!sc&&U.size>0&&(!chk||chk(all.map(x=>VOC.has(x.r)?x:{t:[...near(x.r)][0]||x.t}))),missing,extra,typo,v,got};if(best.ok)break}
  return best}
const varsOf=c=>[ITEMS[c].n,...ITEMS[c].alt];
const cmpItem=(txt,c)=>cmpName(txt,varsOf(c),ITEMS[c].chk);
const nameCode=(txt,except,list)=>{for(const c of list||Object.keys(ITEMS))if(c!==except&&cmpItem(txt,c).ok)return c;return null};
// ---------- corrector de códigos ----------
const normCode=s=>deac(s).replace(/[^a-z0-9*]/g,'').replace(/^(b\d+)(\*?)([gnb]?)(\*?)$/,(m,a,x,l,y)=>a+(x||y)+(l==='b'?'g':l));
const codeOk=(txt,c)=>{const u=normCode(txt),t=normCode(c);return !!u&&(u===t||(t==='b9f'&&u==='b9'))};
// en sectores vale omitir la S: «11» = «S.11»
const conS=(txt,g)=>g==='S'&&/^[\s.]*\d/.test(txt)?'S'+txt:txt;
const codeName=txt=>Object.keys(ITEMS).find(c=>codeOk(txt,c));
// números: admite 1.250 / 1250 / 1,333 / 1.333 / −5
const parseNum=s=>{s=String(s).trim().replace(/[−–]/g,'-').replace(/[\s€%]/g,'').replace(/^\+/,'');if(!/^-?[\d.,]*\d[\d.,]*$/.test(s))return[];const o=new Set();
  const a=Number(s.replace(/\./g,'').replace(',','.'));if(!isNaN(a)&&(/^-?\d{1,3}(\.\d{3})+(,\d+)?$/.test(s)||!s.includes('.')))o.add(a);
  const b=Number(s.replace(',','.'));if(!isNaN(b)&&(s.match(/[.,]/g)||[]).length<=1)o.add(b);return[...o]};
const numOk=(s,v,tol=0)=>parseNum(s).some(x=>Math.abs(x-v)<=tol+1e-9);

// ---------- progreso ----------
const KEY='cn-tema1-v1';
const blank=()=>({v:1,cards:{},acc:{},days:{},best:0,exams:[],prefs:{}});
let st=blank();
const store={load(){try{const s=JSON.parse(localStorage.getItem(KEY));if(s&&s.cards)st=Object.assign(blank(),s)}catch(e){}},save(){try{localStorage.setItem(KEY,JSON.stringify(st));return true}catch(e){return false}}};
let NOW=()=>new Date();
const today=()=>{const d=NOW();return Math.floor(Date.UTC(d.getFullYear(),d.getMonth(),d.getDate())/864e5)};
const IV=[0,1,3,7,16,35,75];
const card=id=>st.cards[id];
function grade(id,ok,{hint=false}={}){const t=today(),prev=card(id)?JSON.parse(JSON.stringify(card(id))):null,c=st.cards[id]||(st.cards[id]={b:0,due:t,ok:0,ko:0,e:0});
  if(ok){c.ok++;if(c.e&&c.okd!==t&&c.fd!==t)c.e--;
    if(!hint&&c.okd!==t){if(c.fd===t){c.b=1;c.due=t+1}else if(c.due<=t||!prev){c.b=Math.min(6,c.b+1);c.due=t+IV[c.b]}}
    if(hint&&(c.due<=t))c.due=t+1;
    c.okd=t}
  else{c.ko++;c.b=0;c.due=t;c.fd=t;c.e=2;delete c.okd}
  st.days[t]=(st.days[t]||0)+1;store.save();return prev}
function ungrade(id,prev){if(prev)st.cards[id]=prev;else delete st.cards[id];const t=today();st.days[t]=Math.max(0,(st.days[t]||1)-1)}
const mastery=ids=>ids.length?Math.round(100*ids.reduce((s,i)=>s+Math.min(card(i)?card(i).b:0,3)/3,0)/ids.length):0;
const GOAL=10;
const streak=()=>{let t=today(),n=0;if(!(st.days[t]>=GOAL))t--;while(st.days[t]>=GOAL){n++;t--}return n};
const dueIds=(pool)=>pool.filter(i=>card(i)&&card(i).due<=today());
const errIds=(pool)=>pool.filter(i=>card(i)&&card(i).e>0);
// elige n: primero lo que toca hoy, luego nuevo (de lo general a lo concreto), luego lo menos sabido
function choose(pool,n,rank=()=>0){const due=shuf(dueIds(pool)).sort((a,b)=>card(a).b-card(b).b),nw=shuf(pool.filter(i=>!card(i))).sort((a,b)=>rank(a)-rank(b)),
  rest=shuf(pool.filter(i=>card(i)&&card(i).due>today())).sort((a,b)=>card(a).due-card(b).due);
  return shuf([...due,...nw,...rest].slice(0,n))}
// copia de seguridad
const backup=()=>'CN1:'+btoa(unescape(encodeURIComponent(JSON.stringify(st))));
const restore=s=>{const m=String(s).replace(/\s+/g,'').match(/CN1:([A-Za-z0-9+/=]+)/);if(!m)return false;try{const o=JSON.parse(decodeURIComponent(escape(atob(m[1]))));if(!o||typeof o.cards!=='object'||!o.cards)return false;st=Object.assign(blank(),o);store.save();return true}catch(e){return false}};
