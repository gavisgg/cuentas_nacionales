"use strict";
// ---------- Diagrama de la sucesión de cuentas, dibujado como grafo ----------
// Cajas: [cuenta, fila, columna]. Columnas: c centro, l izquierda, r derecha, s derecha con sangría
// Flechas: [de, a, forma]. Formas: '' normal, 'v' baja por el margen, 'd' desglose, 'h' se une por el lado
const GRA={
cc:{t:'Cuentas corrientes',n:[['I',1,'c'],['II.1.1',2,'c'],['II.1.2',3,'c'],['II.2',4,'c'],['II.4.1',5,'l'],['II.3',5,'r'],['II.4.2',6,'r']],
 e:[['I','II.1.1'],['II.1.1','II.1.2'],['II.1.2','II.2'],['II.2','II.4.1'],['II.2','II.3'],['II.3','II.4.2']]},
ab:{t:'Acumulación y balances',n:[['IV.1',1,'c'],['III.1.1',2,'l'],['III.1.2',3,'l'],['III.2',4,'l'],['III.3.1',2,'r'],['III.3.2',3,'r'],['III.3.2.1',4,'s'],['III.3.2.2',5,'s'],['IV.2',6,'c'],['IV.3',7,'c']],
 e:[['IV.1','III.1.1'],['IV.1','III.3.1'],['III.1.1','III.1.2'],['III.1.2','III.2'],['III.3.1','III.3.2'],['III.3.2','III.3.2.1','d'],['III.3.2','III.3.2.2','d'],['III.2','IV.2'],['III.3.2','IV.2','v'],['IV.2','IV.3']]},
rm:{t:'Resto del mundo',n:[['V.I',1,'l'],['V.II',2,'l'],['V.IV.1',2,'r'],['V.III.1.1',3,'l'],['V.III.1.2',4,'l'],['V.III.2',5,'l'],['V.III.3.1',3,'r'],['V.III.3.2',4,'r'],['V.IV.2',6,'c'],['V.IV.3',7,'c']],
 e:[['V.I','V.II'],['V.II','V.III.1.1'],['V.IV.1','V.III.1.1'],['V.IV.1','V.III.3.1'],['V.III.1.1','V.III.1.2'],['V.III.1.2','V.III.2'],['V.III.3.1','V.III.3.2'],['V.III.2','V.IV.2'],['V.III.3.2','V.IV.2'],['V.IV.2','V.IV.3']]}};
GRA.todo={t:'Corrientes, acumulación y balances',
 n:[...GRA.cc.n,...GRA.ab.n.map(([c,r,k])=>c==='IV.1'?[c,7,'r']:[c,r+6,k])],
 e:[...GRA.cc.e,['II.4.1','III.1.1'],['II.4.2','III.1.1','h'],...GRA.ab.e]};
const GZ={cc:'Corrientes',ab:'Acumulación y balances',rm:'Resto del mundo',todo:'Completo'};

const gName=c=>{const s=c.n.replace(/^Cuentas? de /,'');return s[0].toUpperCase()+s.slice(1)};
const gCta=c=>`${badge(c.id)} <b>${esc(gName(c))}</b>`;
const gSal=c=>c.s.map(s=>`${badge(s[0])} ${esc(s[1])}`).join('<br>')+(c.a?`<small>${c.z==='rm'?'También':'Total economía'}: ${c.a[0]?badge(c.a[0])+' ':''}${esc(c.a[1])}</small>`:'');
const gLab=(id,k)=>k==='c'?gCta(CT[id]):gSal(CT[id]);
const gSame=(a,b,k)=>k==='c'?a===b:CT[a].s[0][0]===CT[b].s[0][0];

// Corrige una caja escrita a mano. Devuelve qué parte está bien: código y nombre
function gCheck(id,k,cod,nom){const c=CT[id];
 if(k==='c')return{c:codeOk(cod,id),n:cmpName(nom,accVars(c)).ok||(st.acc[`dg:${id}:nom`]||[]).includes(normTxt(nom)),p:['cod','nom']};
 // el código ya dice si es bruto, así que esa palabra se puede omitir en el nombre
 const vs=x=>[x[1],...x[2]].flatMap(v=>[v,v.replace(/\bbrut[oa]\b/gi,'[$&]')]),own=(st.acc[`dg:${id}:sn`]||[]).includes(normTxt(nom));
 const ps=cod.split(/\s*[\/,]\s*|\s+[ye]\s+/).filter(x=>x.trim());
 if(c.s.length>1&&ps.length>1){const both=c.s.every(s=>ps.some(p=>codeOk(p,s[0])))&&ps.length===2,j=vs(['',c.s.map(s=>s[1]).join(' / '),[c.s.map(s=>s[2][0]||s[1]).join(' / ')]]);return{c:both,n:own||cmpName(nom,j).ok,p:['sc','sn']}}
 const L=c.s.map(s=>[s,['sc','sn']]).concat(c.a?[[c.a,c.a[0]?['ac','an']:['an','an']]]:[]).filter(x=>x[0][0]);
 const R=L.map(([s,p])=>({c:codeOk(cod,s[0]),n:cmpName(nom,vs(s)).ok,p}));
 const r=R.find(x=>x.c&&x.n)||R.find(x=>x.c)||R.find(x=>x.n)||{c:false,n:false,p:['sc','sn']};
 return Object.assign({},r,{n:r.n||own})}

let G=null;// estado del diagrama abierto
function graph(z,mode,back){const g=GRA[z],drag=mode==='drag';if(G)G.stop();
 const P=drag?g.n.flatMap(([id])=>[{id,k:'c'},{id,k:'s'}]):[];// piezas
 const order={c:shuf(P.filter(p=>p.k==='c')),s:shuf(P.filter(p=>p.k==='s'))};
 G={z,mode,at:{},txt:{},good:new Set(),bad:new Map(),sel:null,aim:null,tab:'c',edit:null,checked:false,graded:false,skip:false};const D=G;
 const keys=g.n.flatMap(([id])=>[id+'|c',id+'|s']),KN={c:'Cuenta',s:'Saldo'};
 const filled=k=>drag?!!D.at[k]:!!(D.txt[k]&&(D.txt[k][0].trim()||D.txt[k][1].trim()));
 show(`<header class="sess"><button class="ib" data-x aria-label="Salir">${ICO.x}</button><span class="bar"><i id="gb" style="width:0"></i></span><span class="cnt" id="gc"></span></header>
 <main class="gmain ${drag?'gdrag':'gwrite'}"><div class="gcol"><p class="eyebrow">${drag?'Arrastrar':'Escribir'}</p><h1>${g.t}</h1><p class="note">${drag?'Arrastra cada pieza a su caja. También puedes tocar una pieza y después la caja.':'Toca una caja y escribe el código y el nombre. En la segunda vale el saldo o el agregado.'}</p>
 <div class="graph" id="gr"><svg aria-hidden="true"><defs><marker id="ah" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto"><path d="M0 0L10 5L0 10z"/></marker></defs><g></g></svg>
 ${g.n.map(([id,r,c],i)=>`<div class="node n-${c}" data-n="${id}" style="grid-row:${r}"><div class="slot" data-s="${id}|c"></div><div class="slot sal" data-s="${id}|s"></div></div>`).join('')}</div></div>
 <aside class="tray" id="tray"></aside></main>`);
 app.className='xwide';
 const gr=$('#gr'),slotEl=k=>$(`[data-s="${k}"]`,gr);
 // --- flechas ---
 const lines=()=>{const B=gr.getBoundingClientRect();if(!B.width)return;const box=id=>{const r=$(`[data-n="${id}"]`,gr).getBoundingClientRect();return{l:r.left-B.left,r:r.right-B.left,t:r.top-B.top,b:r.bottom-B.top,x:(r.left+r.right)/2-B.left,y:(r.top+r.bottom)/2-B.top}},cl=(v,a,b)=>Math.max(a,Math.min(b,v)),m=18;
  $('svg',gr).setAttribute('viewBox',`0 0 ${B.width} ${B.height}`);
  $('svg g',gr).innerHTML=g.e.map(([a,b,f])=>{const A=box(a),C=box(b);let d,x=' marker-end="url(#ah)"';
   if(f==='v')d=`M${A.l+9} ${A.b}V${C.t-2}`;
   else if(f==='d'){d=`M${A.l+9} ${C.y}H${C.l}`;x=' class="des"'}
   else if(f==='h'){d=`M${A.l} ${A.y}H${C.x}`;x=''}
   else{const col=id=>g.n.find(x=>x[0]===id)[2],q=(A.r-A.l)/4;let sx=A.x,ex=C.x;
    if(col(a)==='c'&&col(b)!=='c')sx=cl(C.x,A.l+q,A.r-q);// se abre en dos ramas
    else if(col(b)==='c'&&col(a)!=='c')ex=cl(A.x,C.l+m,C.r-m);// vuelve al centro
    else if(Math.abs(A.x-C.x)>3){sx=cl(C.x,A.l+m,A.r-m);ex=cl(A.x,C.l+m,C.r-m)}
    d=`M${sx} ${A.b}L${ex} ${C.t-2}`}
   return`<path d="${d}"${x}/>`}).join('')};
 const ro=new ResizeObserver(lines);ro.observe(gr);$$('.node',gr).forEach(n=>ro.observe(n));
 // --- pintar ---
 const paintSlot=k=>{const e=slotEl(k),[id,t]=k.split('|'),ok=D.good.has(k),bad=D.bad.has(k);e.className=`slot ${t==='s'?'sal':''} ${ok?'good':''} ${bad?'bad':''} ${filled(k)?'full':''} ${D.aim===k?'aim':''} ${D.sel&&D.sel.k===t&&!ok?'can':''}`;
  if(D.edit===k)return;
  let h;if(drag)h=D.at[k]?`<span class="pz" data-pl>${gLab(D.at[k],t)}</span>`:'';else{const v=D.txt[k];h=v&&filled(k)?(ok?gLab(id,t):`${v[0].trim()?`<code class="cd">${esc(v[0])}</code> `:''}${esc(v[1])}`):''}
  const own=!drag&&bad&&filled(k)&&!D.bad.get(k).own;
  e.innerHTML=`<button type="button" class="sb" aria-label="${KN[t]}${h?'':', vacía'}">${h||`<span class="ph">${KN[t]}</span>`}</button>${bad?`<p class="gsol">${gLab(id,t)}</p>${own?'<button type="button" class="link gown">Mi respuesta valía</button>':''}`:''}`;
  $('.sb',e).addEventListener('click',()=>slotClick(k));if(drag&&D.at[k]&&!D.checked)$('.sb',e).addEventListener('pointerdown',ev=>grab(ev,D.at[k],t,k));
  const o=$('.gown',e);if(o)o.addEventListener('click',()=>{const r=D.bad.get(k),v=D.txt[k];r.fail.forEach(([p,prev],i)=>own1(id,p,prev,p==='cod'||p[1]==='c'?v[0]:v[1]));D.bad.delete(k);D.good.add(k);paint()})};
 const own1=(id,p,prev,a)=>own({q:mk(`dg:${id}:${p}`),prev,a,hint:false});
 const tray=()=>{const T=$('#tray'),n=keys.filter(filled).length;$('#gc').textContent=D.checked?`${D.good.size}/${keys.length}`:`${n}/${keys.length}`;$('#gb').style.width=(D.checked?D.good.size:n)/keys.length*100+'%';
  if(D.checked){const all=D.good.size===keys.length;T.className='tray done';T.innerHTML=`<p class="v" role="status">${all?'Diagrama completo':`${D.good.size} de ${keys.length} cajas bien`}</p><div class="gbt">${all?'':'<button class="cta" data-fix>Corregir los fallos</button>'}<button class="${all?'cta':'ghost'}" data-new>Empezar de nuevo</button><button class="ghost" data-alt>${drag?'Probar escribiendo':'Probar arrastrando'}</button></div>`;
   on('[data-new]',()=>graph(z,mode,back));on('[data-alt]',()=>graph(z,drag?'write':'drag',back));
   on('[data-fix]',()=>{D.bad.forEach((_,k)=>{delete D.at[k];delete D.txt[k]});D.bad.clear();D.checked=false;paint();if(!drag){const k=keys.find(x=>!D.good.has(x));edit(k)}});return}
  T.className='tray';
  const chk=`<button class="cta" data-ck ${n?'':'disabled'}>Comprobar</button>`;
  if(!drag){T.innerHTML=chk;on('[data-ck]',check);return}
  const used=t=>{const u=Object.entries(D.at).filter(([k])=>k.endsWith('|'+t)).map(x=>x[1]);return order[t].filter(p=>!u.includes(p.id))},old=$$('.plist',T).map(x=>x.scrollLeft);
  T.innerHTML=['c','s'].map(t=>{const L=used(t);return`<section class="${D.tab===t?'act1':''}"><button type="button" class="ttab" data-tb="${t}" aria-pressed="${D.tab===t}">${KN[t]}s <small>${L.length}</small></button><div class="plist">${L.map(p=>`<button type="button" class="piece ${D.sel&&D.sel.k===t&&D.sel.id===p.id?'sel':''}" data-p="${p.id}" data-k="${t}" aria-pressed="${!!(D.sel&&D.sel.k===t&&D.sel.id===p.id)}">${gLab(p.id,t)}</button>`).join('')||'<p class="note">Todas colocadas.</p>'}</div></section>`}).join('')+chk;
  $$('.plist',T).forEach((x,i)=>x.scrollLeft=old[i]||0);
  on('[data-tb]',d=>{D.tab=d.tb;tray()});on('[data-ck]',check);
  $$('.piece',T).forEach(b=>{b.addEventListener('pointerdown',ev=>grab(ev,b.dataset.p,b.dataset.k,null));b.addEventListener('click',()=>{if(D.skip)return;const id=b.dataset.p,k=b.dataset.k;if(D.aim&&D.aim.endsWith('|'+k))return place(id,D.aim);D.sel=D.sel&&D.sel.id===id&&D.sel.k===k?null:{id,k};D.aim=null;paint()})})};
 const paint=()=>{keys.forEach(paintSlot);tray();lines()};
 // --- colocar ---
 const place=(id,k,from)=>{const t=k.split('|')[1];if(D.good.has(k)||D.checked)return;const prev=D.at[k];if(from)delete D.at[from];if(from&&prev&&from!==k)D.at[from]=prev;D.at[k]=id;D.sel=D.aim=null;
  if(!order[t].some(p=>!Object.entries(D.at).some(([q,x])=>q.endsWith('|'+t)&&x===p.id)))D.tab=t==='c'?'s':'c';paint()};
 const slotClick=k=>{if(D.skip||D.checked||D.good.has(k))return;if(!drag)return edit(k);const t=k.split('|')[1];
  if(D.sel&&D.sel.k===t)return place(D.sel.id,k);
  if(D.sel){D.sel=null;D.aim=k;D.tab=t}
  else if(D.at[k]){D.sel={id:D.at[k],k:t};delete D.at[k];D.tab=t}
  else{D.aim=D.aim===k?null:k;D.tab=t}paint()};
 // --- arrastrar con ratón o dedo ---
 let mv=null;
 const grab=(ev,id,k,from)=>{if(ev.button||D.checked||(from&&D.good.has(from)))return;D.skip=false;if(from&&ev.pointerType!=='mouse')return;mv={id,k,from,x:ev.clientX,y:ev.clientY,cx:ev.clientX,cy:ev.clientY,pid:ev.pointerId,el:ev.currentTarget,on:false};if(ev.pointerType==='mouse')ev.preventDefault()};
 const target=()=>{const e=document.elementFromPoint(mv.cx,mv.cy),s=e&&e.closest&&e.closest('.slot');if(s&&s.dataset.s.endsWith('|'+mv.k)&&!D.good.has(s.dataset.s))return s;
  const n=e&&e.closest&&e.closest('.node'),q=n&&$(`[data-s="${n.dataset.n}|${mv.k}"]`,n);return q&&!D.good.has(q.dataset.s)?q:null};// soltar en cualquier parte de la caja vale
 const step=()=>{if(!mv||!mv.on)return;const T=$('#tray').getBoundingClientRect(),bot=T.top>innerHeight*.4&&T.width>innerWidth*.7?T.top:innerHeight;const v=mv.cy<80?-(80-mv.cy)/6:mv.cy>bot-60&&mv.cy<bot?(mv.cy-bot+60)/5:0;if(v)scrollBy(0,v);const t=target();if(t!==mv.t){mv.t&&mv.t.classList.remove('over');t&&t.classList.add('over');mv.t=t}mv.raf=requestAnimationFrame(step)};
 const move=ev=>{if(!mv||ev.pointerId!==mv.pid)return;mv.cx=ev.clientX;mv.cy=ev.clientY;if(!mv.on){const dx=Math.abs(mv.cx-mv.x),dy=Math.abs(mv.cy-mv.y);if(Math.hypot(dx,dy)<7)return;
   // con el dedo, el movimiento a lo largo de la lista la desplaza; el transversal saca la pieza
   if(ev.pointerType==='touch'&&(innerWidth<960?dx>dy:dy>dx))return;mv.on=true;D.sel=D.aim=null;$$('.slot',gr).forEach(s=>s.classList.toggle('can',s.dataset.s.endsWith('|'+mv.k)&&!D.good.has(s.dataset.s)));
   const g0=document.createElement('div');g0.className='ghostp';g0.innerHTML=gLab(mv.id,mv.k);document.body.append(g0);mv.g=g0;mv.el.classList.add('lift');step()}
  mv.g.style.transform=`translate(${mv.cx}px,${mv.cy}px) translate(-50%,-110%)`};
 const drop=(ev,cancel)=>{if(!mv||ev.pointerId!==mv.pid)return;const m=mv;if(m.on){const t=cancel?null:target();cancelAnimationFrame(m.raf);m.g.remove();D.skip=true;setTimeout(()=>D.skip=false,60);mv=null;if(t)place(m.id,t.dataset.s,m.from);else{if(!cancel&&m.from)delete D.at[m.from];paint()}}else mv=null};
 const up=e=>drop(e),can=e=>drop(e,true);
 document.addEventListener('pointermove',move);document.addEventListener('pointerup',up);document.addEventListener('pointercancel',can);
 D.stop=()=>{ro.disconnect();document.removeEventListener('pointermove',move);document.removeEventListener('pointerup',up);document.removeEventListener('pointercancel',can);if(mv&&mv.g)mv.g.remove();G=null};
 // --- escribir dentro de la caja ---
 const keep=()=>{if(!D.edit)return;const e=slotEl(D.edit),i=$$('input',e);if(i.length)D.txt[D.edit]=[i[0].value,i[1].value]};
 const close=()=>{if(!D.edit)return;keep();const k=D.edit;D.edit=null;paintSlot(k);tray();lines()};
 const edit=k=>{if(D.edit===k)return;close();D.edit=k;const e=slotEl(k),t=k.split('|')[1],v=D.txt[k]||['',''];e.classList.add('ed');
  e.innerHTML=`<input class="gcod" placeholder="Código" aria-label="Código ${t==='c'?'de la cuenta':'del saldo o agregado'}" autocapitalize="off" autocorrect="off" spellcheck="false" autocomplete="off" enterkeyhint="next"><input class="gnom" placeholder="${t==='c'?'Nombre de la cuenta':'Nombre del saldo'}" aria-label="Nombre ${t==='c'?'de la cuenta':'del saldo o agregado'}" autocapitalize="off" autocorrect="off" spellcheck="false" autocomplete="off" enterkeyhint="next">`;
  const[a,b]=$$('input',e);a.value=v[0];b.value=v[1];a.focus();
  a.addEventListener('keydown',ev=>{if(ev.key==='Enter'){ev.preventDefault();b.focus()}});
  b.addEventListener('keydown',ev=>{if(ev.key==='Enter'){ev.preventDefault();keep();const i=keys.indexOf(k),n=[...keys.slice(i+1),...keys.slice(0,i)].find(x=>!D.good.has(x)&&!filled(x));n?edit(n):(close(),$('[data-ck]').focus())}});
  [a,b].forEach(x=>{x.addEventListener('input',()=>{keep();const n=keys.filter(filled).length;$('#gc').textContent=`${n}/${keys.length}`;$('#gb').style.width=n/keys.length*100+'%';$('[data-ck]').disabled=!n});x.addEventListener('focusout',ev=>{if(!e.contains(ev.relatedTarget))setTimeout(()=>{if(G===D&&gr.isConnected&&D.edit===k&&!e.contains(document.activeElement)&&document.hasFocus())close()},0)})});lines()};
 // --- comprobar ---
 const check=()=>{close();D.sel=D.aim=null;const n=keys.filter(filled).length,first=!D.graded;D.graded=true;D.checked=true;
  keys.filter(k=>!D.good.has(k)).forEach(k=>{const[id,t]=k.split('|'),f=filled(k),note=(p,ok,o)=>first&&(f||n>=keys.length/2)?grade(`dg:${id}:${p}`,ok,o):null;
   if(drag){const ok=f&&gSame(D.at[k],id,t);if(t==='c'||CT[id].s.length)note(t==='c'?'nom':'sn',ok,{hint:true});ok?D.good.add(k):D.bad.set(k,{})}
   else{const v=D.txt[k]||['',''],r=f?gCheck(id,t,v[0],v[1]):{c:false,n:false,p:t==='c'?['cod','nom']:['sc','sn']},fail=[];[[r.p[0],r.c],[r.p[1],r.n]].forEach(([p,ok],i,A)=>{if(i&&p===A[0][0])return;const prev=note(p,ok);if(!ok)fail.push([p,prev])});r.c&&r.n?D.good.add(k):D.bad.set(k,{fail,own:!first})}});
  store.save();paint();const b=$('.slot.bad',gr);(b||gr).scrollIntoView({block:'center',behavior:matchMedia('(prefers-reduced-motion:reduce)').matches?'auto':'smooth'})};
 on('[data-x]',()=>{if(keys.some(filled)&&!D.checked&&!confirm('Perderás lo que has colocado. ¿Salir?'))return;D.stop();back()});
 paint()}
