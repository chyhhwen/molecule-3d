/* 計算核心：不碰畫面，index.html 和 test.html 共用。
   原子 {e 元素, x, y, q 電荷}；鍵 {a, b, o 鍵級, s 立體記號}
   s 沿用 SDF 檔的代碼：1 楔形（朝向觀看者）、6 虛線（遠離觀看者），窄端固定是 a。
   平面座標的 y 向上，z 朝向觀看者。 */

/* ========== 1. 元素資料 ==========
   r 共價半徑 Å、vdw 凡得瓦半徑 Å、ve 價電子數、val 允許的價數 */
const EL = {
  H:{r:.31,vdw:1.2,m:1.008,ve:1,val:[1],c:0xffffff}, B:{r:.84,vdw:1.92,m:10.81,ve:3,val:[3],c:0xf0a890},
  C:{r:.76,vdw:1.7,m:12.011,ve:4,val:[4],c:0x3b4348}, N:{r:.71,vdw:1.55,m:14.007,ve:5,val:[3],c:0x2b50e0},
  O:{r:.66,vdw:1.52,m:15.999,ve:6,val:[2],c:0xe02418}, F:{r:.57,vdw:1.47,m:18.998,ve:7,val:[1],c:0x58c93c},
  Si:{r:1.11,vdw:2.1,m:28.085,ve:4,val:[4],c:0xc9a878}, P:{r:1.07,vdw:1.8,m:30.974,ve:5,val:[3,5],c:0xf08010},
  S:{r:1.05,vdw:1.8,m:32.06,ve:6,val:[2,4,6],c:0xe8c81c}, Cl:{r:1.02,vdw:1.75,m:35.45,ve:7,val:[1],c:0x1fae2a},
  Br:{r:1.2,vdw:1.85,m:79.904,ve:7,val:[1],c:0x9c2f22}, I:{r:1.39,vdw:1.98,m:126.904,ve:7,val:[1],c:0x7a1fa0}
};
const UNKNOWN = {r:1.4,vdw:2,m:NaN,ve:0,val:[0],c:0x8a8f94};
const el = s => EL[s] || UNKNOWN;
const MAX_HEAVY = 60;
// 用共價半徑相加會差太多的鍵，直接給實驗鍵長 Å；key 是依字母排的兩個元素加鍵級
const LEN = {CH1:1.09, HO1:.96, HN1:1.01, HS1:1.34, HP1:1.42, HSi1:1.48, BH1:1.19, HH1:.74, FH1:.92, ClH1:1.27, BrH1:1.41, HI1:1.61,
  FF1:1.41, ClCl1:1.99, BrBr1:2.28, II1:2.67, OO1:1.47, OO2:1.21, SS1:2.05, OS1:1.58, OS2:1.43, OP1:1.6, OP2:1.48, OSi1:1.63,
  FS1:1.56, FP1:1.56, FSi1:1.56, BF1:1.31, BO1:1.37};

/* ========== 2. 分子圖：價數與隱含氫 ========== */
function allowed(e, q){           // 帶電時可接的價數
  const d = el(e);
  if (e==='H') return [q ? 0 : 1];
  if (e==='C' || e==='Si') return [4 - Math.abs(q)];
  if (e==='B') return [3 - q];
  return d.val.map(v => v + q).filter(v => v >= 0);
}
function valence(mol){
  const sum = mol.atoms.map(() => 0);
  mol.bonds.forEach(b => { sum[b.a] += b.o; sum[b.b] += b.o; });
  return mol.atoms.map((a, i) => {
    const v = allowed(a.e, a.q||0).find(v => v >= sum[i]);
    return {sum:sum[i], h: v===undefined ? 0 : v - sum[i], bad: !!EL[a.e] && v===undefined};
  });
}
function withH(mol){              // 補上氫，得到完整原子表
  const val = valence(mol), atoms = mol.atoms.map(a => ({...a, parent:-1})), bonds = mol.bonds.map(b => ({...b}));
  val.forEach((v, i) => { for (let k=0; k<v.h; k++){ bonds.push({a:i, b:atoms.length, o:1}); atoms.push({e:'H', x:mol.atoms[i].x, y:mol.atoms[i].y, q:0, parent:i}); } });
  return {atoms, bonds};
}
function pieces(mol){
  const id = mol.atoms.map((_, i) => i), root = i => id[i]===i ? i : (id[i] = root(id[i]));
  mol.bonds.forEach(b => id[root(b.a)] = root(b.b));
  return new Set(id.map((_, i) => root(i))).size;
}
function summary(full){
  const n = {}; let m = 0, q = 0;
  full.atoms.forEach(a => { n[a.e] = (n[a.e]||0) + 1; m += el(a.e).m; q += a.q||0; });
  const keys = Object.keys(n).sort(), order = n.C ? ['C', ...(n.H?['H']:[]), ...keys.filter(k => k!=='C' && k!=='H')] : keys;
  return {parts:order.map(k => [k, n[k]]), mass:m, q};
}

/* ========== 3. 分子分析：鄰接、環、混成 ========== */
function rng(seed){ return () => { seed = seed + 0x6D2B79F5 | 0; let t = Math.imul(seed ^ seed>>>15, 1|seed); t = t + Math.imul(t ^ t>>>7, 61|t) ^ t; return ((t ^ t>>>14)>>>0) / 4294967296; }; }

function findRings(nb, bonds){    // 每條鍵的最小環（到 8 員）
  const out = new Map();
  bonds.forEach(({a, b}) => {
    const prev = new Map([[a, -1]]), dep = {[a]:0}; let queue = [a], hit = false;
    while (queue.length && !hit){ const next = [];
      for (const u of queue) for (const v of nb[u]) {
        if (u===a && v===b || prev.has(v) || dep[u] >= 7) continue;
        prev.set(v, u); dep[v] = dep[u] + 1; next.push(v); if (v===b) hit = true;
      }
      queue = next; }
    if (!hit) return;
    const r = []; for (let u=b; u!==-1; u=prev.get(u)) r.push(u);
    out.set([...r].sort((x, y) => x-y).join(), r);
  });
  return [...out.values()];
}

function analyse(full){           // st＝鄰居數＋孤對電子數；arom、sameFlat 記成對原子的 key
  const {atoms, bonds} = full, N = atoms.length, nb = atoms.map(() => []), ord = new Map(), key = (i, j) => i<j ? i*N+j : j*N+i;
  bonds.forEach(b => { nb[b.a].push(b.b); nb[b.b].push(b.a); ord.set(key(b.a, b.b), b.o); });
  const O = (i, j) => ord.get(key(i, j)), rings = findRings(nb, bonds);
  const hasDouble = i => nb[i].some(j => O(i, j) > 1);
  const info = atoms.map((a, i) => {
    const s = nb[i].reduce((t, j) => t + O(i, j), 0), lp = Math.max(0, Math.floor((el(a.e).ve - (a.q||0) - s) / 2));
    let st = nb[i].length + lp;
    // 旁邊有雙鍵的 N（醯胺、苯胺、吡咯）因共振而攤平
    if (a.e==='N' && st===4 && lp===1 && nb[i].some(j => 'CN'.includes(atoms[j].e) && hasDouble(j) && nb[j].length===3)) st = 3;
    return {lp, st};
  });
  const flatRing = r => r.length>=5 && r.length<=6 && r.every(i => info[i].st===3 || 'OSN'.includes(atoms[i].e) && info[i].lp>0) &&
    r.filter(i => nb[i].some(j => r.includes(j) && O(i, j)===2)).length >= 4;
  const flats = rings.filter(flatRing), inFlat = new Set(flats.flat());
  const arom = new Set(), sameFlat = new Set();
  flats.forEach(r => {
    r.forEach((i, x) => r.forEach((j, y) => { if (x<y) sameFlat.add(key(i, j)); }));
    if (r.length===6 && r.every(i => nb[i].some(j => O(i, j)===2 && inFlat.has(j)))) r.forEach((i, x) => arom.add(key(i, r[(x+1)%6])));
  });
  const small = new Map();        // 中心原子 -> 含它的小環
  rings.forEach(r => r.forEach(i => small.set(i, [...(small.get(i)||[]), r])));
  return {N, nb, key, O, rings, info, inFlat, arom, sameFlat, small};
}

/* ========== 4. 立體中心與楔形鍵 ========== */
const minus = (a, b) => a.map((v, i) => v - b[i]);
const cross = (a, b) => [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]];
const dot = (a, b) => a[0]*b[0] + a[1]*b[1] + a[2]*b[2];
const unit = v => { const l = Math.hypot(...v)||1; return v.map(x => x/l); };
const handed = (c, i, j, k) => dot(minus(i, c), cross(minus(j, c), minus(k, c)));   // 正負號就是左右手

/* 讀法依 IUPAC 2006 立體圖示建議（https://iupac.qmul.ac.uk/drawing/stereo.html 的 ST-1.2、ST-1.3）。
   n 是畫出來的鄰居（3 或 4 個），side＝handed(c, n0, n1, n2) 的正負；兩種讀法都說得通時不猜，side 為 0。 */
function readWedges(mol, inRing = () => false){
  const out = [], RAD = Math.PI/180;
  mol.atoms.forEach((c, i) => {
    const arms = mol.bonds.filter(b => b.a===i || b.b===i).map(b => { const j = b.a===i ? b.b : b.a, A = mol.atoms[j], d = Math.hypot(A.x-c.x, A.y-c.y) || 1;
      return {j, v:[(A.x-c.x)/d, (A.y-c.y)/d, b.a===i && b.s ? (b.s===1 ? 1 : -1) : 0]}; });
    const marked = arms.filter(a => a.v[2]); if (!marked.length || arms.length<3 || arms.length>4) return;
    if (arms.length===3 && marked.length===1){ // 沒畫的氫在紙的另一面，所以看三個鍵的環繞方向
      const [s] = marked, turn = a => (Math.atan2(a.v[1], a.v[0]) - Math.atan2(s.v[1], s.v[0]) + 4*Math.PI) % (2*Math.PI);
      const [p, q] = arms.filter(a => a!==s).sort((a, b) => turn(a) - turn(b)), gap = turn(q) - turn(p);
      // gap 是另外兩鍵在楔形鍵對面的夾角：小於 180° 正常；接近 180° 是 T 形；大於 180° 是楔形鍵被夾在小角裡，只有橋環的橋可以這樣畫
      out.push({c:i, n:[s.j, p.j, q.j], side: gap<8*RAD ? 0 : gap<=170*RAD ? s.v[2] : gap>=190*RAD && inRing(i, s.j) ? -s.v[2] : 0}); return;
    }
    const base = arms[3] ? arms[3].v : [0, 0, 0], V = handed(base, arms[0].v, arms[1].v, arms[2].v);
    out.push({c:i, n:arms.map(a => a.j), side: Math.abs(V) < (marked.length>1 ? .5 : .15) ? 0 : Math.sign(V)});
  });
  return out;
}

function centres(mol){            // want：所有立體中心；marks：* 沒有指定方向、? 畫法有歧義；read：讀得出來的左右手
  const full = withH(mol), A = analyse(full), {nb, info, rings, small, O, key, arom} = A, E = i => full.atoms[i].e;
  let cls = full.atoms.map(a => a.e + (a.q||0)), n = 0;
  for (;;){ // 用鄰居反覆細分，直到類別不再變多；同一類代表接的東西完全相同
    const raw = cls.map((c, i) => c + '|' + nb[i].map(j => (arom.has(key(i, j)) ? 'a' : O(i, j)) + ':' + cls[j]).sort()), ids = [...new Set(raw)];
    cls = raw.map(r => ids.indexOf(r)); if (ids.length===n) break; n = ids.length;
  }
  // 磷、硫上的 =O、-OH、-O⁻ 會互換，視為相同；NH 會快速翻轉，不算立體中心
  const kinds = i => nb[i].map(j => 'PS'.includes(E(i)) && E(j)==='O' && nb[j].every(k => k===i || E(k)==='H') ? 'O' : cls[j]);
  const tetra = i => info[i].st===4 && (nb[i].length===4 ? E(i)!=='N' || nb[i].every(j => E(j)!=='H') : nb[i].length===3 && 'PS'.includes(E(i)));
  const want = new Set(full.atoms.map((_, i) => i).filter(i => tetra(i) && new Set(kinds(i)).size===nb[i].length));
  const ringPair = i => { // 環上的順反：環的兩邊相同、另外兩個取代基不同；橋環的方向被形狀鎖死，不算
    const k = kinds(i), rs = small.get(i) || []; if (!tetra(i) || k.length!==4 || new Set(k).size!==3) return false;
    return nb[i].filter((_, m) => k.indexOf(k[m])!==k.lastIndexOf(k[m])).every(j => rs.some(r => r.includes(j))) &&
      !rs.some((r, m) => rs.slice(m+1).some(t => r.filter(x => t.includes(x)).length>2)); };
  rings.forEach(r => { const pair = r.filter(ringPair); if (pair.length>1) pair.forEach(i => want.add(i)); });
  const read = readWedges(mol, (i, j) => (small.get(i)||[]).some(r => r.includes(j))).filter(r => info[r.c].st===4), marks = new Map();
  want.forEach(i => { if (!read.some(r => r.c===i)) marks.set(i, '*'); });
  read.forEach(r => { if (!r.side) marks.set(r.c, '?'); });
  return {full, A, marks, want, read:read.filter(r => r.side)};
}

/* ========== 5. 由結構式估算立體形狀 ==========
   VSEPR 決定鍵角，再把鍵長、鍵角、平面性、左右手、空間排斥寫成能量，用 FIRE 法求低點。
   這是幾何估算，不是量子化學計算。 */
function terms(full, A){
  const {atoms, bonds} = full, {N, nb, key, O, rings, info, inFlat, arom, sameFlat, small} = A, flat = atoms;
  const len = (i, j) => {
    const k = key(i, j), o = O(i, j), p = [atoms[i].e, atoms[j].e].sort().join('');
    if (arom.has(k)) return el(atoms[i].e).r + el(atoms[j].e).r - (p==='CC' ? .125 : .13);
    if (LEN[p+o]) return LEN[p+o]; if (o===2 && p==='CO' && info[i].st + info[j].st <= 5) return 1.16;
    let d = el(atoms[i].e).r + el(atoms[j].e).r - (o===2 ? .19 : o===3 ? .32 : 0);
    if (o===1 && info[i].st<=3 && info[j].st<=3 && atoms[i].e!=='H' && atoms[j].e!=='H') d -= .06;
    return d;
  };
  const baseAngle = (c, i, j) => {
    const {lp, st} = info[c], e = atoms[c].e, hh = atoms[i].e==='H' && atoms[j].e==='H', heavy = ['S','P'].includes(e);
    if (st<=2) return 180;
    if (st===3) return lp ? 118 : 120;
    if (lp===2) return heavy ? (hh ? 92 : 99) : hh ? 104.5 : 110;
    if (lp===1) return heavy ? (hh ? 93.5 : 100) : hh ? 107 : 110;
    return 109.47;
  };
  const ringAngle = (r, c) => r.length===3 ? 60 : r.length===4 ? 89 : r.length===5 ? (inFlat.has(c) ? 108 : 104.5) : 0;
  const angle = (c, i, j) => {
    const rs = small.get(c) || [], own = rs.filter(r => r.includes(i) && r.includes(j) && r.length<6).sort((a, b) => a.length-b.length)[0];
    if (own) return ringAngle(own, c);
    const near = rs.filter(r => r.length<6);
    if (info[c].st===3 && near.length===1) return (360 - ringAngle(near[0], c)) / 2;
    if (info[c].st===4 && near.length && near[0].length<5) return near[0].length===3 ? 117 : 114;
    return baseAngle(c, i, j);
  };

  const spr = [], vol = [], rep = [], lin = [], close = new Set();
  bonds.forEach(b => { spr.push([b.a, b.b, len(b.a, b.b), 100]); close.add(key(b.a, b.b)); });
  let rough = false;
  for (let c=0; c<N; c++) for (let x=0; x<nb[c].length; x++) for (let y=x+1; y<nb[c].length; y++){
    const i = nb[c][x], j = nb[c][y], k = key(i, j), p = len(c, i), q = len(c, j);
    if (close.has(k)) continue; close.add(k);
    if (info[c].st > 4){ rep.push([i, j, p+q, .5]); if (info[c].lp) rough = true; continue; }
    const t = angle(c, i, j) * Math.PI/180; spr.push([i, j, Math.sqrt(p*p + q*q - 2*p*q*Math.cos(t)), 45]);
  }
  for (let c=0; c<N; c++) if (info[c].st===2 && nb[c].length===2){ // 直線形；累積雙鍵兩端互相錯開
    const [i, j] = nb[c], p = len(c, i), q = len(c, j); lin.push([c, i, j, q/(p+q), 60]);
    if (O(c, i)===2 && O(c, j)===2) for (const x of nb[i]) if (x!==c) for (const y of nb[j]) if (y!==c) rep.push([x, y, 7, .8]);
  }
  for (let c=0; c<N; c++) if (info[c].st===3 && nb[c].length===3) vol.push([c, ...nb[c], 12]);
  // 左右手只在方向不對時施力；四個鄰居都有時四組都限制，否則會有一個卡在另外三個中間
  const hand = (c, n, side) => (n.length<4 ? [[0, 1, 2, 1]] : [[0, 1, 2, 1], [0, 1, 3, -1], [0, 2, 3, 1], [1, 2, 3, -1]])
    .map(([x, y, z, sg]) => [c, n[x], n[y], n[z], 12, sg*side, .3*len(c, n[x])*len(c, n[y])*len(c, n[z])]);
  bonds.forEach(({a, b, o}) => {
    const k = key(a, b), sa = info[a].st, sb = info[b].st;
    const amide = o===1 && [[a, b], [b, a]].some(([n, c]) => atoms[n].e==='N' && info[n].st===3 && nb[c].some(j => atoms[j].e==='O' && O(c, j)===2));
    const K = sa<3 || sb<3 ? 0 : o===2 && sa===3 && sb===3 || sameFlat.has(k) ? 12 : amide ? 8 : o===1 && sa===3 && sb===3 ? .6 : 0;
    if (K) for (const i of nb[a]) if (i!==b) for (const j of nb[b]) if (j!==a && j!==i) vol.push([a, i, b, j, K]);
    // 順反異構：依畫面上在雙鍵的同側或異側
    if (o===2 && sa===3 && sb===3 && !rings.some(r => r.includes(a) && r.includes(b))) {
      const A = flat[a], B = flat[b], side = i => (B.x-A.x)*(flat[i].y-A.y) - (B.y-A.y)*(flat[i].x-A.x);
      for (const i of nb[a]) if (i!==b && atoms[i].e!=='H') for (const j of nb[b]) if (j!==a && atoms[j].e!=='H') {
        const s = side(i), u = side(j); if (Math.abs(s)<.15 || Math.abs(u)<.15) continue;
        const p = len(a, i), q = len(b, j), D = len(a, b), sg = s*u>0 ? 1 : -1;
        spr.push([i, j, Math.hypot(D + (p+q)/2, (sg>0 ? p-q : p+q) * .866), 12]); close.add(key(i, j));
      }
    }
  });
  for (let i=0; i<N; i++) for (let j=i+1; j<N; j++){ const k = key(i, j);
    if (!close.has(k) && !sameFlat.has(k)) rep.push([i, j, (el(atoms[i].e).vdw + el(atoms[j].e).vdw) * 1.1, .8]); }
  return {spr, vol, rep, lin, hand, rough};
}

function minimise(p, T, steps){
  const n = p.length, g = new Float64Array(n), v = new Float64Array(n); let dt = .02, alpha = .1, good = 0, E = 0;
  for (let s=0; s<steps; s++){
    g.fill(0); E = 0;
    const pull = (i, j, d0, k, only) => {
      i*=3; j*=3; const x=p[i]-p[j], y=p[i+1]-p[j+1], z=p[i+2]-p[j+2], d=Math.sqrt(x*x+y*y+z*z)||1e-6;
      if (only && d>=d0) return; const e=d-d0, f=2*k*e/d; E += k*e*e;
      g[i]+=f*x; g[i+1]+=f*y; g[i+2]+=f*z; g[j]-=f*x; g[j+1]-=f*y; g[j+2]-=f*z; };
    for (const t of T.spr) pull(t[0], t[1], t[2], t[3], false);
    for (const t of T.rep) pull(t[0], t[1], t[2], t[3], true);
    for (const [c, i, j, w, K] of T.lin) for (let m=0; m<3; m++){
      const e = p[c*3+m] - w*p[i*3+m] - (1-w)*p[j*3+m], f = 2*K*e; E += K*e*e; g[c*3+m] += f; g[i*3+m] -= w*f; g[j*3+m] -= (1-w)*f; }
    for (const [c0, i0, j0, k0, K, side, least] of T.vol){
      const c=c0*3, i=i0*3, j=j0*3, k=k0*3;
      const ax=p[i]-p[c], ay=p[i+1]-p[c+1], az=p[i+2]-p[c+2], bx=p[j]-p[c], by=p[j+1]-p[c+1], bz=p[j+2]-p[c+2], cx=p[k]-p[c], cy=p[k+1]-p[c+1], cz=p[k+2]-p[c+2];
      const A=[by*cz-bz*cy, bz*cx-bx*cz, bx*cy-by*cx], B=[cy*az-cz*ay, cz*ax-cx*az, cx*ay-cy*ax], C=[ay*bz-az*by, az*bx-ax*bz, ax*by-ay*bx];
      const V=ax*A[0]+ay*A[1]+az*A[2], e = !side ? V : side*V<least ? V-side*least : 0, f=2*K*e; E += K*e*e;
      for (let m=0; m<3; m++){ g[i+m]+=f*A[m]; g[j+m]+=f*B[m]; g[k+m]+=f*C[m]; g[c+m]-=f*(A[m]+B[m]+C[m]); }
    }
    let P=0, vv=0, gg=0; for (let i=0; i<n; i++){ P-=g[i]*v[i]; vv+=v[i]*v[i]; gg+=g[i]*g[i]; }
    if (gg < 1e-7) break;
    if (P>0){ const m=alpha*Math.sqrt(vv/gg); for (let i=0; i<n; i++) v[i]=(1-alpha)*v[i]-m*g[i]; if (++good>5){ dt=Math.min(dt*1.1, .07); alpha*=.99; } }
    else { v.fill(0); dt*=.5; alpha=.1; good=0; }
    for (let i=0; i<n; i++){ v[i]-=dt*g[i]; const d=Math.max(-.15, Math.min(.15, dt*v[i])); p[i]+=d; }
  }
  return E;
}

function build3D(mol, C = centres(mol)){
  const full = C.full, flat = full.atoms, N = flat.length, drawn = mol.atoms.length, {nb, info} = C.A, T = terms(full, C.A);
  const ls = mol.bonds.map(b => Math.hypot(flat[b.a].x-flat[b.b].x, flat[b.a].y-flat[b.b].y)).sort((a, b) => a-b), scale = 1.45 / (ls[ls.length>>1] || 1);
  const within = m => t => t.slice(0, m).every(i => i<drawn), bone = {spr:T.spr.filter(within(2)), rep:T.rep.filter(within(2)), lin:T.lin.filter(within(3))};
  const given = C.read.flatMap(r => T.hand(r.c, r.n, r.side)), loose = mol.atoms.map((_, i) => i).filter(i => info[i].st===4 && nb[i].length===4 && nb[i].every(j => j<drawn) && !C.read.some(r => r.c===i));
  const tries = N<60 ? 10 : N<110 ? 6 : 3, steps = N<30 ? 1200 : N<60 ? 800 : 500; let best = null;
  for (let t=0; t<tries || !best.good && t<tries*3; t++){
    const R = rng(t*7919 + N), p = new Float64Array(N*3), at = i => [p[i*3], p[i*3+1], p[i*3+2]];
    const shake = t<tries ? 1 : 4;   // 正常次數都排不好時才加大擾動，用來解開畫重疊的環
    mol.atoms.forEach((a, i) => p.set([a.x*scale + (R()-.5)*.25*shake, a.y*scale + (R()-.5)*.25*shake, (R()-.5)*1.4*shake], i*3));
    const vol = [...T.vol, ...given, ...loose.flatMap(c => T.hand(c, nb[c], handed(at(c), ...nb[c].map(at))<0 ? -1 : 1))];
    minimise(p.subarray(0, drawn*3), {...bone, vol:vol.filter(within(4))}, 600);   // 先排骨架，再補氫；一起排的話氫會卡在骨架裡
    flat.forEach((h, i) => { if (h.parent<0) return; const c = at(h.parent), arms = nb[h.parent].filter(j => j<i).map(j => unit(minus(at(j), c))); let to, low = Infinity;
      for (let k=0; k<90; k++){ const d = unit([R()-.5, R()-.5, R()-.5]), s = arms.reduce((v, a) => v + (dot(a, d)+.4)**2, 0); if (s<low){ low = s; to = d; } }
      p.set(to.map((v, m) => c[m]+v), i*3); });
    const E = minimise(p, {...T, vol}, steps), off = Math.max(0, ...full.bonds.map((b, m) => Math.abs(Math.hypot(...minus(at(b.a), at(b.b))) - T.spr[m][2])));
    const good = off<.1 && C.read.every(({c, n, side}) => side*handed(at(c), ...n.map(at)) > 0);
    if (!best || good>best.good || good===best.good && E<best.E) best = {E, off, good, p:flat.map((_, i) => at(i))};
  }
  const w = flat.map(() => 0); mol.bonds.forEach(b => { if (b.s) w[b.b] = b.s===1 ? 1 : -1; });   // 擺正視角時，楔形鍵那端要朝前
  return {atoms:flat.map((a, i) => ({e:a.e, q:a.q||0, p:best.p[i], f:[a.x*scale, a.y*scale, 0], w:w[i]})), bonds:full.bonds, rough:T.rough, good:best.good, off:best.off, energy:best.E};
}

// 只旋轉、不鏡射，所以左右手不變：先把最平的一面朝前，再盡量對齊結構式，楔形鍵朝向觀看者
function orient(atoms){
  const spin = ([w, x, y, z]) => atoms.forEach(a => { const u = [x, y, z], t = cross(u, a.p).map(v => 2*v), c = cross(u, t); a.p = a.p.map((v, m) => v + w*t[m] + c[m]); });
  const C = [0, 1, 2].map(i => [0, 1, 2].map(j => atoms.reduce((s, a) => s + a.p[i]*a.p[j], 0))), tr = C[0][0]+C[1][1]+C[2][2];
  let n = unit([.31, .47, .83]); for (let k=0; k<300; k++) n = unit(n.map((x, i) => tr*x - dot(C[i], n)));
  if (n[2]<0) n = n.map(x => -x); spin(unit([1+n[2], n[1], -n[0], 0]));
  // Horn 法：最佳旋轉是下面 4×4 矩陣最大特徵值的特徵向量，用反覆平方求
  const S = [0, 1, 2].map(i => [0, 1, 2].map(j => atoms.reduce((s, a) => s + a.p[i]*(j<2 ? a.f[j] : 1.5*(a.w||0)), 0))), [[a, b, c], [d, e, f], [g, h, k]] = S;
  const size = Math.hypot(...S.flat()); if (size<1e-6) return;
  let Q = [[a+e+k, f-h, g-c, b-d], [f-h, a-e-k, b+d, g+c], [g-c, b+d, e-a-k, f+h], [b-d, g+c, f+h, k-a-e]].map((r, i) => r.map((v, j) => v + (i===j ? 2*size : 0)));
  for (let t=0; t<14; t++){ const big = Math.max(...Q.flat().map(Math.abs)), L = Q.map(r => r.map(v => v/big)); Q = L.map(r => r.map((_, j) => r.reduce((s, v, m) => s + v*L[m][j], 0))); }
  spin(unit(Q.map(r => r[0] + .03*r[1] + .02*r[2] + .01*r[3])));
}

/* ========== 6. PubChem 查詢與 SDF 解析 ========== */
const API = 'https://pubchem.ncbi.nlm.nih.gov/rest/pug/compound/';
function parseSDF(text){
  const L = text.split(/\r?\n/), na = +L[3].slice(0, 3), nbd = +L[3].slice(3, 6), atoms = [], bonds = [];
  if (!na) throw new Error('SDF 格式不正確');
  for (let i=0; i<na; i++){ const s = L[4+i]; atoms.push({x:+s.slice(0, 10), y:+s.slice(10, 20), z:+s.slice(20, 30), e:s.slice(31, 34).trim(), q:0}); }
  for (let i=0; i<nbd; i++){ const s = L[4+na+i]; bonds.push({a:+s.slice(0, 3)-1, b:+s.slice(3, 6)-1, o:+s.slice(6, 9), s:{1:1, 6:6}[+s.slice(9, 12)] || 0}); }
  for (const s of L) if (s.startsWith('M  CHG')){ const f = s.slice(9).trim().split(/\s+/).map(Number); for (let i=0; i<f.length; i+=2) atoms[f[i]-1].q = f[i+1]; }
  return {atoms, bonds};
}
function stripH(m){               // 收掉一般的氫。有楔形鍵的中心要留著：少一根鍵，楔形鍵的讀法可能相反
  const keep = new Set(m.bonds.filter(b => b.s).map(b => b.a));
  const deg = m.atoms.map(() => 0); m.bonds.forEach(b => { deg[b.a]++; deg[b.b]++; });
  const drop = m.atoms.map(() => false);
  m.bonds.forEach(b => { for (const [h, o] of [[b.a, b.b], [b.b, b.a]]) if (m.atoms[h].e==='H' && deg[h]===1 && EL[m.atoms[o].e] && m.atoms[o].e!=='H' && !keep.has(o)) drop[h] = true; });
  const map = []; let n = 0; drop.forEach((d, i) => map[i] = d ? -1 : n++);
  return {atoms:m.atoms.filter((_, i) => !drop[i]).map(a => ({e:a.e, x:a.x, y:a.y, q:a.q})), bonds:m.bonds.filter(b => !drop[b.a] && !drop[b.b]).map(b => ({a:map[b.a], b:map[b.b], o:b.o, s:b.s})), from:map.flatMap((v, i) => v<0 ? [] : [i])};
}
async function get(path, missingOk){
  let r; try { r = await fetch(API + path, {signal:AbortSignal.timeout(30000)}); } catch { throw new Error('連不上 PubChem。請確認網路，畫結構和範例仍可使用。'); }
  if (r.status===404) { if (missingOk) return null; throw new Error('PubChem 查不到這個名稱。請用英文名稱或 CAS 編號。'); }
  if (!r.ok) throw new Error(r.status===503 ? 'PubChem 目前忙碌，請稍後再試。' : `PubChem 回應錯誤（${r.status}）。`);
  return r;
}
async function lookup(name){
  const j = await (await get(`name/${encodeURIComponent(name)}/property/Title,MolecularFormula,MolecularWeight/JSON`)).json();
  const list = j.PropertyTable.Properties, p = list[0];
  const [two, three] = await Promise.all([get(`cid/${p.CID}/SDF`), get(`cid/${p.CID}/SDF?record_type=3d`, true)]);
  return {title:p.Title || name, cid:p.CID, mw:p.MolecularWeight, more:list.length-1, flat:parseSDF(await two.text()), solid:three && parseSDF(await three.text())};
}

/* ========== 7. 範例分子（index.html 的範例選單和 test.html 共用） ========== */
const ring = n => { const r = .5/Math.sin(Math.PI/n); return Array.from({length:n}, (_, i) => { const t = Math.PI/2 + i*2*Math.PI/n; return {e:'C', x:r*Math.cos(t), y:r*Math.sin(t), q:0}; }); };
const ringBonds = (n, dbl) => Array.from({length:n}, (_, i) => ({a:i, b:(i+1)%n, o:dbl && i%2===0 ? 2 : 1, s:0}));
const M = (atoms, bonds) => ({atoms:atoms.map(([e, x, y, q]) => ({e, x, y, q:q||0})), bonds:bonds.map(([a, b, o, s]) => ({a, b, o, s:s||0}))});
const SAMPLES = (() => {
  const hex = ring(6).map(a => [a.e, a.x, a.y]), hexB = d => ringBonds(6, d).map(b => [b.a, b.b, b.o]), out = i => [hex[i][1]*2, hex[i][2]*2];
  return {
    '阿斯匹靈': M([...hex, ['C',0,2], ['O',-.87,2.5], ['O',.87,2.5], ['O',1.73,1], ['C',2.6,.5], ['O',2.6,-.5], ['C',3.46,1]],
      [...hexB(true), [0,6,1], [6,7,2], [6,8,1], [5,9,1], [9,10,1], [10,11,2], [10,12,1]]),
    'L-丙胺酸': M([['C',0,0], ['C',-.87,.5], ['C',.87,.5], ['N',0,-1], ['O',.87,1.5], ['O',1.73,0]], [[0,1,1], [0,2,1], [0,3,1,1], [2,4,2], [2,5,1]]),
    'β-D-葡萄糖': M([...hex.slice(0, 5), ['O', hex[5][1], hex[5][2]], ['O', ...out(4)], ['O', ...out(3)], ['O', ...out(2)], ['O', ...out(1)], ['C', ...out(0)], ['O', .87, 2.5]],
      [...hexB(false), [4,6,1,1], [3,7,1,6], [2,8,1,1], [1,9,1,6], [0,10,1,1], [10,11,1]]),
    '苯': {atoms:ring(6), bonds:ringBonds(6, true)},
    '環己烷': {atoms:ring(6), bonds:ringBonds(6)},
    '乙醇': M([['C',0,0], ['C',.87,.5], ['O',1.73,0]], [[0,1,1], [1,2,1]]),
    '水': M([['O',0,0]], []),
    '六氟化硫': M([['S',0,0], ...[0,1,2,3,4,5].map(i => ['F', Math.cos(i*Math.PI/3), Math.sin(i*Math.PI/3)])], [1,2,3,4,5,6].map(i => [0, i, 1]))
  };
})();
