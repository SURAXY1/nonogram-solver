import fs from"node:fs";
const F=fs;
let LC=0; // placement count of last L call, capped at 65
// L(n,clue,known): forced cells of one line, or null if impossible.
// known: -1 unknown, 0 empty, 1 filled. Prefix/suffix placement DP + count.
function L(n,c,k){
const m=c.length,A=(n+1)*(m+1),P=new Uint8Array(A),S=new Uint8Array(A),T=new Uint16Array(A),I=(i,j)=>i*(m+1)+j;
P[0]=1;T[0]=1;
for(let i=1;i<=n;i++){P[I(i,0)]=P[I(i-1,0)]&&k[i-1]!==1;T[I(i,0)]=P[I(i,0)]}
for(let j=1;j<=m;j++){const l=c[j-1];
for(let i=1;i<=n;i++){let v=0,t=0;
if(k[i-1]!==1&&P[I(i-1,j)]){v=1;t+=T[I(i-1,j)]}
if(i>=l){let o=1;for(let u=i-l;u<i;u++)if(k[u]===0){o=0;break}
if(o){const q=i-l===0?j===1:k[i-l-1]!==1&&P[I(i-l-1,j-1)];
if(q){v=1;t+=i-l===0?1:T[I(i-l-1,j-1)]}}}
P[I(i,j)]=v;T[I(i,j)]=t>65?65:t}}
if(!P[I(n,m)])return null;
LC=T[I(n,m)];
S[I(n,m)]=1;
for(let i=n-1;i>=0;i--)S[I(i,m)]=S[I(i+1,m)]&&k[i]!==1;
for(let j=m-1;j>=0;j--){const l=c[j];
for(let i=n-1;i>=0;i--){let v=0;
if(k[i]!==1&&S[I(i+1,j)])v=1;
if(i+l<=n){let o=1;for(let u=i;u<i+l;u++)if(k[u]===0){o=0;break}
if(o&&(i+l===n?j===m-1:k[i+l]!==1&&S[I(i+l+1,j+1)]))v=1}
S[I(i,j)]=v}}
const f=new Int8Array(n);
for(let p=0;p<n;p++){let a=0,b=0;
for(let j=0;j<=m;j++)if(k[p]!==1&&P[I(p,j)]&&S[I(p+1,j)]){a=1;break}
O:for(let j=0;j<m;j++){const l=c[j];
for(let s=Math.max(0,p-l+1);s<=Math.min(p,n-l);s++){let o=1;
for(let u=s;u<s+l;u++)if(k[u]===0){o=0;break}
if(!o||s>0&&k[s-1]===1||s+l<n&&k[s+l]===1)continue;
if((s===0?j===0:P[I(s-1,j)])&&(s+l===n?j===m-1:S[I(s+l+1,j+1)])){b=1;break O}}}
if(!a&&!b)return null;
f[p]=b&&!a?1:a&&!b?0:-1}
return f}
// E(n,clue,known,lim): up to lim full placements consistent with known.
function E(n,c,k,lim){
const m=c.length,out=[],cur=new Int8Array(n);
(function go(j,s){
if(out.length>=lim)return;
if(j===m){for(let t=s;t<n;t++)if(k[t]===1)return;out.push(cur.slice());return}
const l=c[j];
for(let t=s+(j>0?1:0);t+l<=n;t++){
let o=1;
for(let u=s;u<t;u++)if(k[u]===1){o=0;break}
if(o)for(let u=t;u<t+l;u++)if(k[u]===0){o=0;break}
if(!o)continue;
for(let u=t;u<t+l;u++)cur[u]=1;
go(j+1,t+l);
for(let u=t;u<t+l;u++)cur[u]=0;
if(out.length>=lim)return}
})(0,0);
return out}
// G: propagate lines to fixpoint from a seed set (null = all lines).
// RC/CC hold each line's placement count from its last solve.
const RC=new Int32Array(70),CC=new Int32Array(70);
function G(g,W,H,R,C,sd){
const q=[],Q=new Uint8Array(H+W),kn=new Int8Array(W>H?W:H);
const en=i=>{if(!Q[i]){Q[i]=1;q.push(i)}};
if(sd)for(const i of sd)en(i);else for(let i=0;i<H+W;i++)en(i);
for(let h=0;h<q.length;h++){const x=q[h];Q[x]=0;const r=x<H,n=r?W:H,cl=r?R[x]:C[x-H];
for(let i=0;i<n;i++)kn[i]=r?g[x*W+i]:g[i*W+x-H];
const f=L(n,cl,kn);if(!f)return 0;
if(r)RC[x]=LC;else CC[x-H]=LC;
for(let i=0;i<n;i++)if(f[i]>=0){const p=r?x*W+i:i*W+x-H;
if(g[p]<0){g[p]=f[i];en(r?H+i:i)}}}
return 1}
// D: depth-first search, deterministic node budget, no clock. Returns 1 when solved.
let N=0,NL=0;
function D(g,W,H,R,C,sd,d){
if(d>1000||++N>NL)return 0;
if(!G(g,W,H,R,C,sd))return 0;
let any=0,bi=-1,bc=65,br=1;
for(let r=0;r<H;r++){let u=0;for(let i=0;i<W;i++)if(g[r*W+i]<0){u=1;break}
if(u){any=1;if(RC[r]>1&&RC[r]<bc){bc=RC[r];bi=r;br=1}}}
for(let c=0;c<W;c++){let u=0;for(let i=0;i<H;i++)if(g[i*W+c]<0){u=1;break}
if(u){any=1;if(CC[c]>1&&CC[c]<bc){bc=CC[c];bi=c;br=0}}}
if(!any)return 1;
if(bi>=0){
const n=br?W:H,cl=br?R[bi]:C[bi],kn=new Int8Array(n);
for(let i=0;i<n;i++)kn[i]=br?g[bi*W+i]:g[i*W+bi];
const f0=L(n,cl,kn); // fresh count: RC/CC are stale after backtracking
if(f0&&LC>1&&LC<65){
for(const pl of E(n,cl,kn,LC)){const h=g.slice(),s2=[];
for(let i=0;i<n;i++){const p=br?bi*W+i:i*W+bi;
if(h[p]<0){h[p]=pl[i];s2.push(br?H+i:i)}}
const R0=RC.slice(),C0=CC.slice();
if(D(h,W,H,R,C,s2,d+1)){g.set(h);return 1}
RC.set(R0);CC.set(C0)}
return 0}}
let u=-1,bs=1e9;
for(let i=0;i<W*H;i++)if(g[i]<0){const s=RC[Math.floor(i/W)]+CC[i%W];if(s<bs){bs=s;u=i}}
for(const v of[1,0]){const h=g.slice();h[u]=v;
const R0=RC.slice(),C0=CC.slice();
if(D(h,W,H,R,C,[Math.floor(u/W),H+u%W],d+1)){g.set(h);return 1}
RC.set(R0);CC.set(C0)}
return 0}
// main: solve i001..i010 from /input, write /output/<id>/solution.txt
for(let n=1;n<=10;n++){
const id="i"+String(n).padStart(3,"0");
const ls=F.readFileSync("/input/"+id+"/puzzle.txt","utf8").trim().split("\n");
const[W,H]=ls[0].trim().split(/\s+/).map(Number);
const cl=s=>{const a=s.trim().split(/\s+/).map(Number);return a.length===1&&a[0]===0?[]:a};
const R=[],C=[];
for(let i=0;i<H;i++)R.push(cl(ls[1+i]));
for(let j=0;j<W;j++)C.push(cl(ls[1+H+j]));
const g=new Int8Array(W*H).fill(-1);
N=0;NL=800+(W*H>>1);
D(g,W,H,R,C,null,0);
let o="";
for(let r=0;r<H;r++){for(let c=0;c<W;c++)o+=g[r*W+c]===1?"#":".";o+="\n"}
F.mkdirSync("/output/"+id,{recursive:true});
F.writeFileSync("/output/"+id+"/solution.txt",o)}
