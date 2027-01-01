import sys,json,itertools,math
from functools import lru_cache

def shape(N,e):
    b=1<<e
    K=(N+b**3-1)//b**3
    h=3
    while math.comb(h,3)<K:h+=1
    T=[(i,j,k) for k in range(h) for j in range(k) for i in range(j)][:K]
    T[-1],T[0]=T[0],T[-1]
    assert {j for triple in T[:-1] for j in triple}==set(range(h))
    return h,b,K,T

def gate(t,a,b,M):
    return (((~a&~b) if t&1 else 0)|((~a&b) if t&2 else 0)|
            ((a&~b) if t&4 else 0)|((a&b) if t&8 else 0))&M

def columns(K):
    return [sum(((i>>j)&1)<<i for i in range(K)) for j in range((K-1).bit_length())]

def truth(inputs,G,M):
    V=list(inputs)
    for t,a,b in G:V.append(gate(t,V[a],V[b],M))
    return V

def rank_target(T,h):
    return [sum((j in tri)<<r for r,tri in enumerate(T)) for j in range(h)]

def verify_rank(T,h,G,O):
    K=len(T)
    V=truth(columns(K),G,(1<<K)-1)
    assert [V[o] for o in O]==rank_target(T,h)
    live=set(O)
    d=(K-1).bit_length()
    for i in reversed(range(len(G))):
        assert i+d in live
        live.update(G[i][1:])
    return len(G)

def mod(a,p):
    while a.bit_length()>=p.bit_length():a^=p<<(a.bit_length()-p.bit_length())
    return a

@lru_cache(None)
def field(e):
    for p in range((1<<e)+1,2<<e,2):
        if all(mod(p,d) for d in range(3,1<<(1+e//2),2)):return p
    raise AssertionError

def letter_masks(h,e):
    # F(0), nucleus, F(infinity), F(1), F(X), ...
    assert h<=e+3
    p=field(e)
    yield from ([1<<(j*e+i) for i in range(e)] for j in range(3))
    for s in range(h-3):
        rows=[1<<i for i in range(e)]
        for k in (1,2):
            for t in range(e):
                word=mod(1<<(s*k+t),p)
                for i in range(e):
                    if word>>i&1:rows[i]|=1<<(k*e+t)
        yield rows

def letters(h,e):
    seen={}
    G=[];out=[]
    for rows in letter_masks(h,e):
        W=[]
        for row in rows:
            a=row&-row
            u=a.bit_length()-1
            key=a
            while row!=key:
                v=row^key
                low=v&-v
                key|=low
                if key not in seen:
                    seen[key]=3*e+len(G)
                    G.append((6,u,low.bit_length()-1))
                u=seen[key]
            W.append(u)
        out.append(W)
    return G,out

def dec(e):
    if e==1:return 0
    return (1<<e)+dec(e//2)+dec(e-e//2)

def overhead(e):
    a=e//2
    return dec(a)+dec(e-a)+(1<<a)

def pairs(tri):
    a,b,c=tri
    def color(u):return (u//2)%2 if u<4 else u%2
    if color(a)==color(b):return a,b,c
    if color(a)==color(c):return a,c,b
    return b,c,a

def npairs(N,T,b):
    P={pairs(t)[:2] for t in T[:-1]}
    assert (0,1) in P
    return len(P)*b*b

def rank_scan(T,h,G,O):
    K=len(T);M=(1<<K)-1
    d=(K-1).bit_length()
    verify_rank(T,h,G,O)
    V=truth(columns(K),G,M)
    fan=[[] for _ in V]
    for i,(_,a,b) in enumerate(G,d):
        assert 0<=a<i and 0<=b<i
        fan[a].append(i);fan[b].append(i)
    for i in range(d,len(V)):
        reach={i};q=[i]
        for u in q:
            for v in fan[u]:
                if v not in reach:reach.add(v);q.append(v)
        W=V.copy();W[i]^=M
        for u in sorted(q[1:]):
            t,a,b=G[u-d];W[u]=gate(t,W[a],W[b],M)
        obs=0
        for o in O:obs|=V[o]^W[o]
        assert 0<(obs&V[i])<obs
        for j,x in enumerate(V):
            if j not in reach:
                assert 0<((x^V[i])&obs)<obs
    return len(G)

def point(k,e,R):
    N=10**k
    h,b,K,T=shape(N,e);m=h*b
    assert e>=2 and K>=4
    U=verify_rank(T,h,*R)
    A=len(letters(h,e)[0])
    P=npairs(N,T,b)
    GA=4*(N+P)-2
    GQ=U+A+h*overhead(e)+2*m-1
    GR=3*m-1
    blocks=(N+32767)//32768
    side=list(map(str,(N,blocks,blocks,N,GA,0,m-1,m)))
    name='conic-'+str(k)+'-'+str(e)
    p=dict(id=name,n0=str(N),s1=side,s2=side,gq=str(GQ),gr=str(GR),kc='p',kp='p')
    scores=dict(W=blocks*32768+GA,S=N,C=2*m-1,L=GQ+GR,P=N)
    return p,{key:str(val) for key,val in scores.items()}

class Net:
    def __init__(self,n):
        self.n=n
        self.g=[]
    def put(self,t,a,b):
        self.g.append((t,a,b));return self.n+len(self.g)-1
    def copy(self,ins,G,O):
        wires=list(ins)
        for t,a,b in G:wires.append(self.put(t,wires[a],wires[b]))
        return [wires[o] for o in O]
    def parity(self,W,neg=False):
        assert len(W)>=2 or not neg
        z=W[0]
        for j,u in enumerate(W[1:]):z=self.put(9 if j==0 and neg else 6,z,u)
        return z
    def run(self,X,O,M):
        assert len(X)==self.n
        V=truth(X,self.g,M)
        return [V[o] for o in O]

def both(C,a,b):
    u,s=a;v,t=b
    return C.put(1<<(s*2+t),u,v),1

def decode(C,W):
    if len(W)==1:return [(W[0],0),(W[0],1)]
    i=len(W)//2
    lo=decode(C,W[:i]);hi=decode(C,W[i:])
    return [both(C,u,v) for v in hi for u in lo]

def group(C,W,f):
    i=len(W)//2
    lo=[both(C,u,(f,1)) for u in decode(C,W[:i])]
    hi=decode(C,W[i:])
    return [both(C,u,v)[0] for v in hi for u in lo]

def query(N,e,R):
    h,b,K,T=shape(N,e);m=h*b
    w=(N-1).bit_length()
    C=Net(w+m-1)
    F=C.copy(range(3*e,w),*R)
    G,O=letters(h,e)
    A=C.copy(range(3*e),G,list(itertools.chain(*O)))
    E=[]
    for j in range(h):E.extend(group(C,A[j*e:(j+1)*e],F[j]))
    Q=[C.put(6,w+j-1,E[j]) for j in range(1,m)]
    assert len(C.g)==len(R[0])+len(G)+h*overhead(e)+2*m-1
    return C,E,Q

def support(i,e,T):
    b=1<<e;p=field(e)
    x,y,z=((i>>(e*k))%(1<<e) for k in range(3))
    def val(j):
        if j<3:return (x,y,z)[j]
        s=j-3
        return mod(x^(y<<s)^(z<<(2*s)),p)
    return tuple(j*b+val(j) for j in T[i//b**3])

def answer(N,e,side):
    h,b,K,T=shape(N,e);m=h*b
    # First N inputs are literal live data wires obtained from consecutive block reads.
    C=Net(N+m-1)
    Q=list(range(N,N+m-1))
    Y=[C.parity(Q,side==1)]+Q
    sums=[[] for _ in Y];D={}
    for i in range(N):
        u,v,w=support(i,e,T)
        a,c,d=pairs((u//b,v//b,w//b))
        loc={j//b:j for j in (u,v,w)}
        pair=(loc[a],loc[c]);l=loc[d]
        if pair not in D:D[pair]=(C.put(8,Y[pair[0]],Y[pair[1]]),[])
        prod,L=D[pair]
        sums[l].append(C.put(8,i,prod))
        L.append(C.put(8,i,Y[l]))
    assert len(D)==npairs(N,T,b)
    for (u,v),(_,L) in D.items():
        d=C.parity(L)
        sums[u].append(C.put(8,d,Y[v]))
        sums[v].append(C.put(8,d,Y[u]))
    O=[C.parity(L) for L in sums]
    assert len(C.g)==4*(N+len(D))-2
    return C,O

def recon(m):
    C=Net(3*m)
    out=C.parity([C.put(8,j,C.put(6,m+j,2*m+j)) for j in range(m)])
    assert len(C.g)==3*m-1
    return C,[out]

def allbits(w):
    M=(1<<(1<<w))-1
    return M,[M//((1<<(1<<j))+1)<<(1<<j) for j in range(w)]

def tiny():
    # Rank words 00,01,10,11 omit groups 0,2,1,3 respectively.
    return 201,2,([(14,0,1),(13,0,1),(11,0,1),(7,0,1)],[2,3,4,5])

def small_case_test():
    N,e,R=tiny()
    h,b,K,T=shape(N,e);m=h*b
    rank_scan(T,h,*R)
    C,E,Q=query(N,e,R)
    A,U=answer(N,e,0);B,V=answer(N,e,1)
    H,J=recon(m)
    M,Z=allbits(m-1)
    # One column per mask, batch all valid indices.
    w=(N-1).bit_length()
    for i in range(N):
        x=[M if i>>j&1 else 0 for j in range(w)]
        y=C.run(x+Z,E+Q,M)
        S=support(i,e,T)
        expected=[M if j in S else 0 for j in range(m)]
        assert y[:m]==expected and y[m:]==[u^v for u,v in zip(Z,expected[1:])]
        D=[M if (j*j+j*19+3)%13<6 else 0 for j in range(N)]
        a=A.run(D+Z,U,M)
        b2=B.run(D+y[m:],V,M)
        assert H.run(y[:m]+a+b2,J,M)==[D[i]]
    # All basis records x all masks, each server separately.
    for C0,W,side in [(A,U,0),(B,V,1)]:
        P=M if side else 0
        for z in Z:P^=z
        q=[P]+Z
        for i in range(N):
            D=[0]*N;D[i]=M
            a=C0.run(D+Z,W,M)
            want=[0]*m
            u,v,w=support(i,e,T)
            want[u],want[v],want[w]=q[v]&q[w],q[u]&q[w],q[u]&q[v]
            assert a==want
    # Exhaust the reconstruction circuit on the attainable differences
    # by testing each possible target against each basis record.
    for i in range(N):
        E0=[M if j in support(i,e,T) else 0 for j in range(m)]
        r=[x^y for x,y in zip(q,E0)]
        for j in range(N):
            u,v,w=support(j,e,T)
            a=[0]*m;c=[0]*m
            a[u],a[v],a[w]=q[v]&q[w],q[u]&q[w],q[u]&q[v]
            c[u],c[v],c[w]=r[v]&r[w],r[u]&r[w],r[u]&r[v]
            assert H.run(E0+a+c,J,M)==[M if i==j else 0]
    # Recursive decoders and polynomial reduction for nontrivial field points.
    for width in (4,5,8):
        D=Net(width+1);O=group(D,list(range(width)),width)
        M0,X=allbits(width+1)
        assert D.run(X,O,M0)==[1<<((1<<width)+i) for i in range(1<<width)]
        assert len(D.g)==overhead(width)+(1<<width)
    h,e=6,3
    G,O=letters(h,e)
    X=columns(1<<(3*e))
    Y=truth(X,G,(1<<(1<<(3*e)))-1)
    for i in range(1<<(3*e)):
        for j in range(h):
            val=sum(((Y[u]>>i)&1)<<k for k,u in enumerate(O[j]))
            assert val==support(i,e,[(j,j,j)])[0]%(1<<e)
    count=0
    for k,(exp,R) in RANKS.items():
        real_h,_,_,triples=shape(10**k,exp)
        count+=rank_scan(triples,real_h,*R)
        point(k,exp,R)
    return dict(passed=True,indices=N,masks=1<<(m-1),basis_records=N,rank_gates=count)

def native_points():
    out=[]
    for k,(e,R) in RANKS.items():
        p,s=point(k,e,R)
        side=dict(zip('S R B U GA GP Cq Ca'.split(),map(int,p['s1'])))
        out.append(dict(n0=10**k,params=dict(k=k,e=e),servers=[side,side.copy()],
                        GQ=int(p['gq']),GR=int(p['gr']),kc='perfect',kp='perfect'))
    return out

def nominations():return []

def main():
    arg=json.load(sys.stdin)
    assert arg['k'] in RANKS
    if arg['mode']=='small_case_test':
        print(json.dumps(small_case_test()))
    else:
        assert arg['mode']=='size'
        pts=native_points()
        print(json.dumps([dict(point=p,scores=point(k,e,R)[1])
                          for p,(k,(e,R)) in zip(pts,RANKS.items())]))

RANKS={
22:[22,[[[1,0,1],[1,2,3],[8,8,9],[1,4,5],[1,6,7],[8,11,12],[8,10,13],[4,0,1],[8,15,9],[8,16,13],[14,14,17],[2,0,1],[8,19,9],[8,20,13],[4,2,3],[8,8,22],[8,23,13],[8,15,22],[8,25,13],[14,24,26],[14,21,27],[14,18,28],[8,0,1],[8,30,22],[8,31,13],[2,2,3],[8,19,33],[8,34,13],[14,32,35],[8,30,33],[8,37,13],[8,2,3],[8,15,39],[8,40,13],[4,4,5],[8,42,12],[8,10,43],[14,41,44],[14,38,45],[14,36,46],[14,29,47],[8,23,43],[8,25,43],[14,49,50],[8,31,43],[8,34,43],[8,19,39],[8,54,43],[14,53,55],[14,52,56],[14,51,57],[8,30,9],[2,4,5],[8,60,12],[8,59,61],[8,23,61],[8,19,22],[8,64,61],[14,63,65],[14,62,66],[8,15,33],[8,68,61],[8,40,61],[8,4,5],[8,71,12],[8,20,72],[14,70,73],[14,69,74],[14,67,75],[14,58,76],[14,48,77],[8,8,33],[8,79,72],[8,68,72],[14,80,81],[8,37,72],[8,54,72],[8,11,6],[8,20,85],[14,84,86],[14,83,87],[14,82,88],[8,31,85],[8,40,85],[14,90,91],[8,42,6],[8,23,93],[8,25,93],[8,31,93],[14,95,96],[14,94,97],[14,92,98],[14,89,99],[8,34,93],[8,54,93],[14,101,102],[8,60,6],[8,59,104],[8,68,104],[8,71,6],[8,10,107],[14,106,108],[14,105,109],[14,103,110],[8,79,107],[8,68,107],[8,37,107],[14,113,114],[14,112,115],[8,54,107],[8,20,7],[8,31,7],[14,118,119],[14,117,120],[14,116,121],[14,111,122],[14,100,123],[14,78,124],[8,59,13],[14,17,126],[8,64,13],[8,79,13],[14,128,129],[14,24,130],[14,127,131],[8,8,39],[8,133,13],[14,35,134],[8,54,13],[8,16,43],[14,137,49],[14,136,138],[14,135,139],[14,132,140],[8,64,43],[8,79,43],[14,142,143],[8,37,43],[8,30,39],[8,146,43],[14,147,62],[14,145,148],[14,144,149],[8,25,61],[8,31,61],[14,151,152],[8,34,61],[8,54,61],[8,59,72],[14,155,156],[14,154,157],[14,153,158],[14,150,159],[14,141,160],[8,34,72],[14,80,162],[8,133,72],[8,146,72],[8,59,85],[14,165,166],[14,164,167],[14,163,168],[8,79,85],[8,54,85],[14,170,171],[8,64,93],[8,79,93],[14,173,174],[14,94,175],[14,172,176],[14,169,177],[8,37,93],[8,146,93],[14,179,180],[8,23,104],[8,34,104],[8,16,107],[14,183,184],[14,182,185],[14,181,186],[8,34,107],[8,133,107],[14,188,189],[14,112,190],[8,146,107],[8,59,7],[14,193,119],[14,192,194],[14,191,195],[14,187,196],[14,178,197],[14,161,198],[14,21,126],[8,68,13],[14,128,201],[14,26,202],[14,200,203],[14,38,134],[8,146,13],[8,20,43],[14,207,50],[14,206,208],[14,205,209],[14,204,210],[8,68,43],[14,142,212],[8,133,43],[8,10,61],[14,215,63],[14,214,216],[14,213,217],[8,79,61],[14,151,219],[8,37,61],[8,146,61],[8,23,72],[14,222,223],[14,221,224],[14,220,225],[14,218,226],[14,211,227],[14,81,162],[8,40,72],[8,10,85],[8,23,85],[14,231,232],[14,230,233],[14,229,234],[8,68,85],[8,146,85],[14,236,237],[8,68,93],[14,173,239],[14,95,240],[14,238,241],[14,235,242],[8,133,93],[8,10,104],[14,244,245],[8,25,104],[8,37,104],[8,20,107],[14,248,249],[14,247,250],[14,246,251],[8,40,107],[14,188,253],[14,113,254],[8,10,7],[8,23,7],[14,257,119],[14,256,258],[14,255,259],[14,252,260],[14,243,261],[14,228,262],[14,17,21],[14,32,129],[14,126,265],[14,264,266],[14,201,41],[8,59,43],[14,206,269],[14,136,270],[14,268,271],[14,267,272],[14,52,143],[8,40,43],[8,16,61],[14,275,276],[14,212,277],[14,274,278],[14,65,152],[8,133,61],[8,10,72],[14,281,282],[14,219,283],[14,280,284],[14,279,285],[14,273,286],[8,25,72],[14,288,83],[8,16,85],[14,230,290],[14,164,291],[14,289,292],[8,25,85],[8,34,85],[14,294,295],[8,10,93],[14,96,174],[14,297,298],[14,296,299],[14,293,300],[8,40,93],[14,239,302],[8,16,104],[8,64,104],[8,133,104],[14,305,306],[14,304,307],[14,303,308],[8,59,107],[14,114,189],[14,310,311],[8,16,7],[8,25,7],[14,313,314],[14,253,315],[14,312,316],[14,309,317],[14,301,318],[14,287,319],[14,128,265],[14,27,321],[14,201,44],[14,207,269],[14,137,324],[14,323,325],[14,322,326],[14,53,145],[8,20,61],[14,275,329],[14,214,330],[14,328,331],[14,154,221],[14,69,333],[8,16,72],[14,281,335],[14,334,336],[14,332,337],[14,327,338],[8,64,72],[14,340,84],[14,231,290],[14,165,342],[14,341,343],[8,64,85],[8,37,85],[14,345,346],[8,16,93],[14,179,244],[14,101,349],[14,348,350],[14,347,351],[14,344,352],[8,20,104],[8,31,104],[8,40,104],[14,355,356],[14,354,357],[14,302,358],[8,23,107],[14,117,192],[14,360,361],[8,64,7],[14,313,363],[14,256,364],[14,362,365],[14,359,366],[14,353,367],[14,339,368],[14,35,38],[14,41,136],[14,134,371],[14,370,372],[14,206,44],[14,374,325],[14,373,375],[14,55,147],[14,276,329],[14,215,378],[14,377,379],[14,155,222],[14,70,381],[14,282,335],[14,382,383],[14,380,384],[14,376,385],[8,31,72],[14,387,86],[14,232,294],[14,166,389],[14,388,390],[8,133,85],[14,345,392],[8,20,93],[14,102,180],[14,394,395],[14,393,396],[14,391,397],[14,245,304],[8,79,104],[8,54,104],[14,400,401],[14,354,402],[14,399,403],[8,25,107],[14,405,118],[14,193,257],[14,314,363],[14,407,408],[14,406,409],[14,404,410],[14,398,411],[14,386,412],[14,14,49],[14,50,142],[14,414,415],[14,212,328],[14,274,417],[14,416,418],[14,331,377],[14,156,223],[14,73,421],[14,379,422],[14,420,423],[14,419,424],[14,340,387],[14,288,426],[14,170,236],[14,90,428],[14,295,346],[14,429,430],[14,427,431],[8,59,93],[14,392,433],[14,182,247],[14,105,435],[14,434,436],[14,305,355],[8,146,104],[8,64,107],[14,439,440],[14,400,441],[14,438,442],[14,437,443],[14,432,444],[14,425,445],[14,67,151],[14,285,334],[14,447,448],[14,383,422],[14,382,450],[14,449,451],[14,427,91],[14,171,237],[14,348,394],[14,297,455],[14,454,456],[14,453,457],[14,433,106],[14,183,248],[14,459,460],[14,356,401],[14,306,462],[8,31,107],[14,439,464],[14,463,465],[14,461,466],[14,458,467],[14,452,468],[14,162,83],[14,82,470],[14,84,343],[14,292,472],[14,471,473],[14,474,85],[14,433,108],[14,184,249],[14,476,477],[14,310,360],[14,440,464],[14,405,480],[14,479,481],[14,478,482],[14,456,483],[14,475,484],[14,98,173],[14,174,239],[14,487,350],[14,486,488],[14,302,102],[14,490,180],[14,491,104],[14,489,492],[14,108,477],[14,494,482],[14,493,495],[14,14,112],[14,497,255],[14,311,117],[14,498,499],[14,192,256],[14,313,118],[14,501,502],[14,503,409],[14,500,504]],[125,199,263,320,369,413,446,469,485,496,505]]]}

if __name__=="__main__":main()
