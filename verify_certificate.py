#!/usr/bin/env python3
"""Standard-library exact certificate for the quantitative B3 partial theorem.
Analytic reduction and arithmetic specification: adjacent theory.md.
Only the adjacent primitive integer witness is read by this checker.
"""
import json
from bisect import bisect_right
from fractions import Fraction as Q
from math import comb, gcd, isqrt, lcm
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
S = 10**14
PS = 10**16
MS = 10**18
N, LOWER, UPPER = 1024, 8, 1016
CHI = 10**12
H = 10
TRIAL_FLOOR = Q(113,100)
SUPPORT_FLOOR = Q(6,25)


def require(test, msg):
    if not test:
        raise ValueError(msg)

def ireq(x, lo, hi):
    require(type(x) is int and lo <= x <= hi, 'invalid integer')
    return x

def ordinary(n):
    # Uniform chart partitions, endpoints i/n. Moment of x^k on cell i
    # is ((i+1)^(k+1)-i^(k+1))/((k+1)*n^k).
    ireq(n,1,4096)
    # Scale by n^2 (cell area reciprocal) and the fixed precision R.
    R = 10**18
    n2=n*n; n3=n**3; n4=n**4; n6=n**6; n8=n**8
    moments=[tuple((i+1)**(k+1)-i**(k+1) for k in (1,2,3,6))
             for i in range(n)]
    cubes=[m[2] for m in moments]
    # Independent integer denominators: 28*n^6 for chart 2,
    # and 420*n^9 for chart 1 (lcm of 2,12,28).
    D2=28*n6; D1=420*n**9
    fixed2=3*R*D2; fixed1=R*D1
    lower=0
    for _,_,u3,u6 in moments:
        base2=3*D2-21*n3*u3+4*u6
        for r1,r2,r3,_ in moments:
            m2=base2+7*n3*r3
            m1=D1+630*n8*r1-105*n4*u3*r2+15*u6*r3
            require(m1>=D1 and m2>=D2,'chart mean below positive lower bound')
            lower+=fixed1//(n2*m1)+fixed2//(n2*m2)
    return Q(lower,R)

def rational(pair):
    require(isinstance(pair,list) and len(pair)==2,'expected a rational pair')
    a,b=pair
    ireq(a,1,10**1000); ireq(b,1,10**1000)
    require(gcd(a,b)==1,'rational pair must be reduced')
    return Q(a,b)

def edges(data):
    den, g = data
    ireq(den,1,10**20)
    require(isinstance(g,list) and len(g)>=2,'invalid partition')
    for x in g: ireq(x,0,10**24)
    require(all(x<y for x,y in zip(g,g[1:])), 'non-increasing partition')
    return den,g

def floor_grid(x):
    return (x.numerator*S)//x.denominator

def ceildiv(x, y):
    return -(-x//y)


def baseline(n):
    """Paired K0 enclosed by Jensen in t,r=u/t, measure 2t dt dr."""
    dr = 4*n**3
    rs = [dr-((i+1)**4-i**4) for i in range(n)]
    acc = 0
    for i in range(n):
        m = 2*i+1
        d = 5*n**3*m*dr
        t = 2*((i+1)**5-i**5)
        p = MS*m*d*d
        acc += sum(p//(n**3*(d+t*r)**2) for r in rs)
    return acc


def endpoints(d, l, r):
    """Scale S: h(l/d) down, w(l/d) down, w(r/d) up."""
    p = 2*MS*d*d
    return (p*l//((d-l)*(d+l)**2), p*d*l//((d*d-l*l)**2),
            ceildiv(p*d*r,(d*d-r*r)**2))


def pooled(n, lo, hi):
    require(0<lo<hi<n,'noncompact pooled range')
    z=[i**3 for i in range(n+1)]; d=z[n]
    # net[k] is a uniform lower bound on MS*n times the unweighted
    # difference of row and column integrals on bin k.
    net=[0]*n
    score=0; selected=0; fractions=0
    for k in range(lo,hi):
        extra=[]
        for i in range(k+2,hi):
            h,wl,wu=endpoints(d,z[i]-z[k+1],z[i+1]-z[k])
            if h*d>=H*wu*z[k+1]:
                score+=h
                net[k]-=wu
                net[i]+=wl
                selected+=1
            else:
                extra.append((h*MS//wu,i,h,wl,wu))
        # New cells spending already available credit, in decreasing h/wu.
        if net[k]>0:
            for _,i,h,wl,wu in sorted(extra,reverse=True):
                units=min(CHI,net[k]*CHI//wu)
                if not units:
                    break
                net[k]-=ceildiv(units*wu,CHI)
                net[i]+=units*wl//CHI
                score+=units*h//CHI
                selected+=1
                if units<CHI:
                    fractions+=1
                    break
        # No future cell touches k. Clip only after combining both sides.
        score-=ceildiv(H*z[k+1]*max(0,-net[k]),d)
    return (2*score//(n*n),selected,fractions)


def pointwise_box(n,i,k,z):
    require(0<k<k+1<i<i+1<n,'invalid pointwise box')
    d=z[n]
    h,_,wu=endpoints(d,z[i]-z[k+1],z[i+1]-z[k])
    return max(0,2*(d*h-H*z[k+1]*wu)//(d*n*n))


def outside(n, lo, hi, levels):
    # The first set of boxes lies outside [lo/n,hi/n]^2. The second set
    # uses only the omitted corner [1-1/n,1] x [0,1/n]. The child corner
    # never intersects an already counted box. All other points get zero gain.
    z=[i**3 for i in range(n+1)]
    acc=sum(pointwise_box(n,i,k,z) for i in range(3,n-1)
            for k in range(1,i-1) if k<lo or i>=hi)
    for _ in range(levels):
        n*=8
        # Sparse cube table: after grading, n is very large.
        z={i:i**3 for i in list(range(n-7,n+1))+list(range(1,8))}
        acc+=sum(pointwise_box(n,i,k,z) for i in range(n-7,n-1) for k in range(1,7))
    return acc


def enclosure(verbose=False):
    require(TRIAL_FLOOR**3/6>SUPPORT_FLOOR,'packing support floor')
    v=H-1-1/SUPPORT_FLOOR
    require(v>0 and SUPPORT_FLOOR*v*v>4,'coupling bound')
    n0=512
    require(LOWER*n0%N==UPPER*n0%N==0,'unaligned pooled/pointwise cut')
    lo,hi=LOWER*n0//N,UPPER*n0//N
    require(0<lo<hi<n0,'corner not disjoint from compact')
    b=baseline(512)
    g,p,f=pooled(N,LOWER,UPPER)
    o=outside(n0,lo,hi,6)
    k=b+g+o
    require(k>=1071916721725964707,'minimum pooled surplus not certified')
    if verbose:
        print(f'Paired baseline >= {b}/{MS}')
        print(f'Pooled gain >= {g}/{MS}; bins={N}, compact=[{LOWER}/{N},{UPPER}/{N}], selected={p}, fractional={f}')
        print(f'Disjoint pointwise gain >= {o}/{MS}')
        print(f'K >= {k}/{MS}')
    return Q(k,MS)


def grid(data):
    den, e = data
    require(type(den) is int and den>0 and isinstance(e,list) and len(e)>=2 and
            all(type(x) is int and x>=0 for x in e) and
            all(a<b for a,b in zip(e,e[1:])), 'invalid grid')
    return den, e

def mean_cube(x,y,d):
    return Q((x+y)*(x*x+y*y),4*d**3)

class Region:
    def __init__(self, fib, cell, ys, rden, lam, outer):
        self.fd,self.fe=grid(fib)
        self.cd,self.ce=grid(cell)
        self.yd,self.ye=grid(ys)
        require(self.ye[0]==0 and self.ye[-1]==self.yd,'deficit grid')
        self.rden,self.lam,self.outer=rden,lam,outer
        self.p,self.n=(lam,Q(1)) if outer else (Q(1),lam)
        fd,cd=self.fd,self.cd
        self.scale=lcm(fd**3,cd**3)
        self.amin=[f**3*(self.scale//fd**3)+(0 if outer else self.scale) for f in self.fe[:-1]]
        self.clip=[c**3*(self.scale//cd**3) for c in self.ce[1:]]
        self.bmax=[c+(self.scale if outer else 0) for c in self.clip]
        self.fm=[mean_cube(x,y,fd)+(0 if outer else 1) for x,y in zip(self.fe,self.fe[1:])]
        self.cm=[mean_cube(x,y,cd)+(1 if outer else 0) for x,y in zip(self.ce,self.ce[1:])]
        self.fw=[y-x for x,y in zip(self.fe,self.fe[1:])]
        self.cw=[y-x for x,y in zip(self.ce,self.ce[1:])]
        self.cache={}

    def row(self,i,choose):
        key=(i, tuple(tuple(t) for t in choose))
        if key in self.cache:
            return self.cache[key]
        J=G=Q(0)
        amin=self.amin[i]; yd=self.yd; ys=self.ye
        av=[amin*y for y in ys[1:]]
        vden=self.scale*yd
        sums=[0]*len(av)
        p,n=self.p,self.n
        denA=p.denominator*self.rden
        denD=denA*self.rden
        den=denD*n.denominator*vden
        N=n.numerator*denD*vden*vden
        prev=-1
        for j,r in choose:
            require(type(j) is int and prev<j<len(self.cw), 'cell index/order')
            prev=j
            require(type(r) is int and r>0,'nonpositive tangent parameter')
            b=self.bmax[j]
            require(b<amin,'cell fails strict sign geometry')
            w=self.cw[j]
            aa=2*p.numerator*r; dd=p.numerator*r*r
            J+=Q(aa*w,denA*self.cd)
            G+=Q(dd*w,denD*self.cd)*(self.fm[i]-self.cm[j])
            # v = max allowed wrong-sign magnitude, represented over vden.
            # Charge numerator is (A+D*v)*v-N over den*v, with A,D,N
            # scaled integers in this expression (not the tangent coefficients).
            A=aa*self.rden*n.denominator*vden
            D=dd*n.denominator
            thr=2*N//(A+isqrt(A*A+4*D*N)+1)
            cap=self.clip[j]*yd if self.outer else b*yd
            if cap<=thr:
                continue
            shift=(b-amin)*yd
            start=bisect_right(av,thr-shift)
            mid=bisect_right(av,cap-shift,lo=start)
            w*=PS
            for k in range(start,mid):
                v=shift+av[k]
                top=(A+D*v)*v-N
                if top>0:
                    sums[k]+=ceildiv(top*w,den*v)
            if mid<len(av):
                top=(A+D*cap)*cap-N
                if top>0:
                    z=ceildiv(top*w,den*cap)
                    for k in range(mid,len(av)):
                        sums[k]+=z
        require(sums[0]==0,'first deficit box has nonzero upper charge')
        val=(J,G,sums)
        self.cache[key]=val
        return val

    def menu(self, rows, rates):
        require(len(rows)==len(rates)==len(self.fw),'wrong row/rate count')
        a=b=0
        for i,(row,k) in enumerate(zip(rows,rates)):
            require(k>=0 and (row or k==0), 'invalid rate or nonzero empty-row rate')
            if not row:
                continue
            J,G,sums=self.row(i,row)
            # Upper charge total/(PS*cd). Row cap m*z+k*z²/(1-z).
            # Solve at each left endpoint, then round m upward to 1/S.
            m=0; yd=self.yd; cd=self.cd
            kd,kn=k.denominator,k.numerator
            common=PS*cd
            for lo,total in zip(self.ye[1:-1],sums[1:]):
                if not total:
                    continue
                lq=yd-lo
                num=(total*yd*kd*lq-kn*lo*lo*common)*S
                den=common*lo*kd*lq
                if num>m*den:
                    m=ceildiv(num,den)
            width=Q(self.fw[i],self.fd)
            a+=floor_grid((J-G)*width)
            b+=floor_grid((G-Q(m,S))*width)
        return Q(a,S),Q(b,S),sum((Q(w,self.fd)*k for w,k in zip(self.fw,rates)),Q(0))

def setup(data):
    lam=rational(data['weights']); rden=data['rden']
    require(0<lam<=1 and type(rden) is int and rden>0,'invalid weight/tangent scale')
    ti,ui,ue,te=data['edges']
    for den,e in map(grid,(ti,te)):
        require(e[-1]<=den,'t grid exceeds one')
    for den,e in map(grid,(ui,ue)):
        require(e[0]>=den,'u grid begins below one')
    V=Q(ue[1][-1],ue[0]); require(V==3 and Q(ui[1][-1],ui[0])<=V,'bad tail cutoff')
    require(V**3 * SUPPORT_FLOOR > 2, 'tail sign not guaranteed')
    J=ireq(data['tail_J'],0,32)
    tail=lam*sum(sum(Q(comb(k,i),3*i+1) for i in range(k+1))/((3*k+2)*V**(3*k+2))
                 for k in range(J+1))
    regions=(Region(ti,ui,data['ys'],rden,lam,False),Region(ue,te,data['ys'],rden,lam,True))
    return regions,lam,tail

def allocation(data, regions, w, rate_den, K):
    require(type(rate_den) is int and rate_den>0,'invalid rate scale')
    menus=[]; rates=[]
    for s,(idx,key,reg) in enumerate(zip((w['inside'],w['outside']),('ki','ko'),regions)):
        require(type(idx) is int and -1<=idx<len(data['families'][s]),'invalid menu index')
        menu=data['families'][s][idx] if idx>=0 else [[] for _ in reg.fw]
        ks=w[key]
        require(len(ks)==len(reg.fw) and all(type(k) is int and k>=0 for k in ks),'invalid saved rates')
        menus.append(menu); rates.append([Q(k,rate_den) for k in ks])
    spent=sum((Q(dx,reg.fd)*k for reg,ks in zip(regions,rates) for dx,k in zip(reg.fw,ks)),Q(0))
    # One ordinary surplus pays the sum of both pooling directions.
    require(0<=spent<=K,'saved aggregate rate exceeds coupled budget')
    cols=[reg.menu(menu,ks) for reg,menu,ks in zip(regions,menus,rates)]
    a,b,k=map(sum,zip(*cols))
    require(k==spent,'aggregate rate consistency')
    return a,b,k,cols

def line(B,lam,tail,a,b,k):
    require(B>k, 'nonpositive reciprocal coefficient')
    # m*d+k*d²/(1-d)+k*R bounds the expected row penalty.
    return ((B+tail-k)/(1+lam),(a+k)/(1+lam),(b+k)/(1+lam))

def value(L,d):
    c,a,b=L
    return c/(1-d)+a+b*d

def reconstruct(data):
    require(set(data)=={'format','ordinary_n','tail_J','F','Q','weights','rden','edges',
                        'ys','families','rate_den','allocations','tangents'},'invalid witness keys')
    require(data['format']=='signed-coupled-tangents-v1','invalid witness format')
    K=enclosure(True)
    B=ordinary(data['ordinary_n'])
    require(0<K<B,'not a positive ordinary surplus below B')
    regions,lam,tail=setup(data)
    supports=[]
    print('Ordinary B:',B,'; K:',K,'; normalization:',1+lam,'; unnormalized reciprocal tail T:',tail,'; J:',data['tail_J'])
    require(data['allocations'],'missing allocation')
    ids=set()
    for w in data['allocations']:
        require(set(w)=={'id','inside','outside','ki','ko'}, 'invalid allocation keys')
        aid=ireq(w['id'],0,10**9)
        require(aid not in ids,'duplicate allocation ID'); ids.add(aid)
        a,b,k,cols=allocation(data,regions,w,data['rate_den'],K)
        L=line(B,lam,tail,a,b,k)
        supports.append((('distributional',aid,w['inside'],w['outside']),L))
        print('Allocation:',aid,'; menus:',w['inside'],w['outside'],
              '; spent:',k,'; slack:',K-k)
        print('  inside (A,D,r):',*cols[0],'; outside (A,D,r):',*cols[1])
        print('  normalized (reciprocal, intercept, slope):',*L)
    return dict(supports)


def tangent(L,x):
    require(0<=x<1, 'invalid tangent location')
    c,a,b=L
    slope=c/(1-x)**2+b
    return value(L,x)-slope*x,slope


def dual(t1,t2):
    a,b=t1; c,d=t2
    require(b<0<d, 'tangents must have opposite slope signs')
    w=d/(d-b)
    require(0<w<1 and w*b+(1-w)*d==0, 'invalid dual weights')
    return w*a+(1-w)*c,w


def reject_noninteger(text):
    raise ValueError('noninteger JSON numeric token: '+text)


def unique_object(pairs):
    obj=dict(pairs)
    require(len(obj)==len(pairs),'duplicate JSON key')
    return obj


def verify(data):
    F,c=rational(data['F']),rational(data['Q'])
    require(TRIAL_FLOOR<c and F*TRIAL_FLOOR**3<3,'small trials not handled')
    require(c<Q(1138599965582134601,10**18) and F*c**3>3,'strict improvement not established')
    supports=reconstruct(data)
    require(len(data['tangents']) in (1,2),'require one or two affine minorants')
    rows=[]; xs=[]
    for name,pt in data['tangents']:
        x=rational(pt); key=tuple(name)
        A,D=tangent(supports[key],x)
        rows.append((A,D)); xs.append(x)
        print('Tangent:',key,'; point:',x,'; exact (intercept, slope):',A,D)
        print('  support (reciprocal, intercept, slope):',*supports[key])
    if len(rows)==2:
        lower,w=dual(*rows)
        print('Dual weights on first and second tangent:',w,1-w)
    else:
        A,D=rows[0]
        lower=min(A,A+D)
        print('Single tangent weight: 1')
    require(F<=lower,'reported F exceeds the reconstructed global lower bound')
    print('Global tangent margin over F:',lower-F)
    upper=max(value(L,sum(xs)/2) for L in supports.values())
    require(upper>=F,'impossible envelope bracket')
    print('Exact F:',F,'; exact Q:',c,'; cube slack:',F*c**3-3)
    print('Envelope upper bound at tangent midpoint:',upper,'; gap:',upper-F)
    print('Trials below',TRIAL_FLOOR,'are below (3/F)^(1/3); larger trials use the support bound.')
    print('PASS: L <= (3 /',str(F)+')^(1/3) <',c)

if __name__=='__main__':
    try:
        require(len(sys.argv)==1,'run with zero arguments')
        verify(json.loads((HERE/'global_witness.json').read_text(), parse_float=reject_noninteger,
                          parse_constant=reject_noninteger, object_pairs_hook=unique_object))
    except (ArithmeticError,ValueError,OSError,KeyError,TypeError,IndexError) as e:
        print('FAIL:',e,file=sys.stderr)
        sys.exit(1)
