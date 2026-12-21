#!/usr/bin/env python3
"""Independent exact audit of the coupled-anchor and positive-tail certificate.
Reads only the adjacent primitive witness; does not load the primary checker."""
import json
import sys
from bisect import bisect_left
from fractions import Fraction as R
from math import comb, gcd, lcm
from pathlib import Path

WITNESS = Path(__file__).with_name("global_witness.json")
ROW_SCALE, CAP_SCALE, B_SCALE = 10**14, 10**16, 10**18


def need(ok, why):
    if not ok:
        raise ValueError(why)


def unique_object(pairs):
    obj = dict(pairs)
    need(len(obj) == len(pairs), 'duplicate JSON key')
    return obj


def bad_constant(token):
    raise ValueError(f'invalid JSON constant: {token}')


def seq(x, label, size=None):
    need(type(x) is list and (size is None or len(x) == size), f'{label}: invalid array')
    return x


def integer(x, lo, hi, label):
    need(type(x) is int and lo <= x <= hi, f'{label}: invalid integer')
    return x


def rational(raw, label):
    p, q = (integer(x, 1, 10**1000, label) for x in seq(raw, label, 2))
    need(gcd(p, q) == 1, f'{label}: pair is not reduced')
    return R(p, q)


def nodes(raw, label):
    d, a = seq(raw, label, 2)
    integer(d, 1, 10**20, label + ' denominator')
    seq(a, label + ' numerators')
    need(len(a) >= 2, f'{label}: empty grid')
    for x in a:
        integer(x, 0, 10**24, label + ' numerator')
    need(all(l < h for l,h in zip(a,a[1:])), f'{label}: not increasing')
    return d, a


def scaled_floor(x, scale):
    return x.numerator * scale // x.denominator


def moment_table(n, k):
    # x = (i+s)/n, s uniform on [0,1]. Integrate the binomial
    # expansion: E[s^j]=1/(j+1). No endpoint power subtraction.
    coeff = [R(comb(k, j), (j+1)*n**k) for j in range(k+1)]
    return [sum((c*i**(k-j) for j,c in enumerate(coeff)), R(0)) for i in range(n)]


def ordinary(n):
    # After w=1-u the triangles in (t^3,w) are charted by
    # (x,r)->(x,rx^3) and (x,r)->(rx,x^3). Their absolute Jacobians
    # are x^3 and 3x^3. Each chart ranges over the whole unit square.
    # Terms are (coefficient, power in x, power in r).
    charts = ((1, ((1,0,0),(3,0,1),(-3,3,2),(1,6,3))),
              (3, ((3,0,0),(-3,3,0),(1,6,0),(1,0,3))))
    moments = {k: moment_table(n,k) for k in (0,1,2,3,6)}
    subtotals = []
    for numerator, terms in charts:
        # For each x interval assemble a polynomial in r; use a
        # common multiple for the exact averages of its monomials.
        scales = {k:lcm(*(z.denominator for z in moments[k])) for _,_,k in terms}
        r_int = list(zip(*([int(z*scales[k]) for z in moments[k]] for _,_,k in terms)))
        total = 0
        for xm in zip(*([c*z for z in moments[j]] for c,j,_ in terms)):
            coeff = [z/scales[k] for z,(_,_,k) in zip(xm,terms)]
            den = lcm(*(z.denominator for z in coeff))
            v0,v1,v2,v3 = (int(z*den) for z in coeff)
            top = numerator * B_SCALE * den
            for w0,w1,w2,w3 in r_int:
                mean_int = v0*w0 + v1*w1 + v2*w2 + v3*w3
                need(mean_int >= den, 'ordinary chart averaged denominator below 1')
                total += top // (n*n*mean_int)
        subtotals.append(total)
    return subtotals, R(sum(subtotals), B_SCALE)


def cells(endpoints, shift):
    def mean_cube(l,h):
        return (l**3+l*l*h+l*h*h+h**3)/4
    return [(h-l, shift+l**3, shift+h**3, shift+mean_cube(l,h))
            for l,h in zip(endpoints,endpoints[1:])]



def paired_jensen(n):
    # On the triangle put u=t*r. Under 2t dt dr the cell mass is
    # (2i+1)/n^3 and the mean of a=t^3(1-r^3) factors. Precompute
    # reduced moments by exact integration, then evaluate in integers.
    rm = [1-v for v in moment_table(n,3)]
    den_r = lcm(*(v.denominator for v in rm))
    rscaled = [int(v*den_r) for v in rm]
    total = 0
    for i in range(n):
        l,h = R(i,n), R(i+1,n)
        mw = h*h-l*l
        tcube = 2*(h**5-l**5)/(5*mw)
        mean_a_unit = tcube/den_r
        p,d = mean_a_unit.numerator,mean_a_unit.denominator
        normal = B_SCALE*mw*d*d/n
        nn,nd = normal.numerator,normal.denominator
        total += sum(nn//(nd*(d+p*b)**2) for b in rscaled)
    return R(total,B_SCALE)


# Exact enclosure for the ordinary-square surplus. The mask construction
# and the enclosure of its frozen coefficients are separate traversals.
MASK_MESH, FIRST, STOP, MASK_SCALE = 1024, 8, 1016, 10**12
COUPLING = 10


def ceilratio(p, q):
    need(q > 0, 'nonpositive rounding denominator')
    return -(-p // q)


def mask_bounds(cubes, D, t, u):
    L,H = cubes[t]-cubes[u+1], cubes[t+1]-cubes[u]
    # The caller ensures t >= u+2 and both cells are compact.
    wlo = (2*B_SCALE*L*D**3)//((D-L)**2*(D+L)**2)
    whi = ceilratio(2*B_SCALE*H*D**3,(D-H)**2*(D+H)**2)
    hlo = (2*B_SCALE*L*D**2)//((D-L)*(D+L)**2)
    return hlo,wlo,whi


def make_mask(n, first, stop, cubes):
    # Accepted entries are (u_bin,t_bin,mask numerator). Each column is
    # processed once. Reserve keeps only a conservative *selection* score;
    # proof accounting below starts again with empty row and column ledgers.
    D = cubes[n]
    reserve = [0]*n
    mask = []
    for u in range(first, stop):
        deferred = []
        for t in range(u+2,stop):
            h,wl,wh = mask_bounds(cubes,D,t,u)
            if h*D >= COUPLING*cubes[u+1]*wh:
                mask.append((u,t,MASK_SCALE))
                reserve[t] += wl
                reserve[u] -= wh
            else:
                deferred.append((-(h*B_SCALE//wh),-t,wl,wh))
        if reserve[u] <= 0:
            continue
        for _,nt,wl,wh in sorted(deferred):
            f = min(MASK_SCALE,reserve[u]*MASK_SCALE//wh)
            if not f:
                break
            mask.append((u,-nt,f))
            reserve[-nt] += f*wl//MASK_SCALE
            reserve[u] -= ceilratio(f*wh,MASK_SCALE)
            if f < MASK_SCALE:
                break
    return mask


def enclose_mask(n, first, stop):
    need(0 < first < stop < n,'noncompact mask')
    cubes = [i**3 for i in range(n+1)]
    D = cubes[n]
    mask = make_mask(n,first,stop,cubes)
    row, col = [0]*n,[0]*n
    last_column = None
    used_rows = set()
    reward = fractional = 0
    for u,t,f in mask:
        if last_column != u:
            need(last_column is None or last_column < u,'mask columns out of order')
            last_column = u
            used_rows.clear()
        need(first <= u and u+2 <= t < stop and t not in used_rows,
             'invalid or duplicate pooled box')
        used_rows.add(t)
        need(0 < f <= MASK_SCALE,'invalid mask fraction')
        h,l,v = mask_bounds(cubes,D,t,u)
        reward += f*h//MASK_SCALE
        row[t] += f*l//MASK_SCALE
        col[u] += ceilratio(f*v,MASK_SCALE)
        fractional += (f < MASK_SCALE)
    # row-col is a uniform lower bound for S*n times the integral
    # difference at every s in this bin. Multiply the negative part by
    # the upper endpoint cube. Floor after doubling/area normalization.
    loss = sum(ceilratio(COUPLING*cubes[k+1]*max(0,col[k]-row[k]),D)
               for k in range(first,stop))
    pooled = R((2*(reward-loss))//(n*n),B_SCALE)
    print(f'Mask: bins={n}; compact=[{first}/{n},{stop}/{n}]; '
          f'whole={len(mask)-fractional}; fractional={fractional}; total={len(mask)}',flush=True)
    print(f'Mask integer reward={reward}; negative-part charge={loss}; pooled gain={pooled}',flush=True)
    return pooled


def fallback_gain(mesh, low, high):
    # Use exact endpoint fractions, with only one final floor per box.
    # Bulk interiors lie outside the compact mask; grade only inside the
    # omitted corner, with no boundary-touching boxes at each new level.
    def box(n,t,u):
        need(0 < u < u+1 < t < t+1 < n,'fallback rectangle outside open triangle')
        L = R(t**3-(u+1)**3,n**3)
        H = R((t+1)**3-u**3,n**3)
        h = 1/(1-L*L)-1/(1+L)**2
        charge = COUPLING*R((u+1)**3,n**3)*2*H/(1-H*H)**2
        gain = h - charge
        return 0 if gain <= 0 else scaled_floor(2*gain/(n*n), B_SCALE)

    need(0 < low < high <= mesh-1, 'invalid fallback/compact cut')
    blocks = [sum(box(mesh,t,u) for t in range(3,mesh-1)
                  for u in range(1,t-1) if u < low or t >= high)]
    for _ in range(6):
        mesh *= 8
        blocks.append(sum(box(mesh,t,u) for t in range(mesh-7,mesh-1) for u in range(1,7)))
    print('Fallback integers at 10^-18 (bulk then six refinements):',*blocks,flush=True)
    return R(sum(blocks),B_SCALE)


def coupled_k():
    mesh = 512
    need(FIRST*mesh%MASK_MESH == STOP*mesh%MASK_MESH == 0,'unaligned fallback cut')
    baseline = paired_jensen(mesh)
    print(f'Paired Jensen baseline={baseline}',flush=True)
    pooled = enclose_mask(MASK_MESH,FIRST,STOP)
    fallback = fallback_gain(mesh,FIRST*mesh//MASK_MESH,STOP*mesh//MASK_MESH)
    print(f'Disjoint fallback gain={fallback}',flush=True)
    return baseline+pooled+fallback


def sign_tail(lam,V,J,m):
    need(V == 3 and J == 4 and m*V**3 > 2, 'bad cutoff, order, or tail sign')
    # Each moment is integral_0^1 (1+t^3)^k dt. Integrating the remaining
    # power u^(-3k-3) on (V,infinity) gives its positive contribution.
    parts = [lam * sum((R(comb(k,i),3*i+1) for i in range(k+1)),R(0))
             / ((3*k+2)*V**(3*k+2)) for k in range(J+1)]
    need(all(p > 0 for p in parts),'nonpositive geometric tail term')
    print('Tail term coefficients, before normalization:',*parts,flush=True)
    return sum(parts,R(0))


def deficit_boxes(a, terms, yden, y, n):
    """Return integer upper charges in units of 1/CAP_SCALE, per box."""
    total = [0]*(len(y)-1)
    plateau = [0]*len(y)
    d = lcm(a.denominator*yden, *(b.denominator for _,b,_,_,_ in terms),
            *(c.denominator for _,_,c,_,_ in terms if c is not None))
    step = int(a*d/yden)
    advances = [step*h for h in y[1:]]
    for width,b,clip,J,D in terms:
        # For v=H/d>0, charge on the CAP_SCALE grid is
        # max(0, ceil(((A+B*H)*H-N)/(L*H))).
        f = CAP_SCALE*width
        A,B,N = f*J, f*D/d, f*n*d
        L = lcm(A.denominator,B.denominator,N.denominator)
        A,B,N = (int(z*L) for z in (A,B,N))
        offset = int((b-a)*d)
        limit = int((b if clip is None else clip)*d)
        peak = (A+B*limit)*limit-N
        if limit <= 0 or peak <= 0:
            continue
        end = bisect_left(advances,limit-offset)
        if end < len(total):
            plateau[end] += 1+(peak-1)//(L*limit)
        # The unrounded loss is monotone, so binary search for the first
        # uncapped right endpoint at which it can contribute.
        lo,hi = 0,end
        while lo < hi:
            mid = (lo+hi)//2
            H = offset+advances[mid]
            if H>0 and (A+B*H)*H>N:
                hi = mid
            else:
                lo = mid+1
        for k in range(lo,end):
            H = offset+advances[k]
            total[k] += 1+((A+B*H)*H-N-1)//(L*H)
    running = 0
    for k in range(len(total)):
        running += plateau[k]
        total[k] += running
    return total


def cap_slope(k, charges, yden, y, label, units):
    need(charges[0] == 0, f'{label}: first deficit box has positive charge')
    # On [l,h] a nonnegative convex cap is increasing; choose m so
    # m*l + k*l^2/(1-l) covers the rounded loss at h.
    mgrid = 0
    for lo,up in zip(y[1:-1],charges[1:]):
        if up:
            l = R(lo,yden)
            required = (R(up,CAP_SCALE*units)/l-k*l/(1-l))*ROW_SCALE
            mgrid = max(mgrid, -(-required.numerator//required.denominator))
    return R(mgrid,ROW_SCALE)


def reverse(menu, rates, fe, ce, grid, rden, lam, outer, cache, units):
    side = 'outside' if outer else 'inside'
    pos,neg = (lam,R(1)) if outer else (R(1),lam)
    rows, cols = cells(fe,int(not outer)),cells(ce,int(outer))
    yden,y = grid
    a = b = refs = 0
    spent = R(0)
    for i,(picks,k) in enumerate(zip(seq(menu,side+' rows',len(rows)),rates)):
        label = f'{side} row {i}'
        fw,amin,_,abar = rows[i]
        need(picks or k==0, label+': nonzero empty-row rate')
        spent += fw*k
        if not seq(picks,label+' picks'):
            continue
        prev = -1
        selected = []
        for pick in picks:
            j,code = seq(pick,label+' cell',2)
            prev = integer(j,prev+1,len(cols)-1,label+' cell index')
            integer(code,1,10**13,label+' tangent code')
            selected.append((j,code))
        refs += len(selected)
        key = (outer,i,tuple(selected))
        if key not in cache:
            Jsum = Gsum = R(0)
            terms = []
            for j,code in selected:
                width,_,bmax,bbar = cols[j]
                need(amin>bmax, f'{label} cell {j}: non-strict sign geometry')
                rho = R(code,rden)
                J,D = 2*pos*rho,pos*rho*rho
                Jsum += width*J
                Gsum += width*D*(abar-bbar)
                terms.append((width*units,bmax,bmax-1 if outer else None,J,D))
            # Round each term in transverse grid numerator units; the
            # row is then divided by the transverse denominator.
            charge = deficit_boxes(amin,terms,yden,y,neg)
            cache[key] = Jsum,Gsum,charge
        Jsum,Gsum,charge = cache[key]
        m = cap_slope(k,charge,yden,y,label,units)
        a += scaled_floor(fw*(Jsum-Gsum),ROW_SCALE)
        b += scaled_floor(fw*(Gsum-m),ROW_SCALE)
    print(f'  {side}: {refs} cells; (A,D,r): {R(a,ROW_SCALE)} {R(b,ROW_SCALE)} {spent}',flush=True)
    return R(a,ROW_SCALE), R(b,ROW_SCALE), spent


def audit(w):
    need(type(w) is dict and w.get('format')=='signed-coupled-tangents-v1','wrong schema')
    F,Q,lam = (rational(w[name],name) for name in ('F','Q','weights'))
    threshold = 3/Q**3
    need(lam==R(19,250) and 1+lam==R(269,250),'wrong common normalization')
    trial,m=R(113,100),R(6,25)
    need(trial**3/6>m,'signed packing does not give eventual support')
    root_upper=R(21,10)
    need(m*root_upper**2>1 and (1+root_upper)**2<10,'coupling norm bound failed')
    need(F*trial**3<3 and trial<Q,'smaller trials not excluded')
    need(F*Q**3>3,
         'strict cube or incumbent comparison failed')
    print(f'Trial floor={trial}; support floor={m}; packing slack={trial**3/6-m}; '
          f'coupling norm factor < {(1+root_upper)**2} < 10; smaller-trial cube slack={3-F*trial**3}',flush=True)
    grids, units = [], []
    for raw,label in zip(seq(w['edges'],'edges',4),('inside t','inside u','outside u','outside t')):
        den,v = nodes(raw,label)
        grids.append([R(x,den) for x in v])
        units.append(den)
    ti,ui,ue,te = grids
    V = ue[-1]
    need(ti[-1]<=1 and te[-1]<=1 and min(ui[0],ue[0])>=1,'rank-ratio domain mismatch')
    need(ui[-1]<=V,'inside and tail could overlap')
    J = integer(w['tail_J'],4,4,'geometric truncation order')
    tail = sign_tail(lam,V,J,m)
    grid = nodes(w['ys'],'deficit grid')
    need(grid[1][0]==0 and grid[1][-1]==grid[0],'deficit boxes do not cover [0,1]')
    rden = integer(w['rden'],1,10**12,'tangent denominator')
    rate_den = integer(w['rate_den'],1,10**20,'rate denominator')
    mi,me = (seq(g,'menu family') for g in seq(w['families'],'families',2))
    chart,B = ordinary(integer(w['ordinary_n'],1,4096,'ordinary mesh'))
    K = coupled_k()
    need(0<K<B,'invalid ordinary bounds')
    print('Ordinary chart integers at 10^-18:',*chart,flush=True)
    print(f'B={B}; K={K}; normalization={1+lam}; V={V}; J={J}; unnormalized reciprocal tail T={tail}',flush=True)
    cache = {}
    tangents = []
    seen = set()
    allocations = seq(w['allocations'],'allocations')
    for entry in seq(w['tangents'],'tangents',2):
        tag,point = seq(entry,'tangent',2)
        kind,aid,ii,oi = seq(tag,'support label',4)
        need(kind=='distributional','unsupported minorant type')
        integer(aid,0,10**9,'allocation ID')
        need(aid not in seen,'repeated active support'); seen.add(aid)
        ii = integer(ii,0,len(mi)-1,'active inside menu')
        oi = integer(oi,0,len(me)-1,'active outside menu')
        matches = [v for v in allocations if type(v) is dict and v.get('id')==aid]
        need(len(matches)==1,'active allocation missing or ambiguous')
        alloc = matches[0]
        for key,exact in (('id',aid),('inside',ii),('outside',oi)):
            need(type(alloc.get(key)) is int and alloc[key]==exact,'active allocation label mismatch')
        x = rational(point,'tangent point')
        need(0<=x<1,'tangent point outside [0,1)')
        print(f'Allocation {aid}; menus {ii}, {oi}; tangent point {x}',flush=True)
        rates = [[R(integer(k,0,10**20,'rate numerator'),rate_den)
                  for k in seq(alloc[key],key,len(g)-1)] for key,g in (('ki',ti),('ko',ue))]
        I = reverse(mi[ii],rates[0],ti,ui,grid,rden,lam,False,cache,units[1])
        E = reverse(me[oi],rates[1],ue,te,grid,rden,lam,True,cache,units[3])
        A,D,spent = (u+v for u,v in zip(I,E))
        need(0<=spent<=K,'aggregate inverse-moment overspend')
        P = (B+tail-spent)/(1+lam)
        c = (A+spent)/(1+lam)
        b = (D+spent)/(1+lam)
        need(P>0,'support is not strictly convex')
        slope = b+P/(1-x)**2
        intercept = c+P/(1-x)-x*P/(1-x)**2
        tangents.append((intercept,slope))
        print(f'  aggregate spent={spent}; slack={K-spent}',flush=True)
        print(f'  support (P,A,D): {P} {c} {b}',flush=True)
        print(f'  tangent (intercept,slope): {intercept} {slope}',flush=True)
    (a,b),(c,d) = tangents
    need(b*d<0,'tangents do not bracket slope zero')
    weight = d/(d-b)
    need(0<weight<1,'nonconvex tangent weights')
    lower = weight*a+(1-weight)*c
    slope = weight*b+(1-weight)*d
    need(slope==0,'tangent combination is not horizontal')
    mF = (lower-F,lower+slope-F)
    mQ = (lower-threshold,lower+slope-threshold)
    print('Weights on both tangents:',weight,1-weight)
    print('Exact threshold 3/Q^3:',threshold)
    print('Exact F:',F)
    print('Exact Q:',Q)
    print('Dual constant:',lower)
    print('Endpoint margins over F:',*mF)
    print('Endpoint margins over 3/Q^3:',*mQ)
    print('Cube slack F*Q^3-3:',F*Q**3-3)
    if min(mF) < 0 and min(mQ) > 0:
        print('Conservative independently supported F:',lower,flush=True)
    need(min(mF)>=0,'tangent combination below claimed F')
    need(min(mQ)>0,'nonpositive endpoint margin above 3/Q^3')
    print('PASS: audited both supports; L <= (3/F)^(1/3) < Q')


def main():
    try:
        need(len(sys.argv)==1,'run with zero arguments')
        with WITNESS.open(encoding='utf-8') as f:
            audit(json.load(f,object_pairs_hook=unique_object,parse_constant=bad_constant))
    except (ValueError,OSError,ArithmeticError,RecursionError,KeyError,IndexError,TypeError) as exc:
        print('FAIL:',exc,file=sys.stderr)
        return 1
    return 0


if __name__=='__main__':
    sys.exit(main())
