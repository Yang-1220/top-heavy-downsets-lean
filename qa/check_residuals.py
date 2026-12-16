"""Optional cross-check of the residual formulas in Audit-Math.md.
The Lean proofs neither import this file nor read its output.
Run under ordinary Python with assertions enabled.
"""
from fractions import Fraction as F
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run without -O")

def subs(xs, nonempty=False):
    for n in range(int(nonempty),len(xs)+1):
        yield from combinations(xs,n)

def below(x,y):
    return x & y == x

def test(k):
    all_sets = list(range(32))
    top = [x for x in all_sets if x.bit_count()==k+2]
    counts = [0]*7
    for B in subs(top,True):
        counts[0] += 1
        M = [q for q in all_sets if q.bit_count()==k+1 and any(below(q,R) for R in B)]
        A = [X for X in all_sets if X.bit_count()==k and any(below(X,q) for q in M)]
        up = {q:{R for R in B if below(q,R)} for q in M}
        N = {x:{q for q in M if below(x,q)} for x in A}
        a = min(F(len(set().union(*(up[q] for q in S))),len(S)) for S in subs(M,True))
        b = k + 1
        D = 1 + (b+1)*a
        c = (1+a)/D
        d = {x:len(N[x]) for x in A}
        pay = {x:D/d[x] for x in A}
        for E in subs(A):
            counts[1] += 1
            Q = set().union(*(N[x] for x in E))
            counts[2] += len(Q)
            gap = b*len(Q)-D*len(E)
            assert gap>=0
            counts[3] += bool(E) and gap==0
            counts[6] += bool(E) and any(not any(below(q,R) for q in Q) for R in B)
            e = {q:[x for x in E if below(x,q)] for q in Q}
            m = {q:min(d[x] for x in e[q]) for q in Q}
            w = {q:max(0,D/m[q]-c) for q in Q}
            T = {R:sum(w[q] for q in Q if below(q,R)) for R in B}
            tau = {q:min(T[R] for R in up[q]) for q in Q}
            local = 0
            for q in Q:
                u = sum(pay[x] for x in e[q])
                s = len(up[q])
                assert s+1<=m[q]
                g = u-b
                score = a*g+s*w[q]
                counts[4] += w[q]==0
                counts[5] += score<0
                J = tau[q]-w[q]-u+c*len(e[q])
                P = a*b*(1-c)-(s-a)*w[q]
                rem = a*tau[q]-score
                assert J>=0 and P>=0 and rem>=0
                assert rem==a*J+a*c*(b-len(e[q]))+P
                local += rem
            global_gap = sum(T.values())-a*sum(tau.values())
            assert global_gap>=0 and a*gap==global_gap+local
    return counts

if __name__=='__main__':
    print('k, generators, E, (E q), nonempty equalities, zero W, negative scores, nonempty E with isolated upper vertices',flush=True)
    rows=[]
    for k in range(3):
        rows.append(test(k))
        print(k,*rows[-1],sep=', ',flush=True)
    totals=list(map(sum,zip(*rows)))
    print('total',*totals,sep=', ',flush=True)
