"""Exhaustive finite checks. All comparisons use integers or exact fractions."""
from fractions import Fraction as Q
from pathlib import Path
import networkx as nx
import argparse, csv

def plus(A,B):
    return tuple(a+b for a,b in zip(A,B))

def mul(A,B):
    a,b,c=A; x,y,z=B
    return (a*x, a*y+b*x, a*z+2*b*y+c*x)

def solve(t,r=0):
    def rec(i,parent):
        avoid,hit=(1,0,0),(1,1,1)
        for j in t[i]:
            if j==parent: continue
            sub,empty=rec(j,i)
            avoid=mul(avoid,sub)
            hit=mul(hit,empty)
        return plus(avoid,hit),avoid
    return rec(r,None)[0]

def variance(t):
    N,M,H=solve(t)
    return Q(N*H-M*M,N*N)

def raw(t):
    n=len(t)
    edges=[(1<<i)|(1<<j) for i,j in t.edges()]
    N=M=H=0
    for a in range(1<<n):
        if any(a&b==b for b in edges): continue
        k=a.bit_count()
        N+=1; M+=k; H+=k*k
    return (N,M,H)

def gap(k):
    q=Q(1,(1<<k)+1)
    return Q(1,4)+q*k/4 - q*(1-q)*(k-2)**2/4

def trees(n):
    return [nx.empty_graph(1)] if n==1 else nx.nonisomorphic_trees(n)

def audit(n):
    star=nx.star_graph(n-1)
    top=variance(star)
    if top!=Q(n,4)-gap(n-1): raise ValueError("star formula",n)
    if n==1 and top!=Q(1,4): raise ValueError("singleton")
    path=variance(nx.path_graph(n))
    best_other=None; best_code=''
    nonpath=None; almost_code=''
    count=0; tightL=0; tightU=0
    for t in trees(n):
        count+=1
        if n<=11 and solve(t)!=raw(t): raise ValueError("subset mismatch",n,count)
        val=variance(t)
        if max(map(len,t.adj.values()))>2:
            if val-path<Q(3239,1416100):raise ValueError("lower gap",n,count,val)
            if val-path==Q(3239,1416100): tightL+=1
            if nonpath is None or val<nonpath:
                nonpath=val; almost_code=nx.to_graph6_bytes(t,header=False).strip().decode()
        elif val!=path: raise ValueError("path",n,count)
        if max(map(len,t.adj.values()))==n-1:
            if val!=top: raise ValueError("star",n,count)
        else:
            delta=top-val
            if delta<Q(13416563815200,74942973755521):raise ValueError("upper gap",n,count,val)
            if delta==Q(13416563815200,74942973755521):tightU+=1
            if best_other is None or val>best_other:
                best_other=val
                best_code=nx.to_graph6_bytes(t,header=False).strip().decode()
    # Appendix B. U_n has legs of lengths 2, 2, n-5.
    if n>=7:
        arms=nx.Graph([(0,1),(1,2),(0,3),(3,4),(0,5)])
        arms.add_edges_from((i,i+1) for i in range(5,n-1))
        if len(arms)!=n or variance(arms)!=nonpath:
            raise ValueError("The fixed-order pattern fails at n =",n)
    if tightL!=int(n==7) or tightU!=int(n==13):
        raise ValueError("inspect equality cases",n,tightL,tightU)
    print(n,count,tightL,tightU,flush=True)
    return (n,count,path,nonpath or '-',almost_code or '-',top,best_other or '-',best_code or '-',tightL,tightU)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--through',type=int,default=19)
    o=a.parse_args()
    with open(Path(__file__).with_name('trees.csv'),'w',newline='',encoding='utf-8') as f:
        w=csv.writer(f)
        w.writerow('n,trees,path,nonpath_min,nonpath_example_g6,star,nonstar_max,nonstar_example_g6,low_gap_hits,high_gap_hits'.split(','))
        for n in range(1,o.through+1):
            w.writerow(audit(n));f.flush()
