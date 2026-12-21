"""Independent exact checks for the four trees used in the sharp gaps.
Requires Python >=3.10, standard library only. No message-passing recurrence.
"""
from fractions import Fraction as F
from pathlib import Path
from itertools import product
from math import comb
import json

P7 = [(i,i+1) for i in range(6)]
T7 = [(0,i) for i in (1,2,3)]+[(i,i+3) for i in (1,2,3)]
S13 = [(0,i) for i in range(1,13)]
T13 = [(0,i) for i in range(1,7)]+[(6,7)]+[(7,i) for i in range(8,13)]

def stats(n,E):
    assert len(E)==n-1 and len({tuple(sorted(e)) for e in E})==n-1
    seen={0}
    for _ in range(n):
        for i,j in E:
            assert 0<=i<n and 0<=j<n and i!=j
            if i in seen or j in seen:
                seen.update([i,j])
    assert len(seen)==n
    c=[0]*(n+1)
    for bits in product((0,1),repeat=n):
        if any(bits[i] and bits[j] for (i,j) in E): continue
        c[sum(bits)]+=1
    N=sum(c)
    M=sum(i*k for i,k in enumerate(c))
    H=sum(i*i*k for i,k in enumerate(c))
    v=F(H,N)-F(M,N)**2
    return dict(n=n,edges=E,subset_count=2**n,c=c,N=N,M=M,H=H,mean=str(F(M,N)),
                variance=str(v),decimal=float(v))

def check():
    D={key:stats(n,es) for key,n,es in [('P7',7,P7),('T7',7,T7),('S13',13,S13),('T13',13,T13)]}
    assert D['P7']['c']==[comb(8-i,i) if i<=4 else 0 for i in range(8)]
    assert D['S13']['c']==[comb(12,i)+int(i==1) for i in range(14)]
    assert D['T7']['c']==[1,7,15,11,1,0,0,0]
    p,t,s,w=(F(z['variance']) for z in D.values())
    assert p==F(841,1156) and t==F(894,1225)
    assert s==F(50446336,16785409) and w==F(12618976,4464769)
    assert t-p==F(3239,1416100) and s-w==F(13416563815200,74942973755521)
    return dict(trees=D,path_gap=str(t-p),star_gap=str(s-w))

if __name__=='__main__':
    out=check()
    for name,z in out['trees'].items():
        print(name,z['c'],z['N'],z['M'],z['H'],z['variance'],z['decimal'])
    print('PASS. Lower gap',out['path_gap'],'upper gap',out['star_gap'])
    Path(__file__).with_name('witnesses.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
