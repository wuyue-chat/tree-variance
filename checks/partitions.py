"""Check every component order partition through n=50, using binomial counts.
No Lean code, no tree recurrence, no third-party libraries. Python 3.10+.
Each test is on the optimal values for an order partition, not on all its forests.
"""
from fractions import Fraction as F
from math import comb, lcm
from pathlib import Path
import csv

LIMIT=50
ALPHA=F(79,3528)
BETA=F(51157296513,283673412100)

def variance(c):
    z=sum(c)
    return F(sum(i*i*v for i,v in enumerate(c)),z)-F(sum(i*v for i,v in enumerate(c)),z)**2

def run():
    path=[0]+[variance([comb(n+1-i,i) for i in range(n+1)]) for n in range(1,LIMIT+1)]
    star=[0]+[variance([comb(n-1,i)+(i==1) for i in range(n+1)]) for n in range(1,LIMIT+1)]
    scale=lcm(*(x.denominator for x in path+star+[ALPHA,BETA]))
    P=[int(x*scale) for x in path]
    S=[int(x*scale) for x in star]
    a,b=int(ALPHA*scale),int(BETA*scale)
    rows={}
    for n in range(1,LIMIT+1):
        for k in range(1,n+1):
            mn=(2*k-n)*P[1]+(n-k)*P[2] if n<=2*k else (k-1)*P[2]+P[n-2*k+2]
            mx=(k-1)*S[1]+S[n-k+1]
            rows[n,k]=[mn,mx,0,0,0,None,None]
    def visit(n,k,last,X,Y):
        for j in range(last,LIMIT+1-n):
            x,y=X+P[j],Y+S[j]
            r=rows[n+j,k+1]
            lo,hi=x-r[0],r[1]-y
            r[2]+=1
            if lo==0: r[3]+=1
            elif lo<a: raise ValueError('low',(n+j,k+1),F(lo,scale))
            elif r[5] is None or lo<r[5]:r[5]=lo
            if hi==0: r[4]+=1
            elif hi<b: raise ValueError('high',(n+j,k+1),F(hi,scale))
            elif r[6] is None or hi<r[6]:r[6]=hi
            if 2*j+n<=LIMIT:visit(n+j,k+1,j,x,y)
    visit(0,0,1,0,0)
    assert all(r[3]==r[4]==1 for r in rows.values())
    assert 2*P[4]-rows[8,2][0]==a and rows[14,2][1]-2*S[7]==b
    # Separate confirmation of the 36 ordered-by-size small cases in the paper.
    assert min((S[i+j+1]+S[1]-S[i+1]-S[j+1],i,j)
               for j in range(1,9) for i in range(1,j+1))==(b,6,6)
    def show(v):
        return '-' if v is None else str(F(v,scale))
    with Path(__file__).with_name('partitions.csv').open('w',newline='',encoding='utf8') as f:
        w=csv.writer(f)
        w.writerow(['vertices','components','partitions','min','max','positive_path_gap','positive_star_gap'])
        for (n,k),(mi,ma,c,_,_,low,high) in rows.items():
            w.writerow([n,k,c,*map(show,(mi,ma,low,high))])
    print('Checked all',sum(r[2] for r in rows.values()),'partitions for 1 <= n <=',LIMIT)
    print('Unique optimal partitions in all',len(rows),'pairs (n,t).')
    print('PASS. Sharp gaps',ALPHA,BETA)
if __name__=='__main__':run()
