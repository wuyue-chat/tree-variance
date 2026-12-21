"""Reproduce the change of order at activity 11/10 by direct subset enumeration."""
from fractions import Fraction as F
from witnesses import P7, T7, stats

def moments(counts, activity):
    masses=[c*activity**i for i,c in enumerate(counts)]
    total=sum(masses)
    mean=sum(i*m for i,m in enumerate(masses))/total
    second=sum(i*i*m for i,m in enumerate(masses))/total
    return mean,second-mean*mean

if __name__=="__main__":
    a=stats(7,P7)["c"]
    b=stats(7,T7)["c"]
    assert [x+int(i==3) for i,x in enumerate(a)]==b
    for z in (F(1),F(11,10)):
        m,v=moments(a,z)
        mm,vv=moments(b,z)
        t=z**3/(sum(c*z**i for i,c in enumerate(a))+z**3)
        assert vv-v==t*((1-t)*(3-m)**2-v)
        assert mm>m and (vv>v)==(z==1)
        print('Activity',z,'P7',m,v,'U7',mm,vv)
        if z==F(11,10):
            assert F('.71687')<v<F('.71688') and F('.71599')<vv<F('.71600')
    print("PASS. The mean order is unchanged and the variance order reverses.")
