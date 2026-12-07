# x<>y = a x + b y + c over Z_n. Represent linear forms as (cx, cy, const).
def op(F,G,a,b,c,n): return tuple((a*f+b*g)%n for f,g in zip(F[:2],G[:2]))+(((a*F[2]+b*G[2]+c)%n),)
X=(1,0,0); Y=(0,1,0)
out=[]
for n in range(2,64):
    for a in range(n):
        for b in range(n):
            for c in range(n):
                yx=op(Y,X,a,b,c,n); u=op(yx,Y,a,b,c,n); v=op(X,u,a,b,c,n); w=op(Y,v,a,b,c,n)
                if w==(1,0,0):
                    nonid=(a+b)%n!=1 or c%n!=0
                    out.append((n,a,b,c,nonid))
import collections
types=collections.OrderedDict()
for n,a,b,c,ni in out:
    types.setdefault((n,a,b),[]).append(c)
for k,v in types.items(): print(k, "c in", v if len(v)<6 else f"{len(v)} values", "a+b=%d"%((k[1]+k[2])%k[0]))
