"""Audit the enumeration report, using only the Python standard library.

This independently checks census totals and every survivor. Exhaustion of
the rejected polynomials relies on the accompanying C# modular sieve.
"""
from collections import Counter, deque
from fractions import Fraction as Q
from pathlib import Path
import re

def require(test):
    if not test:
        raise ArithmeticError("audit failed")

def tree_counts(limit):
    # Rooted tree series R=x Prod_j (1-x^j)^(-r_j).
    # Free tree series T=R-(R^2-R(x^2))/2.
    r=[0]*(limit+1)
    t=[0]*(limit+1)
    r[1]=1
    for n in range(1,limit+1):
        if n>=2:
            num=sum(r[n-k]*sum(j*r[j] for j in range(1,k+1) if k%j==0)
                    for k in range(1,n))
            require(num%(n-1)==0)
            r[n]=num//(n-1)
        diff=sum(r[k]*r[n-k] for k in range(1,n))-(r[n//2] if n%2==0 else 0)
        require(diff%2==0)
        t[n]=r[n]-diff//2
    return r,t

def decode(word):
    adj=[]
    stack=[]
    for c in word:
        if c=="(":
            require(not adj or stack)
            if stack:
                adj[stack[-1]].append(len(adj))
            adj.append(stack[-1:])
            stack.append(len(adj)-1)
        else:
            require(c==")" and stack)
            stack.pop()
    require(not stack)
    return adj

def canonical(adj,u=0,parent=-1):
    return "("+ "".join(sorted(canonical(adj,v,u) for v in adj[u] if v!=parent))+")"

def distances(adj):
    counts=Counter()
    for root in range(len(adj)):
        queue=deque([root])
        d={root:0}
        while queue:
            u=queue.popleft()
            for v in adj[u]:
                if v not in d:
                    d[v]=d[u]+1
                    queue.append(v)
        require(len(d)==len(adj))
        counts.update(d[i] for i in range(root+1,len(adj)))
    return tuple(counts[j] for j in range(1,max(counts)+1))

def multiple_factor(v):
    # Euclidean algorithm over Q, ascending powers.
    f=list(map(Q,v))
    g=[i*f[i] for i in range(1,len(f))]
    while g:
        while len(f)>=len(g):
            q=f[-1]/g[-1]
            for i in range(len(g)):
                f[len(f)-len(g)+i]-=g[i]*q
            while f and f[-1]==0:
                f.pop()
        f,g=g,f
    return tuple(x/f[-1] for x in f)

def main():
    lines=Path(__file__).with_name("Report.txt").read_text(encoding="utf-8-sig").splitlines()
    r,t=tree_counts(25)
    rows={}
    unique=set()
    polys=Counter()
    for line in lines:
        if line.startswith("n="):
            fields=dict(item.split("=") for item in line.split())
            n=int(fields["n"])
            require(n not in rows)
            m=r[n//2] if n%2==0 else 0
            dup=m*(m-1)//2
            require(int(fields["freeTrees"])==t[n])
            require(int(fields["duplicates"])==dup)
            require(int(fields["centroidRooted"])==t[n]+dup)
            require(int(fields["minusOneRepeatFree"])=={9:2,16:54,25:171460}.get(n,0))
            passes=list(map(int,fields["sieve"].split(",")))
            require(len(passes)==4 and passes==sorted(passes,reverse=True))
            require(passes[-1]==(465 if n==25 else 0))
            rows[n]=fields
        elif line.strip():
            match=re.fullmatch(r"\s*survivor n=(\d+) word=([()]+) minusOneMultiplicity=(\d+) counts=([0-9,]+)",line)
            require(match and match[1]=="25" and match[3] in ("0","1"))
            adj=decode(match[2])
            require(len(adj)==25)
            # Minimize over every possible root, independently of the choice of centroid.
            code=min(canonical(adj,k) for k in range(25))
            require(code not in unique)
            unique.add(code)
            v=distances(adj)
            require(v==tuple(map(int,match[4].split(","))))
            require((sum((-1)**k*b for k,b in enumerate(v))==0)==(match[3]=="1"))
            polys[v]+=1
    require(sorted(rows)==list(range(2,26)))
    require(len(unique)==465 and len(polys)==119)
    print("Unlabelled trees, orders 2 through 24:",sum(t[2:25]))
    print("Unlabelled trees, order 25:",t[25])
    print("Pairwise nonisomorphic survivors:",len(unique))
    print("Distinct polynomials:",len(polys))
    byfactor=Counter()
    bydegree=Counter()
    for v,count in polys.items():
        key={ (Q(2,3),1):"3x+2", (2,2,1):"x^2+2x+2", (1,Q(1,2),1):"2x^2+x+2"}[multiple_factor(v)]
        byfactor[key]+=count
        bydegree[len(v)]+=count
    require(byfactor=={"3x+2":17, "x^2+2x+2":432, "2x^2+x+2":16})
    require(polys[(24,96,126,54)]==bydegree[4]==1)
    print("Monic gcd up to scaling, tree counts:",dict(sorted(byfactor.items())))
    print("Tree counts by diameter:",dict(sorted(bydegree.items())))
    print("All checks passed.")
if __name__=="__main__":
    main()
