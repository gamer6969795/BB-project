#!/usr/bin/env python3
"""OpenBeaver: checks for the danger automaton (WC-106) and the frame lemma (WC-105).
Runs B-visits on their own for every 0-free word up to a length, in the exact Lean tape model,
and compares with the 4-state automaton `Dangerous` in Targets.lean. Also random-tests RunFrame.
Usage: python3 tools/check_danger.py [max_length]"""
import sys
import itertools, random
T={('A',0):(1,'R','B'),('A',1):(2,'L','A'),('A',2):(1,'L','A'),('B',0):(2,'L','A'),('B',1):(0,'R','A'),('B',2):(2,'R','C'),('C',1):(0,'L','C'),('C',2):(2,'R','A')}
def stepP(cp):
    (q,l,x,r),p=cp
    if (q,x) not in T: return None
    w,d,n=T[(q,x)]
    if d=='L': return ((n,l[1:],l[0],(w,)+r),p-1) if l else ((n,(),0,(w,)+r),p-1)
    return ((n,(w,)+l,r[0],r[1:]),p+1) if r else ((n,(w,)+l,0,()),p+1)
D={0:{1:1,2:2},1:{1:2,2:1},2:{1:0}}
def dangerous(w):
    s=0
    for a in w: s=D.get(s,{}).get(a,3)
    return s==2
# BVisitDanger: zero-free words; while positions >= 1, a config (B, right=[], head 2) implies dangerous
viol=0; hits=0; words=0
MAXLEN=int(sys.argv[1]) if len(sys.argv)>1 else 14
for n in range(1,MAXLEN+1):
    for w in itertools.product([1,2],repeat=n):
        words+=1; cp=(('B',(),w[0],tuple(w[1:])),1); seen=False
        for k in range(20000):
            (q,l,x,r),p=cp
            if p<1: break
            if q=='B' and r==() and x==2: seen=True
            nx=stepP(cp)
            if nx is None: break
            cp=nx
        if seen:
            hits+=1
            if not dangerous(w): viol+=1
print(f"BVisitDanger: {words} zero-free words up to length {MAXLEN}, {hits} reach B-reading-2-at-end, {viol} of those not dangerous")
# RunFrame: random tests
random.seed(1); bad=0; tests=0
for _ in range(20000):
    q=random.choice('ABC'); n=random.randint(1,8); w=[random.choice([0,1,2]) for _ in range(n)]
    lctx=tuple(random.choice([0,1,2]) for _ in range(random.randint(1,4)))
    a=((q,(),w[0],tuple(w[1:])),1); b=((q,lctx,w[0],tuple(w[1:])),1)
    for k in range(60):
        if a is None or a[1]<1: break
        tests+=1
        (qa,la,xa,ra),pa=a
        if b is None or b != ((qa,la+lctx,xa,ra),pa): bad+=1; break
        a=stepP(a); b=stepP(b)
        if a is None and b is not None: bad+=1; break
print(f"RunFrame: {tests} step comparisons, {bad} mismatches")
