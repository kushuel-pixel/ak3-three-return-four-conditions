"""Independently check the classified witnesses and all signed row variants."""
from collections import Counter
import csv
from pathlib import Path

CAP = 28
E3 = ("XyyyxYYYY","xxYYYYXyyyy")
S = (E3[0],"xxYYYYYXyyyyy")
EXIT = (6,9,9,9,9,5,13,13,13,13,2,12,12,12,12,3,4,2,5,2,8)
SWAP_RENAME = (1,0,4,5,2,3,12,13,10,11,8,9,6,7)
UNDO = (0,1,3,2,5,4,7,6,9,8,11,10,13,12)


def inv(s):
    return s.swapcase()[::-1]


def red(s):
    while True:
        shorter = s
        for pair in ("Xx","xX","yY","Yy"):
            shorter = shorter.replace(pair,"")
        if shorter == s:
            return s
        s = shorter


def action(state, move):
    a,b = state
    if move == 0:
        return inv(a),b
    if move == 1:
        return a,inv(b)
    if move in (2,3,4,5):
        if move in (4,5):
            a,b = b,a
        w = red(a + (b if move % 2 == 0 else inv(b)))
        return (b,w) if move >= 4 else (w,b)
    if move <= 9:
        g = "xXyY"[move-6]
        return red(g + a + inv(g)),b
    g = "xXyY"[move-10]
    return a,red(g + b + inv(g))


def height(s):
    return len(s[0])+len(s[1])


def walk(s, moves):
    peak = height(s)
    for move in moves:
        next_s = action(s,move)
        assert action(next_s,UNDO[move]) == s
        s = next_s
        peak = max(peak,height(s))
    return s,peak


def cyclic_core(w):
    while len(w) >= 2 and w[0] == inv(w[-1]):
        w = w[1:-1]
    return w


def check():
    standard,peak = walk(E3,EXIT)
    assert standard == ("x","y") and peak == 22
    # Use the signed exponent vectors possible modulo 2, independently of
    # the generator's parity filter. A unit determinant permits only bases.
    def parity_vectors(length):
        return ((1,0),(0,1)) if length % 2 else ((0,0),(1,1))
    expected = set()
    for inside in range(2,CAP+1):
        for m in range(1,inside):
            n = inside-m
            if any((x*v-y*u)%2 for x,y in parity_vectors(n) for u,v in parity_vectors(m)):
                for t in range(min(n,m)+1):
                    if inside-2*t >= 1:
                        expected.add((n,m,t))
    seen = set()
    heights = Counter()
    cancel = Counter()
    with Path(__file__).with_name("witnesses.csv").open() as f:
        for record in csv.DictReader(f):
            n,m,t,total = [int(record[k]) for k in ("inside_changed_length","retained_length","cancelled_pairs_outward","new_total")]
            profile = n,m,t
            assert profile not in seen
            seen.add(profile)
            moves = tuple(map(int,record["moves_from_standard_to_inside"].split()))
            for row,sign in ((0,1),(0,-1),(1,1),(1,-1)):
                path = moves if row == 0 else tuple(SWAP_RENAME[i] for i in moves)
                if sign < 0:
                    path += (1-row,)
                inner,peak = walk(standard,path)
                assert peak <= CAP
                if row == 0 and sign == 1:
                    assert inner == (record["changed_word"],record["retained_word"])
                move = 2+2*row+(sign<0)
                outer = action(inner,move)
                assert (len(inner[row]),len(inner[1-row])) == (n,m)
                assert len(outer[row]) == n+m-2*t and height(outer) == total
                assert action(outer,UNDO[move]) == inner
            if total > CAP:
                heights[total] += 1
                cancel[m-t] += 1
    assert seen == expected
    assert sorted(heights) == list(range(29,54))+[55]
    assert sorted(cancel) == list(range(1,28))
    print(f"{len(seen)} profiles checked in all four row/sign choices; {sum(heights.values())} boundary profiles")
    print("return start heights:",sorted(heights))
    print("return cancellation pairs:", sorted(cancel))
    near = action(E3,13)
    assert near == (S[0],"YxxYYYYXyyyyy")
    suffix = "YYYYXyyyyy"
    for inner in (near,S):
        outer = action(inner,4)
        assert (height(outer), height(inner)) == (31,22)
        assert outer[1] == inner[1]+inner[0] and action(outer,5) == inner
        assert inner[1].endswith(suffix)
    print("E3-side and S-side examples:",near,S,"cyclic lengths:",len(cyclic_core(near[1])),len(cyclic_core(S[1])))
    for move in range(2,6):
        outer = action(E3,move)
        assert action(outer,UNDO[move]) == E3
        print("direct return to E3:",height(outer),"->",height(E3),"by move",UNDO[move])
    for inside_height in (27,28):
        inner,peak = walk(standard,(4,)*(inside_height-2))
        outer = action(inner,8)
        assert peak == height(inner) == inside_height
        assert height(outer) == inside_height+2 and action(outer,9) == inner
        print("single-letter conjugation return:",height(outer),"->",height(inner))


if __name__ == "__main__":
    check()
