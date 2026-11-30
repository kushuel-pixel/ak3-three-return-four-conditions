"""Check the middle first-row words for exactly three first-row multiplications.

Bound only the two cyclically reduced words immediately before and after the
middle multiplication (length <= 6). Upper case denotes inverse. See the
companion ThreeFirstMix.lean for the unrestricted group-theoretic tests.
"""
from itertools import product
from math import lcm

F = "XyyyxYYYY"
S_SECOND = "xxYYYYYXyyyyy"
CAP = 6


def rotate_min(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


def ysum(w):
    return w.count("y") - w.count("Y")


def short_words():
    """All cyclically reduced conjugacy classes, oriented to x exponent +1."""
    out = set()
    for n in range(1, CAP + 1):
        for letters in product("xXyY", repeat=n):
            w = "".join(letters)
            if w.count("x") - w.count("X") != 1:
                continue
            if all(c.swapcase() != w[(i + 1) % n] for i, c in enumerate(w)):
                out.add(rotate_min(w))
    return out


def turning_residues(w):
    """Read cyclically starting at the unique X in the three-stable-letter case.
    For X y^c x y^a x y^b, return (c mod 3, b mod 4).
    """
    cut = w.index("X")
    c, _, b = (w[cut+1:] + w[:cut]).split("x")
    return ysum(c) % 3, ysum(b) % 4


def candidate_pairs():
    ws = short_words()
    # In <=6 letters, a cyclically reduced word with exponent +1 has either
    # one x or the pattern ++-. In the latter both opposite-sign gaps require
    # a y-letter, so each gap has magnitude <=2. No Britton pinch is possible.
    assert all(w.count("x") + w.count("X") in (1,3) for w in ws)
    u = {w for w in ws if "X" in w and turning_residues(w) == turning_residues(S_SECOND)}
    v = {w for w in ws if "X" not in w}
    # Both first rows are oriented to x exponent +1. Their determinant is ±1.
    pairs = {(a,b) for a in u for b in v if abs(ysum(a) - ysum(b)) == 1}
    assert (len(ws),len(u),len(v),len(pairs)) == (31,4,11,8)
    return pairs


def compose(a,b):
    return tuple(a[j] for j in b)


def inverse(a):
    inv = [0] * len(a)
    for i,j in enumerate(a):
        inv[j] = i
    return tuple(inv)


def evaluate(w,x,y):
    identity = tuple(range(len(x)))
    assert tuple(sorted(x)) == tuple(sorted(y)) == identity
    letters = {"x":x,"X":inverse(x),"y":y,"Y":inverse(y)}
    value = identity
    for c in w:
        value = compose(value,letters[c])
    return value


def cycles(p):
    seen = set()
    sizes = []
    for i in range(len(p)):
        if i in seen:
            continue
        k = 0
        while i not in seen:
            seen.add(i)
            i = p[i]
            k += 1
        sizes.append(k)
    return sorted(sizes)


def large_model():
    """Build two explicit permutations of 54 layers of five points.
    For t=yx choose t_i on each layer so t_i*t_(i+1)=t_(i-1).
    With x the shift this is y²x²=xy, the relator XyyxxY.
    evaluate() below independently checks that the relator acts identically.
    """
    s,t = (0,1,2,4,3), (1,2,3,0,4)
    initial = s,t
    layers = []
    for _ in range(54):
        layers.append(s)
        s,t = t,compose(inverse(t),s)
    assert (s,t) == initial
    x = tuple(5*((i+1)%54)+j for i in range(54) for j in range(5))
    yx = tuple(5*i+j for i in range(54) for j in layers[i])
    return x, compose(yx,inverse(x))


def main():
    x270,y270 = large_model()
    models = [
        ((0,1,3,2),(1,2,3,0)),
        ((0,2,3,1),(1,3,0,2)),
        ((1,2,3,0),(1,3,0,2)),
        ((0,1,3,4,2),(2,3,4,0,1)),
        ((0,2,1,4,3),(1,2,3,4,0)),
        ((1,2,3,4,0),(2,0,4,1,3)),
        (x270,y270),
    ]
    pairs = candidate_pairs()
    for u,v in sorted(pairs):
        for x,y in models:
            ou,ov,of = (lcm(*cycles(evaluate(w,x,y))) for w in (u,v,F))
            # If u maps to 1, v must be signed-conjugate to f. Orders must agree.
            if ou == 1 and ov != of:
                print(f"u={u:7} v={v:5} points={len(x):3}  orders(u,v,f)={ou},{ov},{of}")
                break
        else:
            raise ValueError(f"No rejecting model for {(u,v)}")
    print(f"Excluded all {len(pairs)} core pairs at cap {CAP}.")


if __name__ == "__main__":
    main()
