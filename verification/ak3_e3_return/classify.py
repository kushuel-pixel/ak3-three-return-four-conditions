"""Construct literal witnesses for right multiplication from the E3 cap-28 component."""
import csv
import itertools
from pathlib import Path

CAP = 28
HERE = Path(__file__).resolve().parent
LETTERS = "xXyY"
E3 = ("XyyyxYYYY", "xxYYYYXyyyy")
# ExitTransfer.exitMoves at 834818ca2ed0fbc1a1c35b5c93d7a30ee58444c1.
EXIT = (6,9,9,9,9,5,13,13,13,13,2,12,12,12,12,3,4,2,5,2,8)


def inverse(word):
    return word[::-1].swapcase()


def reduce_word(word):
    stack = []
    for letter in word:
        if stack and stack[-1] == letter.swapcase():
            stack.pop()
        else:
            stack.append(letter)
    return "".join(stack)


def step(state, move):
    u, v = state
    if move < 2:
        return (inverse(u), v) if move == 0 else (u, inverse(v))
    if move < 4:
        return reduce_word(u + (v if move == 2 else inverse(v))), v
    if move < 6:
        return u, reduce_word(v + (u if move == 4 else inverse(u)))
    c = LETTERS[(move - 6) % 4]
    if move < 10:
        return reduce_word(c + u + c.swapcase()), v
    return u, reduce_word(c + v + c.swapcase())


def conjugate_moves(word, row):
    return tuple(6 + 4 * row + LETTERS.index(c) for c in reversed(word))


def seed_states(n, core_size):
    # The first row has length n. Build the retained row's cyclic core first,
    # so that lengthening the first row never needs extra space.
    if core_size == 1:
        # y^a x y^b with |a|+|b|=n-1. Prepend via inversion and right multiplication.
        for a in range(n):
            b = n - 1 - a
            for left, right in itertools.product("yY", repeat=2):
                prefix = (0,) + (3 if left == "y" else 2,) * a + (0,) if a else ()
                path = prefix + (2 if right == "y" else 3,) * b
                yield left*a + "x" + right*b, "y", path
        return
    # For even m the determinant forces n odd. Each seed for row 2
    # below is made with row 1 still equal to x.
    cores = [("yx",(4,)), ("yX",(5,)), ("xy",(1,5,1)), ("Xy",(1,4,1))]
    for core, path in cores:
        for c in "yY":
            q = c * ((n - 1) // 2)
            yield q + "x" + inverse(q), core, path + conjugate_moves(q, 0)


def candidate(n, m, t):
    core_size = 1 if m % 2 else 2
    depth = (m - core_size) // 2
    for u, core, path in seed_states(n, core_size):
        # Reverse the last t letters of u to prescribe the cancelling prefix.
        match = inverse(u[n-t:])[:depth]
        remaining = depth - len(match)
        for fill in LETTERS if remaining else ("",):
            p = match + fill * remaining
            v = p + core + inverse(p)
            if reduce_word(v) != v:
                continue
            w = reduce_word(u + v)
            if len(w) == n + m - 2*t:
                return path + conjugate_moves(p, 1)
    # The equal-length products with (n,m,t)=(3+2k,4+2k,2+k)
    # come from (yxY,yXXX), whose product is yXX. Conjugate both by y^k.
    if n >= 3 and n % 2 and m == n + 1 and 2*t == m:
        k = (n-3)//2
        return (5,5,5,8) + (8,12)*k
    return None


def profiles():
    for n in range(1,CAP):
        for m in range(1,CAP-n+1):
            if n % 2 == m % 2 == 0:
                continue
            for t in range(min(n,m)+1):
                if n+m-2*t > 0:
                    yield n,m,t


def main():
    witnesses = {}
    for n,m,t in profiles():
        if 2*t <= m:
            path = candidate(n,m,t)
            if path is not None:
                witnesses[n,m,t] = path
    # Reverse a shorter-to-longer internal edge and invert the multiplier.
    for n,m,t in profiles():
        if 2*t > m:
            reverse = witnesses.get((n+m-2*t,m,m-t))
            if reverse is not None:
                witnesses[n,m,t] = reverse + (2,1)
    missing = set(profiles()) - witnesses.keys()
    if missing:
        raise RuntimeError(f"Unrealized profiles: {sorted(missing)}")
    with (HERE/"witnesses.csv").open("w", newline="") as f:
        out = csv.writer(f)
        out.writerow(("inside_changed_length","retained_length","cancelled_pairs_outward",
                      "new_total","changed_word","retained_word","moves_from_standard_to_inside"))
        for (n,m,t), path in sorted(witnesses.items()):
            state = E3
            for move in EXIT:
                state = step(state,move)
                assert sum(map(len,state)) <= 22
            assert state == ("x","y")
            for move in path:
                state = step(state,move)
                assert sum(map(len,state)) <= CAP
            assert tuple(map(len,state)) == (n,m)
            new = step(state,2)
            assert len(new[0]) == n+m-2*t and step(new,3) == state
            out.writerow((n,m,t,n+2*m-2*t,*state," ".join(map(str,path))))
    print("covered",len(witnesses),"crossings",sum(n+2*m-2*t>CAP for n,m,t in witnesses))


if __name__ == "__main__":
    main()
