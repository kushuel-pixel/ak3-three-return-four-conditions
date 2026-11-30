"""Classify first words through length 33 and test second-word changes from (w, b₄)."""

import csv
from collections import Counter
from functools import lru_cache
from math import isqrt
from pathlib import Path

from check_intermediates import check_intermediates

RELATOR = "XyyyxYYYY"
PIVOT = "xxYYYYXyyyy"
ORIGIN = (113, 23)
OTHER_ORIGINS = ((1, 0), (12, 7), (31, 2), (17, 6), (39, 13), (11, 92), (853, 11))


@lru_cache(maxsize=8192)
def step(site, letter):
    """The Z² action proved to kill the relator in EndpointEnumeration.lean."""
    a, b = site
    if letter == "y":
        return a + 1, b
    if letter == "Y":
        return a - 1, b
    m, n, factor = (3, 4, 17) if letter == "x" else (4, 3, 53)
    quotient, remainder = divmod(a, m)
    block, offset = divmod(m * b + remainder, 100)
    code = 100 * block + factor * offset % 100
    return n * quotient + code % n, code // n


@lru_cache(maxsize=8192)
def edge(site, letter):
    end = step(site, letter)
    if letter.islower():
        return end, (site, letter), 1
    return end, (end, letter.lower()), -1


def signature(word, site):
    counts = Counter()
    for letter in word:
        site, key, sign = edge(site, letter)
        counts[key] += sign
        if not counts[key]:
            del counts[key]
    return site, counts


def is_conjugate_to_relator(word):
    """The input is freely reduced. Cyclic reduction removes conjugating letters."""
    while len(word) > 1 and word[0] == word[-1].swapcase():
        word = word[1:-1]
    return len(word) == len(RELATOR) and word in RELATOR + RELATOR


def candidates(max_length):
    stop, unpaid = signature(RELATOR, ORIGIN)
    observations = [(site, signature(RELATOR, site)) for site in OTHER_ORIGINS]
    prefix = []

    def visit(site, forbidden, left, norm):
        if norm == 0 and site == stop:
            word = "".join(prefix)
            if all(signature(word, start) == target for start, target in observations):
                yield word
        if left == 0:
            return
        for letter in "xXyY":
            if letter == forbidden:
                continue
            end, key, sign = edge(site, letter)
            count = unpaid.get(key, 0)
            new_norm = norm + abs(count - sign) - abs(count)
            # One remaining letter can pay at most one missing traversal.
            if new_norm > left - 1:
                continue
            unpaid[key] = count - sign
            prefix.append(letter)
            yield from visit(end, letter.swapcase(), left - 1, new_norm)
            prefix.pop()
            if count:
                unpaid[key] = count
            else:
                del unpaid[key]

    yield from visit(ORIGIN, "", max_length, sum(map(abs, unpaid.values())))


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


def normal_step(vertex, letter):
    """Right multiplication using y³x=xy⁴ and y⁴X=Xy³ in F/K."""
    syllables, power = vertex
    if letter in "yY":
        return syllables, power + (1 if letter == "y" else -1)
    m, n = (3, 4) if letter == "x" else (4, 3)
    q, r = divmod(power, m)
    if r == 0 and syllables and syllables[-1][1] == letter.swapcase():
        return syllables[:-1], syllables[-1][0] + n * q
    return syllables + ((r, letter),), n * q


def spelling(vertex):
    syllables, power = vertex
    tail = "y" * power if power >= 0 else "Y" * -power
    return "".join("y" * r + letter for r, letter in syllables) + tail


def kernel_factors(word):
    """w is the product of the recorded K factors followed by the final spelling."""
    vertex = ((), 0)
    counts = Counter()
    for letter in word:
        end = normal_step(vertex, letter)
        # Both vertex spellings represent the indicated positions in F/K.
        factor = reduce_word(spelling(vertex) + letter + inverse(spelling(end)))
        if factor:
            opposite = inverse(factor)
            key = min(factor, opposite)
            counts[key] += 1 if key == factor else -1
            if not counts[key]:
                del counts[key]
        vertex = end
    return vertex, counts


def cycle(size, entries):
    permutation = list(range(size))
    for a, b in zip(entries, entries[1:] + entries[:1]):
        permutation[a] = b
    return tuple(permutation)


def product(left, right):
    return tuple(left[i] for i in right)


def evaluate(word, x, y):
    letters = {"x": x, "X": tuple(x.index(i) for i in range(len(x))),
               "y": y, "Y": tuple(y.index(i) for i in range(len(y)))}
    result = tuple(range(len(x)))
    for letter in word:
        result = product(result, letters[letter])
    return result


def cycle_lengths(perm):
    seen = set()
    lengths = []
    for i in range(len(perm)):
        if i in seen:
            continue
        length = 0
        while i not in seen:
            seen.add(i)
            length += 1
            i = perm[i]
        lengths.append(length)
    return sorted(lengths)


def pivot_tests():
    y8 = cycle(8, tuple(range(8)))
    models = [
        (cycle(17, (16, 0, 12, 4, 8)), cycle(17, tuple(range(16)))),
        (product(cycle(8, (0, 5, 2)), cycle(8, (1, 4, 6))), y8),
        (product(cycle(8, (0, 1, 2)), cycle(8, (4, 6, 5))), y8),
    ]
    for x, y in models:
        if evaluate(PIVOT, x, y) != tuple(range(len(x))):
            raise ValueError("The representation must factor through F/⟪b₄⟫")
        yield x, y, cycle_lengths(evaluate(RELATOR, x, y))


def multiply_mod(left, right, p):
    a, b, c, d = left
    e, f, g, h = right
    return ((a*e + b*g) % p, (a*f + b*h) % p,
            (c*e + d*g) % p, (c*f + d*h) % p)


def inverse_sl2(matrix):
    a, b, c, d = matrix
    return d, -b, -c, a


def matrix_value(word, letters, p):
    value = (1, 0, 0, 1)
    for letter in word:
        value = multiply_mod(value, letters[letter], p)
    return value


def read_matrices(row, *, general_linear=False):
    p = int(row["p"])
    if p < 2 or any(p % k == 0 for k in range(2, isqrt(p) + 1)):
        raise ValueError(f"Invalid prime {p}")
    letters = {}
    for name in "xy":
        matrix = tuple(int(row[name + ij]) for ij in ("11", "12", "21", "22"))
        a, b, c, d = matrix
        det = (a*d - b*c) % p
        if det == 0 or (not general_linear and det != 1):
            raise ValueError(f"Invalid determinant for {name} at p={p}")
        letters[name] = matrix
        # The adjugate is the inverse for determinant-one input.
        factor = pow(det, -1, p)
        letters[name.upper()] = tuple(v * factor % p for v in inverse_sl2(matrix))
    return p, letters


def matrix_models(filename):
    with Path(__file__).with_name(filename).open(newline="") as source:
        for row in csv.DictReader(source):
            yield read_matrices(row)


def squared_trace(matrix, p):
    return (matrix[0] + matrix[3]) ** 2 % p


def check_changed_pivots(words):
    """Kill each b₄ w^±1 in PSL(2,p) and distinguish w from f by squared trace."""
    missing = {(word, sign) for word in words for sign in (1, -1)}
    for p, letters in matrix_models("changed_pivot_models.csv"):
        target = matrix_value(RELATOR, letters, p)
        pivot = matrix_value(PIVOT, letters, p)
        center = {(1, 0, 0, 1), (p-1, 0, 0, p-1)}
        for word in words:
            value = matrix_value(word, letters, p)
            if squared_trace(value, p) == squared_trace(target, p):
                continue
            for sign, factor in ((1, value), (-1, inverse_sl2(value))):
                if multiply_mod(pivot, factor, p) in center:
                    missing.discard((word, sign))
    if missing:
        raise ValueError(f"No changed-pivot obstruction for {sorted(missing)}")


def check_primitive_pivots(words):
    """Kill w and separate b₄ from xy^n and its inverse for every integer n."""
    remaining = set(words)
    for p, letters in matrix_models("primitive_pivot_models.csv"):
        center = {(1, 0, 0, 1), (p-1, 0, 0, p-1)}
        target = squared_trace(matrix_value(PIVOT, letters, p), p)
        power = (1, 0, 0, 1)
        while True:
            if squared_trace(multiply_mod(letters["x"], power, p), p) == target:
                raise ValueError(f"Primitive-pivot trace collision at p={p}")
            power = multiply_mod(power, letters["y"], p)
            if power in center:
                break
        remaining = {w for w in remaining if matrix_value(w, letters, p) not in center}

    # The last representation acts on 25 points, numbered from zero.
    x = (18, 8, 13, 20, 2, 6, 11, 23, 0, 16, 4, 15, 5,
         10, 22, 14, 21, 3, 19, 9, 24, 1, 17, 7, 12)
    y = (1, 2, 3, 4, 0, 11, 12, 13, 14, 10, 21, 22, 23,
         24, 20, 16, 17, 18, 19, 15, 6, 7, 8, 9, 5)
    identity = tuple(range(25))
    if sorted(x) != list(identity) or sorted(y) != list(identity):
        raise ValueError("Invalid 25-point permutation")
    pivot_type = cycle_lengths(evaluate(PIVOT, x, y))
    power = identity
    while True:
        if cycle_lengths(product(x, power)) == pivot_type:
            raise ValueError("Primitive-pivot cycle type collision")
        power = product(power, y)
        if power == identity:
            break
    if len(remaining) != 3 or any(evaluate(w, x, y) != identity for w in remaining):
        raise ValueError(f"Unexpected remaining primitive-pivot cases: {sorted(remaining)}")


def check_first_primitive(words):
    """Kill b₄ and separate each w from every x^n y by taking a certified power."""
    models = [(x, y) for x, y, _ in pivot_tests()]
    models.append((cycle(9, (0, 1, 2)), cycle(9, (1, 3, 5, 7, 2, 4, 6, 8))))
    orders = []
    for x, y in models:
        identity = tuple(range(len(x)))
        if evaluate(PIVOT, x, y) != identity:
            raise ValueError("First-intermediate detector does not kill b₄")
        powers = []
        xp = identity
        while True:
            powers.append(cycle_lengths(product(xp, y)))
            xp = product(xp, x)
            if xp == identity:
                break
        orders.append(powers)
    seen = set()
    with Path(__file__).with_name("first_primitive.csv").open(newline="") as source:
        for row in csv.DictReader(source):
            w, model, power = row["word"], int(row["model"]), int(row["power"])
            if w in seen or w not in words or not 1 <= model <= len(models) or power < 1:
                raise ValueError(f"Invalid first-intermediate certificate for {w}")
            image = evaluate(w, *models[model-1])
            packed = sum(point << (8*i) for i, point in enumerate(image))
            if int(row["image"]) != packed or any(power % k for k in cycle_lengths(image)):
                raise ValueError(f"The certified power does not kill {w}")
            if any(all(power % k == 0 for k in cycles) for cycles in orders[model-1]):
                raise ValueError(f"The certified power also kills some x^n y for {w}")
            seen.add(w)
    if seen != words:
        raise ValueError("Missing first-intermediate certificates")
    print("All 72 first words are separated from every x^n y after killing b₄.")


def projective_key(matrix, p):
    """Normalize an invertible matrix by its first nonzero entry."""
    factor = pow(next(v for v in matrix if v % p), -1, p)
    return tuple(v * factor % p for v in matrix)


def square_model(row):
    p, letters = read_matrices(row, general_linear=True)
    b = matrix_value(PIVOT, letters, p)
    xy = multiply_mod(letters["x"], letters["y"], p)

    def invariant(matrix):
        a, b, c, d = matrix
        return squared_trace(matrix, p) * pow((a*d - b*c) % p, -1, p) % p

    if invariant(b) == invariant(xy):
        raise ValueError(f"Failed to separate b₄ and xy at p={p}")
    return p, letters, multiply_mod(b, b, p)


def conjugator_prefixes(bound):
    """Each reduced word is a parent index followed by one letter. Index 0 is empty."""
    steps = []
    frontier = [(0, "")]
    for _ in range(bound):
        children = []
        for parent, last in frontier:
            for char in "xXyY":
                if char != last.swapcase():
                    steps.append((parent, char))
                    children.append((len(steps), char))
        frontier = children
    return steps


def check_square_family(words):
    identity = (1, 0, 0, 1)
    uniform = set()
    with Path(__file__).with_name("square_uniform.csv").open(newline="") as source:
        for row in csv.DictReader(source):
            p, letters, square = square_model(row)
            if projective_key(square, p) != identity:
                raise ValueError(f"b₄² survives at p={p}")
            for w in row["words"].split():
                if w not in words or w in uniform or projective_key(matrix_value(w, letters, p), p) != identity:
                    raise ValueError(f"Invalid uniform certificate for {w}")
                uniform.add(w)
    if len(uniform) != 27:
        raise ValueError("Expected 27 distinct uniform obstructions")

    with Path(__file__).with_name("square_extra_perms.csv").open(newline="") as source:
        for row in csv.DictReader(source):
            x, y = (tuple(map(int, row[key].split())) for key in ("x", "y"))
            points = tuple(range(len(x)))
            if not points or tuple(sorted(x)) != points or tuple(sorted(y)) != points:
                raise ValueError("Invalid permutation in the extra uniform certificate")
            b, c = evaluate(PIVOT, x, y), evaluate("xy", x, y)
            if product(b, b) != points or product(c, c) == points:
                raise ValueError("The permutations do not separate b₄ from xy by squaring")
            for w in row["words"].split():
                if w not in words or w in uniform or evaluate(w, x, y) != points:
                    raise ValueError(f"Invalid additional uniform certificate for {w}")
                uniform.add(w)
    if len(uniform) != 29:
        raise ValueError("Expected 29 distinct uniform obstructions in the two tables")

    steps = conjugator_prefixes(6)
    if len(steps) + 1 != 1457:
        raise ValueError("Expected 1457 reduced conjugators through length six")
    missing = {w: (1 << (len(steps) + 1)) - 1 for w in words - uniform}
    with Path(__file__).with_name("square_bounded.csv").open(newline="") as source:
        for row in csv.DictReader(source):
            p, letters, square = square_model(row)
            images = {w: projective_key(matrix_value(w, letters, p), p) for w in missing}
            hits = dict.fromkeys(images.values(), 0)
            # orbit[j] = g⁻¹ b₄² g. Appending a letter conjugates the parent's value.
            orbit = [square]
            for parent, char in steps:
                value = multiply_mod(letters[char.swapcase()], orbit[parent], p)
                orbit.append(multiply_mod(value, letters[char], p))
            for j, value in enumerate(orbit):
                key = projective_key(value, p)
                if key in hits:
                    hits[key] |= 1 << j
            for w, image in images.items():
                missing[w] &= ~hits[image]
                if not missing[w]:
                    del missing[w]
    if missing:
        raise ValueError(f"Missing bounded square obstructions for {sorted(missing)}")
    print("Square test: all g excluded for 29 words; all 72 × 1457 cases excluded through |g| = 6.")


def main():
    counts = Counter()
    failures = Counter()
    exceptional = set()
    target_factors = kernel_factors(RELATOR)
    tests = list(pivot_tests())
    for word in candidates(33):
        # Equal exponent counts of identical K factors suffice modulo [K,K].
        if kernel_factors(word) != target_factors:
            raise ValueError(f"Missing positive membership certificate for {word}")
        counts[len(word)] += 1
        if not is_conjugate_to_relator(word):
            failures[len(word)] += 1
            exceptional.add(word)
            if all(cycle_lengths(evaluate(word, x, y)) == target for x, y, target in tests):
                raise ValueError(f"No signed-conjugacy obstruction after killing b₄ for {word}")
    expected = {9: 1, 21: 2, 23: 6, 25: 5, 27: 21, 29: 27, 31: 58, 33: 239}
    if counts != expected or failures != {33: 72}:
        raise ValueError(f"Unexpected counts: {sorted(counts.items())}, {sorted(failures.items())}")
    if len(exceptional) != 72:
        raise ValueError("Expected 72 distinct exceptional words")
    check_changed_pivots(exceptional)
    check_primitive_pivots(exceptional)
    check_first_primitive(exceptional)
    check_square_family(exceptional)
    check_intermediates(exceptional, PIVOT, RELATOR, [(x, y) for x, y, _ in tests])
    print("For all 72 words, killing w separates b₄ from every signed conjugate of xy^n.")
    print("All 144 changed pivots b₄ w^±1 fail the signed-conjugacy test.")
    print("All 120 matches through length 32 are conjugate to f.")
    print("At length 33, 167 of 239 are conjugate; all 72 others fail the b₄ quotient test.")


if __name__ == "__main__":
    main()
