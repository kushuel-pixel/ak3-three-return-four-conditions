"""Check the height-44 three-return conditions on short cyclic representatives."""

import csv
from collections import Counter
from pathlib import Path


def normalized_words(bound):
    """Generate least cyclic rotations of reduced words with y exponent +1.

    At position t a prefix of period p can repeat its period letter, or choose
    a larger letter and start a new period t. A necklace closes when p divides
    its length. Inverse neighbours, including across the seam, are forbidden.
    """
    alphabet = "XYxy"
    y_degree = (0, -1, 0, 1)
    digits = [0] * (bound + 1)

    def visit(t, period, degree, length):
        if abs(1 - degree) > length + 1 - t:
            return
        if t > length:
            if length % period == 0 and digits[length] != (digits[1] ^ 2):
                yield "".join(alphabet[j] for j in digits[1:length+1])
            return
        repeat = digits[t-period]
        for j in range(repeat, 4):
            if t > 1 and j == (digits[t-1] ^ 2):
                continue
            digits[t] = j
            yield from visit(t+1, period if j == repeat else t, degree+y_degree[j], length)

    for length in range(1, bound+1):
        yield from visit(1, 1, 0, length)


def necklace_counts(bound):
    """Independently count based words by endpoints and y degree, then forget the basepoint."""
    degree = (0, -1, 0, 1)
    states = Counter({(i, i, degree[i]): 1 for i in range(4)})
    counts = {}
    for length in range(1, bound + 1):
        based = sum(count for (start, end, dy), count in states.items()
                    if dy == 1 and end != (start ^ 2))
        # Degree +1 rules out proper powers, so every orbit has exactly length rotations.
        counts[length], remainder = divmod(based, length)
        if remainder:
            raise ValueError("Incomplete cyclic orbit")
        children = Counter()
        for (start, end, dy), count in states.items():
            for j in range(4):
                if j != (end ^ 2):
                    children[start, j, dy + degree[j]] += count
        states = children
    return counts


class PermutationModel:
    def __init__(self, x, y):
        self.identity = bytes(range(len(x)))
        self.letters = {}
        for letter, perm in (("x", bytes(x)), ("y", bytes(y))):
            if bytes(sorted(perm)) != self.identity:
                raise ValueError("Invalid permutation")
            inverse = bytes(perm.index(i) for i in self.identity)
            self.letters[letter] = bytes.maketrans(self.identity, perm)
            self.letters[letter.upper()] = bytes.maketrans(self.identity, inverse)

    def image(self, word):
        value = self.identity
        for letter in reversed(word):
            value = value.translate(self.letters[letter])
        return value

    def signature(self, word):
        image = self.image(word)
        seen = bytearray(len(image))
        cycles = []
        for i in self.identity:
            if seen[i]:
                continue
            size = 0
            while not seen[i]:
                seen[i] = 1
                size += 1
                i = image[i]
            cycles.append(size)
        return tuple(sorted(cycles))


def cycle(size, points):
    perm = list(range(size))
    for a, b in zip(points, points[1:] + points[:1]):
        perm[a] = b
    return tuple(perm)


def layered_model(p, size, cycles):
    """On layer j, x acts by the chosen cycle for j mod 4 raised to 2^(j//4)."""
    period = 4
    while pow(2, period//4, p) != 1:
        period += 4
    x, y = [], []
    for j in range(period):
        step = cycle(size, cycles[j % 4])
        on_layer = list(range(size))
        for _ in range(pow(2, j//4, p)):
            on_layer = [step[i] for i in on_layer]
        x.extend(j*size + i for i in on_layer)
        y.extend((j+1) % period * size + i for i in range(size))
    return PermutationModel(x, y)


LAYER_CYCLES = [
    (3, 6, [[0, 3, 1], [0, 3, 5], [0, 5, 2], [2, 0, 5]]),
    (3, 8, [[3, 0, 7], [6, 5, 2], [5, 0, 6], [0, 6, 3]]),
    (5, 8, [[3, 4, 0, 5, 6], [4, 7, 6, 3, 0], [6, 0, 2, 5, 4], [6, 4, 1, 7, 0]]),
    (7, 8, [[3, 0, 5, 6, 2, 4, 1], [0, 4, 7, 6, 1, 3, 2], [3, 0, 4, 7, 1, 6, 2], [7, 1, 3, 0, 4, 5, 6]]),
    (5, 9, [[5, 8, 6, 3, 4], [2, 4, 6, 3, 7], [5, 0, 4, 1, 2], [4, 5, 7, 2, 8]]),
    (3, 9, [[5, 4, 2], [6, 1, 2], [4, 8, 6], [3, 4, 7]]),
    (7, 10, [[3, 5, 4, 7, 1, 0, 9], [5, 0, 6, 7, 9, 1, 2], [0, 6, 9, 7, 3, 4, 5], [1, 7, 9, 6, 3, 2, 0]]),
    (5, 12, [[3, 0, 6, 7, 4], [2, 1, 6, 11, 5], [3, 0, 2, 9, 6], [11, 0, 1, 2, 8]]),
]


def outer_models(base):
    models = [PermutationModel(x, y) for x, y in base]
    models.append(PermutationModel(cycle(9, [0, 1, 2]), cycle(9, [1, 3, 5, 7, 2, 4, 6, 8])))
    for p in (5, 7, 11, 13):
        size = 4*p - 3
        y = [0]
        for j in range(4):
            for a in range(1, p):
                y.append((j+1)*(p-1)+a if j < 3 else ((p+1)//2*a) % p)
        models.append(PermutationModel(cycle(size, list(range(p))), y))
    models.append(PermutationModel(cycle(7, list(range(7))), (0, 5, 3, 4, 6, 2, 1)))
    for p, size, cycles in LAYER_CYCLES:
        models.append(layered_model(p, size, cycles))
    return models


def read_models():
    with Path(__file__).with_name("intermediate_models.csv").open(newline="") as f:
        return [PermutationModel(*(list(map(int, row[key].split())) for key in ("x", "y")))
                for row in csv.DictReader(f)]


def check_intermediates(words, pivot, relator, base):
    starts = sorted(words)
    models = outer_models(base)
    targets = []
    for model in models:
        if model.image(pivot) != model.identity:
            raise ValueError("An outer model did not kill b₄")
        mask = {}
        for i, w in enumerate([*starts, relator]):
            sig = model.signature(w)
            mask[sig] = mask.get(sig, 0) | (1 << i)
        targets.append(mask)

    terminal_bit = 1 << len(starts)
    first, last = {}, {}
    short_starts = set()
    counts = Counter()
    for word in normalized_words(16):
        counts[len(word)] += 1
        hits = 2*terminal_bit - 1
        for model, target in zip(models, targets):
            hits &= target.get(model.signature(word), 0)
            if not hits:
                break
        if hits:
            dx = word.count("x") - word.count("X")
            if hits & (terminal_bit - 1):
                first[word] = dx
                if len(word) == 10:
                    short_starts.update(w for i,w in enumerate(starts) if hits & (1 << i))
            if hits & terminal_bit:
                last[word] = dx
    if counts != Counter(necklace_counts(16)) or (sum(counts.values()), len(first), len(last)) != (395731, 64, 363):
        raise ValueError(f"Unexpected cyclic or exterior counts: {counts}, {len(first)}, {len(last)}")
    if {u for u in first if len(u) <= 10} != {"XYYXyyxxxy"}:
        raise ValueError("Unexpected first-intermediate candidate through length ten")

    if short_starts != {"xyyyyXYYxyyyyXYxYYYYXXyyyxxYYYYXY", "XyyyxxYYYYXYxyyyyXYYxyyyyXYxYYYYX"}:
        raise ValueError("Unexpected starts for the sharp length-ten example")

    # Bind the independent enumeration to the two tables used in ShortCentral.lean.
    with Path(__file__).with_name("short_intermediates.csv").open(newline="") as f:
        table = [(row["side"], row["word"]) for row in csv.DictReader(f)]
    expected_table = {("u", w) for w in first} | {("v", w) for w in last}
    if len(table) != len(expected_table) or set(table) != expected_table:
        raise ValueError("The Lean candidate tables differ from the outer survivors")

    pairs = {(u,v) for u,m in first.items() for v,n in last.items() if abs(m-n) == 1}
    primitive = {(u,n) for u,m in first.items() for n in (m-1,m+1) if n > 0 and n & (n-1) == 0}
    if len(pairs) != 5861 or len(primitive) != 54:
        raise ValueError("Unexpected number of centrally compatible exponent pairs")

    central = read_models()
    if len(central) != 170:
        raise ValueError("Expected 170 central permutation models")
    # Replay exactly the finite list checked by the Lean kernel, including the
    # chosen power that distinguishes the two fixed-point counts.
    checked = set()
    with Path(__file__).with_name("primitive_middle.csv").open(newline="") as f:
        for row in csv.DictReader(f):
            u, n = row["u"], int(row["n"])
            mid, power = int(row["model"]), int(row["power"])
            if (u, n) not in primitive or (u, n) in checked or not 0 <= mid < len(central) or power < 1:
                raise ValueError(f"Unexpected primitive certificate for {u}, {n}")
            model = central[mid]
            b_fixed = sum(k for k in model.signature(pivot) if power % k == 0)
            v_fixed = sum(k for k in model.signature("x"*n+"y") if power % k == 0)
            if model.image(u) != model.identity or b_fixed == v_fixed:
                raise ValueError(f"Invalid primitive certificate for {u}, {n}")
            checked.add((u,n))
    if checked != primitive:
        raise ValueError("Missing primitive certificate")

    # Killing u tests b against v. Killing v tests u against b.
    for model in central:
        sig = model.signature(pivot)
        words_to_test = {z for pair in pairs for z in pair}
        values = {z: model.signature(z) for z in words_to_test}
        pairs = {(u,v) for u,v in pairs
                 if not (values[u][-1] == 1 and values[v] != sig
                         or values[v][-1] == 1 and values[u] != sig)}
        if not pairs:
            break
    if pairs:
        raise ValueError(f"Middle conditions still open for {len(pairs)} short pairs")
    print("No three-return witness with both cyclic lengths ≤ 16, or with first length ≤ 16 and primitive last word.")
