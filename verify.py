"""Reproduce the finite tables and the exact separation in the proof."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb, gcd


TARGETS = (20, 19, 16)


def sumset_size(points):
    return len({sum(triple) for triple in combinations_with_replacement(points, 3)})


def small_exceptional_shapes():
    """Primitive ordered shapes up to diameter 9, grouped by sumset size."""
    shapes = defaultdict(set)
    for diameter in range(3, 10):
        for x, y in combinations(range(1, diameter), 2):
            if gcd(x, y, diameter) == 1:
                size = sumset_size((0, x, y, diameter))
                if size not in TARGETS:
                    shapes[size].add((x, y, diameter))
    return dict(shapes)


def main():
    shapes = small_exceptional_shapes()
    expected_diameters = {
        10: {3: 1},
        12: {4: 2},
        13: {4: 1},
        14: {5: 5},
        15: {6: 6},
        17: {6: 2, 7: 4},
        18: {7: 2, 8: 4, 9: 10},
    }
    actual_diameters = {
        size: Counter(d for _, _, d in entries) for size, entries in shapes.items()
    }
    assert actual_diameters == expected_diameters
    print("size | primitive diameters (diameter: count) | sum of 1/(2D)")
    coefficients = {}
    for size, counts in sorted(actual_diameters.items()):
        coefficients[size] = sum(Fraction(count, 2 * d) for d, count in counts.items())
        print(size, dict(sorted(counts.items())), coefficients[size], sep=" | ")
    upper = max(coefficients.values())
    assert upper == Fraction(239, 252)

    # This count uses the original four-element subsets; no ray formula is used.
    expected_rows = {
        15: (92, 418, 449, 106),
        16: (166, 596, 581, 124),
        17: (278, 804, 743, 146),
    }
    print("\nq | F(20) | F(19) | F(16) | largest outsider")
    for q, expected in expected_rows.items():
        counts = Counter(sumset_size(a) for a in combinations(range(1, q + 1), 4))
        assert sum(counts.values()) == comb(q, 4)
        largest_outsider = max(count for size, count in counts.items() if size not in TARGETS)
        row = tuple(counts[size] for size in TARGETS) + (largest_outsider,)
        assert row == expected and counts[18] == largest_outsider
        print(q, *row, sep=" | ")
        if q == 17:
            lower = Fraction(min(counts[size] for size in TARGETS), q * q)
            assert lower > upper
            print(f"\nUniform separation for q >= 17: {lower} > {upper}")


if __name__ == "__main__":
    main()
