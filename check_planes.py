"""Independently recover the exceptional shapes from all collision planes."""

from collections import Counter, defaultdict
from itertools import combinations
from math import gcd

from verify import TARGETS, small_exceptional_shapes


def primitive(vector):
    divisor = gcd(*vector)
    first = next(value for value in vector if value)
    if first < 0:
        divisor = -divisor
    return tuple(value // divisor for value in vector)


def cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def main():
    # i,j,k are the multiplicities of x,y,d. Zeros fill the remaining slots.
    forms = [(i, j, k) for i in range(4) for j in range(4 - i) for k in range(4 - i - j)]
    planes = set()
    for left, right in combinations(forms, 2):
        normal = primitive(tuple(a - b for a, b in zip(left, right)))
        a, b, c = normal
        # In positive coordinates x, y-x, d-y the coefficients are as below.
        gaps = (a + b + c, b + c, c)
        if min(gaps) < 0 < max(gaps):
            planes.add(normal)

    # Restrict forms to one plane: equality iff their difference is parallel to its normal.
    generic_sizes = Counter(len({cross(p, form) for form in forms}) for p in planes)
    assert len(forms) == 20 and generic_sizes == {16: 5, 19: 15}
    shapes = defaultdict(set)
    for p, q in combinations(planes, 2):
        x, y, d = primitive(cross(p, q))
        if 0 < x < y < d:
            size = len({i * x + j * y + k * d for i, j, k in forms})
            assert size not in TARGETS
            shapes[size].add((x, y, d))
    # This generation of shapes uses no bound on their diameters.
    assert dict(shapes) == small_exceptional_shapes()
    count = sum(map(len, shapes.values()))
    assert count == 37
    print(f"{len(planes)} planes, generic sizes {dict(sorted(generic_sizes.items()))}")
    print(f"{count} distinct intersection rays; all agree with the diameter-9 enumeration.")


if __name__ == "__main__":
    main()
