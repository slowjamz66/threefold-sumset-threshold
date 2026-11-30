"""Check the path witnesses and replay the twelve-colour prefix obstruction."""
import json
from pathlib import Path


def check(row):
    k, radii, groups = row["k"], row["radius"], row["group"]
    n = len(radii)
    if len(groups) != n or n < k or any(type(a) is not int or not 1 <= a <= k
                                       for a in radii + groups):
        raise ValueError(f"invalid labels for k={k}")
    for i in range(n):
        for j in range(i):
            if radii[i] == radii[j] and i - j <= radii[i]:
                raise ValueError(f"packing fails for k={k} at {j}, {i}")
    for x in range(n):
        covered = {groups[i] for i in range(n) if abs(x - i) <= radii[i]}
        if len(covered) != k:
            raise ValueError(f"coverage fails for k={k} at {x}")
    print(f"k={k:2}, n={n:2}: all spacing and group coverage checks passed")


def enough_centres(prefix):
    """Every group needs a distinct possible centre covering each tested x."""
    size = len(prefix)
    for x in range(min(12, size)):
        left = sum(i + r >= x for i, r in enumerate(prefix[:x]))
        # To the right of x, each radius r supplies at most one centre.
        # If [x, x+r] lies in the prefix, that radius must occur there.
        right = sum(x + r >= size or r in prefix[x:x + r + 1]
                    for r in range(1, 13))
        if left + right < 12:
            return False
    return True


def check_twelve():
    prefixes = [()]
    counts = [len(prefixes)]
    for position in range(13):
        # When the path has exactly twelve vertices, pad position 12 with 0.
        radii = range(1 if position < 12 else 0, 13)
        children = []
        for prefix in prefixes:
            for r in radii:
                if r and r in prefix[-r:]:
                    continue
                child = prefix + (r,)
                if enough_centres(child):
                    children.append(child)
        prefixes = children
        counts.append(len(prefixes))
    if prefixes:
        raise ValueError("a length-13 prefix survived")
    print("prefix counts at lengths 0 through 13:", *counts)


if __name__ == "__main__":
    rows = json.loads(Path(__file__).with_name("witnesses.json").read_text())
    if [row["k"] for row in rows] != list(range(1, 12)):
        raise ValueError("expected one witness for each k from 1 through 11")
    for row in rows:
        check(row)
    check_twelve()
