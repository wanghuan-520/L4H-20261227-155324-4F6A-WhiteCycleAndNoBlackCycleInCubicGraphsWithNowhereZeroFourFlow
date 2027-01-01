# SPDX-License-Identifier: CC-BY-4.0
"""Exact exterior-pairing closure for specified ten-cycles.

The representation uses the actual terminal colors. Normalize the running
partial sums by starting at zero at the last edge. No symmetry quotient
or restriction to extendible intermediate words is used.
"""
from functools import lru_cache
from itertools import product
from collections import Counter
from hashlib import sha256

@lru_cache(None)
def matchings(free):
    if not free:
        return ((),)
    x = free[0]
    return tuple(((x,y),)+rest for y in free[1:] for rest in
                 matchings(tuple(z for z in free[1:] if z != y)))

def counts_of_states(word):
    partial = 0
    counts = [0]*4
    for c in word:
        partial ^= c
        counts[partial] += 1
    return tuple(counts) if not partial else None

def safe_orbit(word, delta, matching, safe):
    # Add one disjoint path at each stage to form its full Boolean orbit.
    # The empty matching contributes the unchanged word.
    possible = [word]
    for x, y in matching:
        other = []
        for old in possible:
            new = list(old)
            new[x] ^= delta
            new[y] ^= delta
            updated = tuple(new)
            if updated not in safe:
                return False
            other.append(updated)
        possible.extend(other)
    assert len(possible) == 2**len(matching)
    return True

def survives(word, safe):
    for delta in (1,2,3):
        free = tuple(i for i, c in enumerate(word) if c != delta)
        assert len(free)%2 == 0
        if not any(safe_orbit(word, delta, m, safe) for m in matchings(free)):
            return False
    return True

def run(n):
    statistics = {}
    for word in product((1,2,3), repeat=n):
        cnt = counts_of_states(word)
        if cnt is not None:
            statistics[word] = cnt
    assert len(statistics) == (3**n + 3*(-1)**n)//4
    safe = {word for word, cnt in statistics.items() if 1 not in cnt}
    print('length', n, 'all cyclic words',len(statistics))
    print('round, extendible, all-four-states, total, SHA-256 of lexicographic terminal list')
    rounds = []
    while True:
        feasible = sum(0 in statistics[w] for w in safe)
        digest = sha256(bytes(c for word in sorted(safe) for c in word)).hexdigest()
        print(len(rounds),feasible,len(safe)-feasible,len(safe),digest,flush=True)
        rounds.append(feasible)
        if not feasible: break
        later = {w for w in safe if survives(w, safe)}
        if later == safe: break
        safe=later
    return rounds

if __name__ == "__main__":
    assert matchings(()) == ((),)
    assert len(matchings(tuple(range(10)))) == 945
    assert run(10) == [963,780,300,90,0]
