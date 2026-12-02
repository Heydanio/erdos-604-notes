import itertools
import math
import sys

import numpy as np


def embeddings(m):
    units = [j for j in range(1, m) if math.gcd(j, m) == 1]
    phi = len(units)
    half = [j for j in units if 2 * j < m]
    return phi, np.array([[np.exp(2j * np.pi * j * k / m) for k in range(phi)] for j in half])


def distinct(diffs, z):
    return len(np.unique(np.round(np.abs(diffs @ z.T) ** 2, 6), axis=0))


def run(m, M, sample):
    phi, z = embeddings(m)
    pts = np.array(list(itertools.product(range(-M, M + 1), repeat=phi)))
    n = len(pts)
    rng = np.random.default_rng(0)
    idx = np.arange(n) if sample >= n else rng.choice(n, sample, replace=False)
    best = max(distinct(np.delete(pts, i, 0) - pts[i], z) for i in idx)
    ref = n / math.sqrt(math.log(n))
    kind = "all" if len(idx) == n else "sample"
    print(m, M, n, f"{len(idx)}({kind})", best, f"{best / n:.3f}", f"{best / ref:.3f}")


def total(M):
    _, z = embeddings(5)
    r = range(-2 * M, 2 * M + 1)
    d = np.array(list(itertools.product(r, repeat=4)))
    n = (2 * M + 1) ** 4
    t = distinct(d[np.any(d != 0, axis=1)], z)
    print("total", 5, M, n, t, f"{t / n:.3f}", f"{t * math.sqrt(math.log(n)) / n:.3f}")


if __name__ == "__main__":
    print("m M n pins max_pin max_pin/n max_pin/(n/sqrt(log n))")
    for spec in sys.argv[1:] or ["5:2:100000", "7:1:100000", "9:1:100000", "5:4:200", "11:1:100"]:
        run(*map(int, spec.split(":")))
    for M in (2, 4, 6, 8, 10):
        total(M)
