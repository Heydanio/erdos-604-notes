import math
import sys

import numpy as np


def square_form(d):
    return d[:, 0] ** 2 + d[:, 1] ** 2


def triangular_form(d):
    return d[:, 0] ** 2 + d[:, 0] * d[:, 1] + d[:, 1] ** 2


def max_pin(points, form):
    best = 0
    for p in points:
        q = form(points - p)
        best = max(best, len(np.unique(q[q != 0])))
    return best


def square(k):
    return np.array([(a, b) for a in range(k) for b in range(k)])


def disk(n, form):
    r = int(2 * math.sqrt(n)) + 3
    pts = np.array([(a, b) for a in range(-r, r + 1) for b in range(-r, r + 1)])
    order = np.lexsort((pts[:, 1], pts[:, 0], form(pts)))
    return pts[order[:n]]


if __name__ == "__main__":
    print("n square_grid square_disk triangular_disk n/sqrt(log n)")
    for k in map(int, sys.argv[1:] or ["10", "20", "40", "60"]):
        n = k * k
        print(n, max_pin(square(k), square_form), max_pin(disk(n, square_form), square_form),
              max_pin(disk(n, triangular_form), triangular_form),
              round(n / math.sqrt(math.log(n)), 1))
