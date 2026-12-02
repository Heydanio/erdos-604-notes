import math
import sys

import numpy as np


def r2_table(M):
    r = math.isqrt(M) + 1
    a = np.arange(-r, r + 1)
    q = (a[:, None] ** 2 + a[None, :] ** 2).ravel()
    return np.bincount(q[q <= M], minlength=M + 1)


def omega_split_table(M):
    om = np.zeros(M + 1, dtype=np.int64)
    sieve = np.ones(M + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, M + 1):
        if not sieve[p]:
            continue
        sieve[p * p::p] = False
        if p % 4 == 1:
            q = p
            while q <= M:
                om[q::q] += 1
                q *= p
    return om


def average(A, L, w):
    g = np.zeros((L, L))
    g[A[:, 0], A[:, 1]] = 1
    S = 2 * L
    f = np.fft.fft2(g, s=(S, S))
    auto = np.rint(np.fft.ifft2(f * np.conj(f)).real)
    d = np.arange(S)
    d = np.where(d < L, d, d - S)
    m = d[:, None] ** 2 + d[None, :] ** 2
    return (auto * np.where(m > 0, w[m], 0.0)).sum() / len(A)


if __name__ == "__main__":
    print("L set n avg(1/r2)*sqrt(log n)/n avg(2^-Omega/4)*sqrt(log n)/n")
    for L in map(int, sys.argv[1:] or ["60", "200"]):
        M = 2 * L * L + 10
        r2, om = r2_table(M), omega_split_table(M)
        w1 = np.where(r2 > 0, 1 / np.maximum(r2, 1), 0.0)
        w2 = 2.0 ** (-om) / 4
        assert np.all(w1[1:][r2[1:] > 0] >= w2[1:][r2[1:] > 0] - 1e-12)
        box = np.array([(a, b) for a in range(L) for b in range(L)])
        nrm = (box ** 2).sum(1)
        rng = np.random.default_rng(2)
        med = np.median(om[nrm])
        sets = {
            "full": box,
            "random_half": box[rng.random(len(box)) < 0.5],
            "norm_not_0_mod_5": box[nrm % 5 != 0],
            "ideal_2+i": box[(box[:, 0] + 3 * box[:, 1]) % 5 == 0],
            "omega>=median": box[om[nrm] >= med],
            "omega>=median+1": box[om[nrm] >= med + 1],
        }
        for name, A in sets.items():
            n = len(A)
            ref = n / math.sqrt(math.log(n))
            print(L, name, n, f"{average(A, L, w1) / ref:.3f}", f"{average(A, L, w2) / ref:.3f}")
