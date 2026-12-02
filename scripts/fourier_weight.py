import numpy as np

from weighted_sum import omega_split_table

if __name__ == "__main__":
    print("p N measured -1/(2(p-1))")
    for p, root in ((5, 2), (13, 5), (17, 4), (29, 12)):
        for k in (15, 45):
            N = p * k
            L = N // 2
            a = np.arange(-L, L + 1)
            m = a[:, None] ** 2 + a[None, :] ** 2
            om = omega_split_table(int(m.max()))
            g = np.where(m > 0, 2.0 ** (-om[m]), 0.0)
            F = np.fft.fft2(np.fft.ifftshift(g)).real
            print(p, N, f"{F[k, (root * k) % N] / F[0, 0]:+.4f}", f"{-1 / (2 * (p - 1)):+.4f}")
