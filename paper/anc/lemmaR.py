# Lemma (i) (majorisation), Section 6: with chains X1 (t1 vertices), X2 (t2), Y (t = t1+t2), chain values
# X_{r,i} = i(n - 2 t_r + i - 1), split points p_r and M_r = t_r - p_r, K = n - 2t - 2 >= 0:
#   sum_{i>p1+p2} Y_i - sum_{i>p1} X1_i - sum_{i>p2} X2_i = M1 p2^2 + M2 p1^2 + K M1 M2 + (1+K)(p2 M1 + p1 M2).
# Checked symbolically and, as a sanity check, numerically against direct summation.
import itertools
import sympy as sp

p1, p2, M1, M2, K, i = sp.symbols('p1 p2 M1 M2 K i', integer=True, nonnegative=True)


def X(n, t, j):
    return j * (n - 2 * t + j - 1)


t1, t2 = p1 + M1, p2 + M2
n = 2 * (t1 + t2) + 2 + K
tail = lambda t, p: sp.summation(X(n, t, i), (i, p + 1, t))
lhs = tail(t1 + t2, p1 + p2) - tail(t1, p1) - tail(t2, p2)
rhs = M1 * p2**2 + M2 * p1**2 + K * M1 * M2 + (1 + K) * (p2 * M1 + p1 * M2)
assert sp.expand(lhs - rhs) == 0

count = 0
for a1, a2, b1, b2, k in itertools.product(range(5), range(5), range(5), range(5), range(4)):
    T1, T2 = a1 + b1, a2 + b2
    N = 2 * (T1 + T2) + 2 + k
    direct = (sum(X(N, T1 + T2, j) for j in range(a1 + a2 + 1, T1 + T2 + 1))
              - sum(X(N, T1, j) for j in range(a1 + 1, T1 + 1))
              - sum(X(N, T2, j) for j in range(a2 + 1, T2 + 1)))
    assert direct == b1 * a2**2 + b2 * a1**2 + k * b1 * b2 + (1 + k) * (a2 * b1 + a1 * b2)
    count += 1
print('Lemma (i) identity verified symbolically and on', count, 'numerical cases.')
