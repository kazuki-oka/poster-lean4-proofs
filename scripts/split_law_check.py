from fractions import Fraction
import math

def catalan(n):
    return math.comb(2 * n, n) // (n + 1)

def gen_trees(n):
    if n == 0:
        yield None
        return
    for k in range(n):
        for l in gen_trees(k):
            for r in gen_trees(n - 1 - k):
                yield (l, r)

def size(t):
    return 0 if t is None else 1 + size(t[0]) + size(t[1])

def calc_h(t):
    left_steps = 0
    cur = t
    while cur is not None:
        l, r = cur
        if r is not None:
            cur = r
        elif l is not None:
            left_steps += 1
            cur = l
        else:
            break
    return left_steps + 1

def mbW(q, t):
    if t is None:
        return Fraction(1, 1)
    l, r = t
    ln, rn = size(l), size(r)
    return q(ln + rn + 1, ln) * mbW(q, l) * mbW(q, r)

q_bst = lambda n, k: Fraction(1, n)
q_unif = lambda n, k: Fraction(catalan(k) * catalan(n - 1 - k), catalan(n))

for n in range(1, 8):
    trees = list(gen_trees(n))
    assert sum(mbW(q_bst, t) for t in trees) == 1
    assert sum(mbW(q_unif, t) for t in trees) == 1

    e_bst = sum(mbW(q_bst, t) * (3 * n - 1 - calc_h(t)) for t in trees)
    e_unif = sum(mbW(q_unif, t) * (3 * n - 1 - calc_h(t)) for t in trees)

    closed_bst = 3 * n - 1 - sum(Fraction(1, math.factorial(m)) for m in range(1, n + 1))
    closed_unif = Fraction(3 * n) - Fraction(catalan(n + 1), catalan(n))
    assert e_bst == closed_bst
    assert e_unif == closed_unif
    print(f"n={n}: E_BST={e_bst}, E_Unif={e_unif}")
