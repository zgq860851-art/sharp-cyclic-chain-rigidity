"""Exact rational checks for the periodic exponential-chain remainder."""
from fractions import Fraction as F
from itertools import product
from random import Random


def shift(values):
    return values[1:] + values[:1]


def solve(q):
    # Compose p_i = 1-q_i - q_i p_{i+1}, then close the cycle.
    offset, slope = F(0), F(1)
    for a in reversed(q):
        offset, slope = 1 - a - a * offset, -a * slope
    p0 = offset / (1 - slope)
    successor = p0
    reversed_p = []
    for a in reversed(q):
        successor = 1 - a - a * successor
        reversed_p.append(successor)
    assert successor == p0
    return reversed_p[::-1]


def check(q, rho):
    assert all(0 <= a <= rho < 1 for a in q)
    p = solve(q)
    t = [(1 - a) / (1 + a) for a in q]
    d = [x-y for x,y in zip(p, shift(p))]
    energy = sum(t) - sum(p)
    variation = sum((a-b)**2 for a,b in zip(q, shift(q)))
    assert 4 * energy == sum(w*x*x for w,x in zip(t,d))
    for a,b,x,y in zip(q, shift(q), d, shift(d)):
        assert 2*(b-a) == (1+b)*x + b*(1+a)*y
    sharp = (1-rho) / (1+rho)**5
    assert energy >= sharp * variation
    assert (energy == 0) == (variation == 0)
    return energy / (sharp * variation) if variation else None


def main():
    rho = F(3,4)
    grid = [F(0), F(1,4), F(1,2), rho]
    count = 0
    for n in range(2,7):
        for q in product(grid, repeat=n):
            check(list(q), rho)
            count += 1
    print(f"{count} grid configurations, exact rational checks passed.")
    rng = Random(20261213)
    for _ in range(200):
        n = rng.randrange(2,20)
        cap = F(rng.randrange(1,100),100)
        check([cap*F(rng.randrange(101),100) for _ in range(n)],cap)
    print("200 seeded rational configurations passed.")
    print("N  E/(C*V), rho=3/4, triangular witnesses")
    for n in (8,32,128,512):
        c = (1-rho)/(1+rho)
        p = [c + (1-c)*F(min(i,n-i),n**2) for i in range(n)]
        q = [(1-x)/(1+y) for x,y in zip(p,shift(p))]
        floor = rho*(1-F(1,n))
        assert min(q) >= floor and max(q) <= rho
        assert p == solve(q)
        ratio = check(q,rho)
        constant = lambda r: (1-r)/(1+r)**5
        assert ratio <= F(n,n-2)*constant(floor)/constant(rho)
        print(f"{n:3}  {float(ratio):.8f}")


if __name__ == "__main__":
    main()
