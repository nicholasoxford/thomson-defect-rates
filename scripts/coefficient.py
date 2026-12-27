"""Numerical check on ordered-energy normalization only. No role in any proof."""
from math import erfc, exp, fsum, pi, sqrt


def estimate(radius):
    # Q >= (a^2+b^2)/2. The max-norm shell k has 8k sites, and its
    # summand integral is at most exp(-u*k^2)/(u*k^2), u = pi/sqrt(3).
    terms = []
    for a in range(-radius, radius + 1):
        for b in range(-radius, radius + 1):
            if a or b:
                d2 = 2 * (a*a + a*b + b*b) / sqrt(3)
                terms.append(erfc(sqrt(pi*d2)) / sqrt(d2))
    k = radius + 1
    u = pi / sqrt(3)
    tail = 8 * exp(-u*k*k) / (sqrt(pi) * u * k * (1 - exp(-u*(2*k+1))))
    return (2 - fsum(terms)) / sqrt(pi), tail


if __name__ == "__main__":
    print("square radius | coefficient | truncation bound (excludes roundoff)")
    for r in (1, 2, 3, 4, 6):
        value, bound = estimate(r)
        print(f"{r:13} | {value:.15f} | {bound:.3e}")
