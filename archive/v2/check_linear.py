"""Exact checks of the fourth-cumulant coefficient for two six-mark rulers.

Run with Python 3 and the standard library. All calculations use integers
or fractions. The parameter p=1/2 checks the identity beyond the small-p
range used for the asymptotic lower bound.
"""

from collections import Counter
from fractions import Fraction


A = frozenset({0, 1, 2, 6, 8, 11})
B = frozenset({0, 1, 6, 7, 9, 11})
D = 12  # Matrix dimension, so the largest positive lag is 11.


def coefficient(j, p):
    """Coefficient of the causal all-pass filter at index j."""
    if j < 0:
        return Fraction(0)
    if j == 0:
        return -p
    return (1 - p**2) * p**(j - 1)


def innovation_terms(marks, p):
    """Compute the weighted contribution of every signed lag from innovations."""
    terms = {}
    for h in range(1 - D, D):
        starts = [x for x in marks if x + h in marks]

        def squared_mean(u):
            products = (coefficient(x - u, p) * coefficient(x + h - u, p)
                        for x in starts)
            return (sum(products, Fraction(0)) / len(starts))**2

        # The summands vanish for u >= D. For u <= -1 both coefficient
        # indices are positive. Each step to the left gives a factor p^4.
        tail = squared_mean(-1) / (1 - p**4)
        terms[h] = (D - abs(h)) * (sum(map(squared_mean, range(D))) + tail)
    return terms


def four_point_count(marks, h, t):
    """Count parallelograms directly, including the case h=t."""
    return sum(x + h in marks and x + t in marks and x + h + t in marks
               for x in marks)


def kernel_differences(p, multiplicities):
    """Compute T_A - T_B grouped by absolute lag using the closed kernel."""
    x = p**2
    gamma = (1 - x)**3 / (1 + x)
    # Both axes cancel by homometry. Each positive h,t accounts for four
    # choices of signs, and the four marks have total span h+t.
    terms = {0: Fraction(0)}
    for h in range(1, D):
        total = Fraction(0)
        for t in range(1, D - h):
            delta = four_point_count(A, h, t) - four_point_count(B, h, t)
            total -= gamma * x**(h + t - 1) * delta
        terms[h] = 4 * (D - h) * total / multiplicities[h]**2
    return terms


def main():
    counts = Counter(y - x for x in A for y in A)
    if counts != Counter(y - x for x in B for y in B):
        raise AssertionError("The rulers are not homometric.")
    if set(counts) != set(range(1 - D, D)):
        raise AssertionError("A required lag is missing or the span is wrong.")
    print(f"d={D}, A={sorted(A)}, B={sorted(B)}")
    print("Common counts at nonnegative lags:", [counts[h] for h in range(D)])

    for p in (Fraction(1, 2), Fraction(1, 100)):
        left = innovation_terms(A, p)
        right = innovation_terms(B, p)
        direct = sum(left.values()) - sum(right.values())
        kernel = kernel_differences(p, counts)
        for h in range(D):
            signed = (h, -h) if h else (0,)
            if sum(left[j] - right[j] for j in signed) != kernel[h]:
                raise AssertionError(f"Mismatch at p={p}, absolute lag {h}")
        if direct != sum(kernel.values()) or direct >= 0:
            raise AssertionError(f"Unexpected total at p={p}")
        print(f"p={p}")
        print(f"  T_A - T_B from innovations: {direct}")
        print(f"  T_A - T_B from the kernel: {sum(kernel.values())}")
        print(f"  Exact agreement at all {D} absolute lags and in total.")


if __name__ == "__main__":
    main()
