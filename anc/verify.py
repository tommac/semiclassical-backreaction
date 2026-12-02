#!/usr/bin/env python3
"""Pure Python standard-library exact rational & 110-digit Decimal check for semiclassical-backreaction."""
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 115

# 1. Exact closed-form planar trajectory F(T) = 1 + 4*Lambda*T - T^2, U(T) = T - 2*Lambda*T/(1+T)
for lam in [Fraction(1, 4), Fraction(1, 2), Fraction(2, 1)]:
    for T in [Fraction(0, 1), Fraction(1, 3), Fraction(3, 2)]:
        F = 1 + 4 * lam * T - T * T
        U = T - (2 * lam * T) / (1 + T)
        # Check exact invariant (sqrt(F + U^2) + U = 1 + T) <=> F + U^2 == (1 + T - U)^2
        assert F + U * U == (1 + T - U) ** 2

# 2. Universal horizon-crossing speed floor at Lambda = 1/2 and stress ceiling (3 - 2*sqrt(2))/(4*sqrt(3)) < 1/40
s2 = Decimal(2).sqrt()
s3 = Decimal(3).sqrt()
for lam_d in [Decimal("0.05"), Decimal("0.25"), Decimal("0.5"), Decimal("1.0"), Decimal("5.0")]:
    w_norm = (1 + 2 * lam_d + (1 + 4 * lam_d * lam_d).sqrt()) / (2 * lam_d.sqrt())
    assert w_norm >= (s2 + 1) - Decimal("1e-105")
stress_ceil = (3 - 2 * s2) / (4 * s3)
assert stress_ceil < Decimal(1) / Decimal(40)

# 3. Reflecting Riccati threshold Lambda_crit = delta / (4*(1 + delta)) at delta = 1/10 => 1/44
delta = Fraction(1, 10)
assert delta / (4 * (1 + delta)) == Fraction(1, 44)
print(f"[OK] semiclassical-backreaction stdlib verification passed: stress_ceiling={stress_ceil:.8f} < 0.025.")
