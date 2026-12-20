#!/usr/bin/env python3
"""
High-precision (mpmath) numerical verification of the closed-form dual kernel
and every analytical identity in Theorem 1 (the Sharp Nonlinear Bohr-Favard Inequality).
"""

import json
import os
import mpmath as mp

mp.mp.dps = 50


def make_F(c):
    """Return F(z) = (pi/2) * (z^2 - c^2) / (z * tan(pi*z/2) - c * tan(pi*c/2))."""
    c = mp.mpf(c)
    alpha = c * mp.tan(mp.pi * c / 2)
    cos_pc2 = mp.cos(mp.pi * c / 2)

    def chi_hat(z):
        if abs(z - c) < mp.mpf("1e-12") or abs(z + c) < mp.mpf("1e-12"):
            return mp.pi / 2 + mp.sin(mp.pi * c) / (2 * c)
        if abs(z - 1) < mp.mpf("1e-12") or abs(z + 1) < mp.mpf("1e-12"):
            return 2 * cos_pc2 / (1 - c**2)
        return 2 * cos_pc2 * mp.cos(mp.pi * z / 2) * (z * mp.tan(mp.pi * z / 2) - alpha) / (z**2 - c**2)

    def F_raw(z):
        """Raw analytic formula without any z = ±1 shortcut (for non-circular F'(1) checks)."""
        return (mp.pi / 2) * (z**2 - c**2) / (z * mp.tan(mp.pi * z / 2) - alpha)

    def F(z):
        if abs(z - 1) < mp.mpf("1e-35"):
            return -mp.pi**2 * (1 - c**2) / 4 * (z - 1)
        if abs(z + 1) < mp.mpf("1e-35"):
            return mp.pi**2 * (1 - c**2) / 4 * (z + 1)
        return mp.pi * cos_pc2 * mp.cos(mp.pi * z / 2) / chi_hat(z)

    return F, F_raw, chi_hat, alpha


def eval_J_y(c, y, u):
    """Exact antiderivative of cos(pi*c/2 - c*tau) * exp((i - y)*tau) from u to pi."""
    # Let w = i - y. int cos(A - c*tau) e^{w*tau} dtau
    # = [e^{w*tau} / (w^2 + c^2)] * (w * cos(A - c*tau) - c * sin(A - c*tau))
    w = mp.mpc(-y, 1)
    A = mp.pi * c / 2
    denom = w**2 + c**2

    def antideriv(tau):
        ang = A - c * tau
        return mp.exp(w * tau) * (w * mp.cos(ang) - c * mp.sin(ang)) / denom

    return antideriv(mp.pi) - antideriv(u)


def eval_K_y(c, y):
    """Exact closed-form integral K_y = int_0^pi sin(pi*c/2 - c*u) * exp((i - y)*u) du."""
    # int sin(A - c*u) e^{w*u} du = e^{w*u} / (w^2 + c^2) * (w * sin(A - c*u) + c * cos(A - c*u))
    w = mp.mpc(-y, 1)
    A = mp.pi * c / 2
    denom = w**2 + c**2

    def antideriv(u):
        ang = A - c * u
        return mp.exp(w * u) * (w * mp.sin(ang) + c * mp.cos(ang)) / denom

    return antideriv(mp.pi) - antideriv(mp.mpf("0"))


def verify_for_c(c_str):
    c = mp.mpf(c_str)
    F, F_raw, chi_hat, alpha = make_F(c)

    # 1. Non-circular check of F'(1) = -pi^2 (1 - c^2) / 4 using raw analytic formula F_raw
    eps = mp.mpf("1e-16")
    Fp1_num = (F_raw(1 + eps) - F_raw(1 - eps)) / (2 * eps)
    Fp1_exact = -mp.pi**2 * (1 - c**2) / 4
    fp1_err = float(abs(Fp1_num - Fp1_exact))

    # 2. Check F(1+iy) * J_y(0) = (pi/2) * cos(pi*c/2) * (1 - e^{-pi*y}), h_y(0) = Im(...) = 0,
    #    and -Im F(1+iy) > 0
    max_hy0_err = mp.mpf("0")
    max_prod_err = mp.mpf("0")
    min_neg_imF = mp.inf
    for y_val in ["0.05", "0.2", "0.7", "2.0", "8.0"]:
        y = mp.mpf(y_val)
        Fy = F(mp.mpc(1, y))
        prod = Fy * eval_J_y(c, y, mp.mpf("0"))
        exact = (mp.pi / 2) * mp.cos(mp.pi * c / 2) * (1 - mp.exp(-mp.pi * y))
        max_hy0_err = max(max_hy0_err, abs(mp.im(prod)))
        max_prod_err = max(max_prod_err, abs(prod - exact))
        min_neg_imF = min(min_neg_imF, -mp.im(Fy))

    # 3. Check contour identity nu_c(t) at t = 0.5, 2.0, 5.0
    max_contour_err = mp.mpf("0")
    for t_val in ["0.5", "2.0", "5.0"]:
        t = mp.mpf(t_val)
        nu_f = mp.quad(lambda x: F(x) * mp.cos(t * x), [0, 1]) / mp.pi
        nu_c = mp.quad(lambda y: mp.im(F(mp.mpc(1, y)) * mp.exp(mp.mpc(0, t))) * mp.exp(-t * y), [0, mp.inf]) / mp.pi
        max_contour_err = max(max_contour_err, abs(nu_f - nu_c))

    # 4. Check pointwise positivity of h_y(u) on grid in (0, pi) x (0, inf)
    min_hy = mp.inf
    for y_val in ["0.05", "0.3", "1.0", "3.0", "10.0"]:
        y = mp.mpf(y_val)
        Fy = F(mp.mpc(1, y))
        for j in range(1, 20):
            u = mp.pi * j / 20
            hyu = mp.im(Fy * eval_J_y(c, y, u))
            min_hy = min(min_hy, hyu)

    # 5. Check exact L^1 norm 2 * int_0^inf r(t) dt = sin(pi*c/2) at full 50-digit precision!
    # By Tonelli and integration by parts in u (using h_y(0) = h_y(pi) = 0):
    #   int_0^pi c * h_y(u) / cos^2(pi*c/2 - c*u) du = -Im(F(1+iy) * K_y),
    # giving the exact 1D integral:
    #   2 * int_0^inf r(t) dt = -(2/pi) * int_0^inf Im(F(1+iy) * K_y) / (1 - e^{-pi*y}) dy.
    def l1_integrand(y):
        if y == 0:
            return mp.mpf("0")
        return -mp.im(F(mp.mpc(1, y)) * eval_K_y(c, y)) / (1 - mp.exp(-mp.pi * y))

    l1_norm = (2 / mp.pi) * (mp.quad(l1_integrand, [0, 1, 5]) + mp.quad(l1_integrand, [5, mp.inf]))
    target = mp.sin(mp.pi * c / 2)
    l1_err = float(abs(l1_norm - target))

    # 6. Check I_0(0) = (1/2) * cos(pi*c/2) and I_1(0) = 0 via exact contour representation
    #    and directly via Fourier nu_c (using inner closed-form integral over s)
    def nu_direct(t):
        return mp.quad(lambda x: F(x) * mp.cos(t * x), [0, 1]) / mp.pi

    I0_0 = mp.quad(lambda s: mp.cos(mp.pi * c / 2 - c * s) * nu_direct(s), [0, mp.pi])
    I1_0 = -mp.quad(lambda s: mp.cos(mp.pi * c / 2 - c * (s - mp.pi)) * nu_direct(s), [mp.pi, 2 * mp.pi])
    I0_err = float(abs(I0_0 - mp.mpf("0.5") * mp.cos(mp.pi * c / 2)))
    I1_err = float(abs(I1_0))

    return {
        "c": float(c),
        "sin_pi_c_2": float(target),
        "l1_norm_2_int_r": float(l1_norm),
        "l1_err": l1_err,
        "fp1_err": fp1_err,
        "max_hy0_err": float(max_hy0_err),
        "max_prod_err": float(max_prod_err),
        "min_neg_imF": float(min_neg_imF),
        "min_hy": float(min_hy),
        "max_contour_err": float(max_contour_err),
        "I0_0_err": I0_err,
        "I1_0_err": I1_err,
    }


def main():
    mp.mp.dps = 50
    c_list = ["0.1", "0.25", "0.5", "0.75", "0.9"]
    results = []
    print(f"{'c':>5} | {'sin(pi*c/2)':>12} | {'L1 err':>10} | {'|hy(0)|':>10} | {'prod err':>10} | {'F\'(1) err':>10} | {'I0 err':>10} | {'I1 err':>10}")
    print("-" * 98)
    for c_str in c_list:
        res = verify_for_c(c_str)
        results.append(res)
        print(
            f"{res['c']:5.2f} | {res['sin_pi_c_2']:12.8f} | {res['l1_err']:10.2e} | "
            f"{res['max_hy0_err']:10.2e} | {res['max_prod_err']:10.2e} | "
            f"{res['fp1_err']:10.2e} | {res['I0_0_err']:10.2e} | {res['I1_0_err']:10.2e}"
        )

    out_path = os.path.join(os.path.dirname(__file__), "results_theorem1.json")
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nSaved verification results to {out_path}")


if __name__ == "__main__":
    main()
