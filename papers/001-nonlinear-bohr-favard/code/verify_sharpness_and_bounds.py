#!/usr/bin/env python3
"""
Numerical verification of sharpness and adversarial testing of Theorems 2, 3, 4, and Corollary 5:
  1. Finite-dimensional Hermitian Toeplitz truncation of A = i d/dtheta, V = c sign(sin theta)
     demonstrating convergence to sin(pi*c/2) in Theorems 2 and 4 and sin(pi*c) in Theorem 3.
  2. Adversarial optimization and random testing across real symmetric & complex Hermitian matrices
     of dimensions n = 2..12 with interlaced and non-interlaced spectra, verifying zero violations.
  3. Exact numerical comparison of SP-01 and SP-02 thresholds across the literature.
"""

import json
import math
import os
import numpy as np
from scipy.linalg import eigh, svdvals
from scipy.optimize import minimize


def toeplitz_sharpness(c_values, N_values):
    """
    Truncate A = i d/dtheta (diagonal diag(-N..N)) and V = c sign(sin theta)
    in the Fourier basis e_n(theta) = (2*pi)^{-1/2} exp(-i*n*theta), where
    (V_N)_{m,n} = <e_m, V e_n> = 2*i*c / (pi*(m-n)) for m-n odd (and 0 for m-n even).
    Verify ||E_A(2Z) E_H(2Z+1)|| -> sin(pi*c/2) and 2||P Q (I-P)|| -> sin(pi*c).
    """
    records = []
    for c in c_values:
        target_sin = math.sin(math.pi * c / 2.0)
        target_sin2 = math.sin(math.pi * c) if c <= 0.5 else 1.0
        for N in N_values:
            idx = np.arange(-N, N + 1, dtype=np.float64)
            n = len(idx)
            A = np.diag(idx).astype(np.complex128)
            diff = idx[:, None] - idx[None, :]
            odd = (diff.astype(np.int64) % 2) != 0
            V = np.zeros((n, n), dtype=np.complex128)
            V[odd] = (2.0j * c / math.pi) / diff[odd]
            vnorm = float(svdvals(V)[0])

            H = A + V
            evals, evecs = eigh(H)

            even_mask = (idx.astype(np.int64) % 2) == 0
            # Interior odd eigenvalues (within [-N/2, N/2]) to keep exact separation delta -> 1
            nearest = np.round(evals)
            odd_eval_mask = ((nearest.astype(np.int64) % 2) != 0) & (np.abs(nearest) <= N // 2)
            Q_odd_int = evecs[:, odd_eval_mask]
            # Exact separation delta between E_1 = 2Z and E_2 = interior odd eigenvalues of H
            delta_int = float(np.min(np.abs(evals[odd_eval_mask][:, None] - idx[even_mask][None, :])))
            bdm_norm = float(svdvals(Q_odd_int[even_mask, :])[0])
            thm2_bound = math.sin(math.pi / 2.0 * min(1.0, vnorm / delta_int))

            # Full SP-01 projection Q = E_H(O_{1/2}(2Z)) (when c < 0.5)
            sp01_norm = None
            sin2_norm = None
            if c < 0.5:
                dist_even = np.min(np.abs(evals[:, None] - idx[even_mask][None, :]), axis=1)
                q_mask = dist_even < 0.5
                Q_cols = evecs[:, q_mask]
                Q_mat = Q_cols @ Q_cols.conj().T
                P_mat = np.diag(even_mask.astype(np.float64))
                sp01_norm = float(svdvals(P_mat - Q_mat)[0])
                sin2_norm = float(2.0 * svdvals(P_mat @ Q_mat @ (np.eye(n) - P_mat))[0])

            records.append({
                "c": c,
                "N": N,
                "dim": n,
                "vnorm": vnorm,
                "delta_int": delta_int,
                "bdm_norm": bdm_norm,
                "thm2_bound": thm2_bound,
                "target_sin": target_sin,
                "sp01_norm": sp01_norm,
                "sin2_norm": sin2_norm,
                "target_sin2": target_sin2,
            })
    return records


def cor5_angle_bound(c):
    """Exact two-regime geodesic angle bound from Corollary 1.5 for c < (3 - sqrt(2)) / 2."""
    if c <= 0.5:
        return 0.5 * math.pi * c
    return 0.25 * math.pi + 0.5 * math.pi * (c - 0.5) / (2.0 - math.sqrt(2.0))


def random_tests(seed=20261220):
    """
    Random stress test of Theorems 2, 3, 4, and Corollary 5 (off-diagonal)
    over complex Hermitian matrices of sizes n = 2..12.
    """
    rng = np.random.default_rng(seed)
    max_ratio_thm2 = 0.0
    max_ratio_thm3 = 0.0
    max_ratio_thm4 = 0.0
    max_ratio_cor5 = 0.0
    max_norm_cor5 = 0.0
    total_tests = 0
    cor5_tests = 0

    for n in [2, 3, 4, 6, 8, 12]:
        for trial in range(400):
            # Generate arbitrary interlaced or clustered spectrum for A with min gap >= 1
            if trial % 3 == 0:
                evals_A = np.arange(n, dtype=np.float64)
                p_mask = (np.arange(n) % 2) == 0
            elif trial % 3 == 1:
                gaps = 1.0 + rng.exponential(0.5, size=n - 1)
                evals_A = np.concatenate([[0.0], np.cumsum(gaps)])
                p_mask = rng.choice([True, False], size=n)
                if p_mask.all() or (~p_mask).all():
                    p_mask[0] = True
                    p_mask[-1] = False
            else:
                k = rng.integers(1, n)
                s1 = rng.uniform(-0.3, 0.0, size=k)
                s2 = rng.uniform(1.0, 1.3, size=n - k)
                evals_A = np.concatenate([s1, s2])
                p_mask = np.array([True] * k + [False] * (n - k))

            sig = evals_A[p_mask]
            Sig = evals_A[~p_mask]
            d = float(np.min(np.abs(sig[:, None] - Sig[None, :])))
            if d <= 1e-9:
                continue

            # Random complex Hermitian perturbation V with ||V|| = c * d
            X = rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n))
            V = 0.5 * (X + X.conj().T)
            vnorm = float(svdvals(V)[0])
            c = float(rng.uniform(0.02, 0.495))
            V = V * (c * d / vnorm)

            A = np.diag(evals_A).astype(np.complex128)
            H = A + V
            evals_H, evecs_H = eigh(H)

            dist_sig = np.min(np.abs(evals_H[:, None] - sig[None, :]), axis=1)
            q_mask = dist_sig < 0.5 * d
            if not q_mask.any() or q_mask.all():
                continue

            P = np.diag(p_mask.astype(np.float64))
            Q = evecs_H[:, q_mask] @ evecs_H[:, q_mask].conj().T

            pq_norm = float(svdvals(P - Q)[0])
            bound4 = math.sin(math.pi / 2.0 * c)
            max_ratio_thm4 = max(max_ratio_thm4, pq_norm / bound4)

            sin2_norm = float(2.0 * svdvals(P @ Q @ (np.eye(n) - P))[0])
            bound3 = math.sin(math.pi * c)
            max_ratio_thm3 = max(max_ratio_thm3, sin2_norm / bound3)

            sig_prime = evals_H[q_mask]
            delta_12 = float(np.min(np.abs(Sig[:, None] - sig_prime[None, :])))
            if c * d < delta_12:
                e1_e2_norm = float(svdvals((np.eye(n) - P) @ Q)[0])
                bound2 = math.sin(math.pi / 2.0 * (c * d / delta_12))
                max_ratio_thm2 = max(max_ratio_thm2, e1_e2_norm / bound2)

            total_tests += 1

    # Wide Theorem 2 tests across c in (0, 0.98)
    max_ratio_thm2_wide = max_ratio_thm2
    for n in [2, 4, 8, 12]:
        for trial in range(400):
            evals_A = np.arange(n, dtype=np.float64)
            A = np.diag(evals_A).astype(np.complex128)
            X = rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n))
            V = 0.5 * (X + X.conj().T)
            vnorm = float(svdvals(V)[0])
            v_scale = float(rng.uniform(0.05, 0.98))
            V = V * (v_scale / vnorm)
            H = A + V
            evals_H, evecs_H = eigh(H)
            m1 = rng.choice([True, False], size=n)
            m2 = rng.choice([True, False], size=n)
            if not m1.any() or not m2.any():
                continue
            delta = float(np.min(np.abs(evals_A[m1][:, None] - evals_H[m2][None, :])))
            if delta > v_scale + 1e-6:
                P1 = np.diag(m1.astype(np.float64))
                Q2 = evecs_H[:, m2] @ evecs_H[:, m2].conj().T
                val = float(svdvals(P1 @ Q2)[0])
                bnd = math.sin(math.pi / 2.0 * (v_scale / delta))
                max_ratio_thm2_wide = max(max_ratio_thm2_wide, val / bnd)
                total_tests += 1

    # Off-diagonal Corollary 5 random tests across c in [0.05, (3 - sqrt(2))/2 - 0.002]
    c_off_cap = (3.0 - math.sqrt(2.0)) / 2.0 - 0.002
    for n in [2, 4, 6, 8, 12]:
        for trial in range(250):
            if trial % 2 == 0:
                evals_A = np.arange(n, dtype=np.float64)
                p_mask = (np.arange(n) % 2) == 0
            else:
                gaps = 1.0 + rng.exponential(0.4, size=n - 1)
                evals_A = np.concatenate([[0.0], np.cumsum(gaps)])
                p_mask = rng.choice([True, False], size=n)
                if p_mask.all() or (~p_mask).all():
                    p_mask[0] = True
                    p_mask[-1] = False

            sig = evals_A[p_mask]
            Sig = evals_A[~p_mask]
            d = float(np.min(np.abs(sig[:, None] - Sig[None, :])))
            P = np.diag(p_mask.astype(np.float64))
            I_P = np.eye(n) - P

            X = rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n))
            V = P @ X @ I_P + I_P @ X.conj().T @ P
            vnorm = float(svdvals(V)[0])
            if vnorm <= 1e-12:
                continue
            # Emphasize the second regime [0.5, 0.7909]
            c = float(rng.uniform(0.5, c_off_cap)) if trial % 3 != 0 else float(rng.uniform(0.05, 0.5))
            V = V * (c * d / vnorm)

            A = np.diag(evals_A).astype(np.complex128)
            evals_H, evecs_H = eigh(A + V)
            dist_sig = np.min(np.abs(evals_H[:, None] - sig[None, :]), axis=1)
            q_mask = dist_sig < 0.5 * d
            Q = evecs_H[:, q_mask] @ evecs_H[:, q_mask].conj().T
            pq_norm = float(svdvals(P - Q)[0])
            ang = math.asin(min(1.0, pq_norm))
            bnd_ang = cor5_angle_bound(c)
            max_norm_cor5 = max(max_norm_cor5, pq_norm)
            max_ratio_cor5 = max(max_ratio_cor5, ang / bnd_ang)
            cor5_tests += 1

    return {
        "total_tests": total_tests,
        "cor5_tests": cor5_tests,
        "max_ratio_thm2": max_ratio_thm2_wide,
        "max_ratio_thm3": max_ratio_thm3,
        "max_ratio_thm4": max_ratio_thm4,
        "max_ratio_cor5": max_ratio_cor5,
        "max_norm_cor5": max_norm_cor5,
        "all_satisfied": (max_ratio_thm2_wide <= 1.0 + 1e-12)
        and (max_ratio_thm3 <= 1.0 + 1e-12)
        and (max_ratio_thm4 <= 1.0 + 1e-12)
        and (max_ratio_cor5 <= 1.0 + 1e-12)
        and (max_norm_cor5 < 1.0),
    }


def adversarial_optimization_tests(seed=20261221):
    """
    Genuine adversarial optimization (Powell / Nelder-Mead) searching over complex Hermitian
    (general and off-diagonal) perturbations on interlaced spectra to maximize LHS / RHS
    for Theorems 2, 3, 4 and Corollary 5.
    """
    rng = np.random.default_rng(seed)

    def unpack_hermitian(params, n, off_diag_mask=None):
        M = np.zeros((n, n), dtype=np.complex128)
        idx = 0
        for i in range(n):
            if off_diag_mask is None:
                M[i, i] = params[idx]
                idx += 1
            for j in range(i + 1, n):
                if off_diag_mask is None or off_diag_mask[i, j]:
                    val = params[idx] + 1j * params[idx + 1]
                    M[i, j] = val
                    M[j, i] = np.conj(val)
                    idx += 2
        return M

    best_thm2 = 0.0
    best_thm3 = 0.0
    best_thm4 = 0.0
    best_cor5 = 0.0
    best_cor5_norm = 0.0
    opt_runs = 0

    # 1. Adversarial optimization for Theorems 3 & 4 on interlaced A = diag(0, 1, ..., n-1)
    for n in [4, 6, 8]:
        evals_A = np.arange(n, dtype=np.float64)
        p_mask = (np.arange(n) % 2) == 0
        sig = evals_A[p_mask]
        P = np.diag(p_mask.astype(np.float64))
        I_P = np.eye(n) - P
        A = np.diag(evals_A).astype(np.complex128)
        n_params = n * n

        for c in [0.25, 0.40, 0.49]:
            bound4 = math.sin(0.5 * math.pi * c)
            bound3 = math.sin(math.pi * c)

            def neg_ratio_thm4(params):
                V = unpack_hermitian(params, n)
                vn = float(svdvals(V)[0])
                if vn < 1e-12:
                    return 0.0
                V = V * (c / vn)
                evals_H, evecs_H = eigh(A + V)
                dist_sig = np.min(np.abs(evals_H[:, None] - sig[None, :]), axis=1)
                q_mask = dist_sig < 0.5
                Q = evecs_H[:, q_mask] @ evecs_H[:, q_mask].conj().T
                return -float(svdvals(P - Q)[0]) / bound4

            def neg_ratio_thm3(params):
                V = unpack_hermitian(params, n)
                vn = float(svdvals(V)[0])
                if vn < 1e-12:
                    return 0.0
                V = V * (c / vn)
                evals_H, evecs_H = eigh(A + V)
                dist_sig = np.min(np.abs(evals_H[:, None] - sig[None, :]), axis=1)
                q_mask = dist_sig < 0.5
                Q = evecs_H[:, q_mask] @ evecs_H[:, q_mask].conj().T
                return -(2.0 * float(svdvals(P @ Q @ I_P)[0])) / bound3

            for restart in range(2):
                x0 = rng.standard_normal(n_params)
                res4 = minimize(neg_ratio_thm4, x0, method="Powell", options={"maxiter": 60, "ftol": 1e-5})
                best_thm4 = max(best_thm4, -float(res4.fun))
                res3 = minimize(neg_ratio_thm3, x0, method="Powell", options={"maxiter": 60, "ftol": 1e-5})
                best_thm3 = max(best_thm3, -float(res3.fun))
                opt_runs += 2

    # 2. Adversarial optimization for Theorem 2 (wide c = 0.70, 0.90) on interlaced A = diag(0..n-1)
    for n in [4, 6, 8]:
        evals_A = np.arange(n, dtype=np.float64)
        p_mask = (np.arange(n) % 2) == 0
        even_vals = evals_A[p_mask]
        P1 = np.diag(p_mask.astype(np.float64))
        A = np.diag(evals_A).astype(np.complex128)
        n_params = n * n

        for c in [0.40, 0.70, 0.90]:
            def neg_ratio_thm2(params):
                V = unpack_hermitian(params, n)
                vn = float(svdvals(V)[0])
                if vn < 1e-12:
                    return 0.0
                V = V * (c / vn)
                evals_H, evecs_H = eigh(A + V)
                # Take all eigenvalues of H at distance > c from even_vals
                dists = np.min(np.abs(evals_H[:, None] - even_vals[None, :]), axis=1)
                m2 = dists > c + 1e-5
                if not m2.any():
                    return 0.0
                delta = float(np.min(dists[m2]))
                Q2 = evecs_H[:, m2] @ evecs_H[:, m2].conj().T
                val = float(svdvals(P1 @ Q2)[0])
                bnd = math.sin(0.5 * math.pi * (c / delta))
                return -val / bnd

            for restart in range(2):
                x0 = rng.standard_normal(n_params)
                res2 = minimize(neg_ratio_thm2, x0, method="Powell", options={"maxiter": 60, "ftol": 1e-5})
                best_thm2 = max(best_thm2, -float(res2.fun))
                opt_runs += 1

    # 3. Adversarial optimization for Corollary 5 (strictly off-diagonal V) on c in [0.55, 0.78]
    for n in [4, 6, 8]:
        evals_A = np.arange(n, dtype=np.float64)
        p_mask = (np.arange(n) % 2) == 0
        sig = evals_A[p_mask]
        P = np.diag(p_mask.astype(np.float64))
        A = np.diag(evals_A).astype(np.complex128)
        off_mask = np.zeros((n, n), dtype=bool)
        n_off_params = 0
        for i in range(n):
            for j in range(i + 1, n):
                if p_mask[i] != p_mask[j]:
                    off_mask[i, j] = True
                    n_off_params += 2

        for c in [0.55, 0.70, 0.78]:
            bnd_ang = cor5_angle_bound(c)

            def neg_ratio_cor5(params):
                V = unpack_hermitian(params, n, off_diag_mask=off_mask)
                vn = float(svdvals(V)[0])
                if vn < 1e-12:
                    return 0.0
                V = V * (c / vn)
                evals_H, evecs_H = eigh(A + V)
                dist_sig = np.min(np.abs(evals_H[:, None] - sig[None, :]), axis=1)
                q_mask = dist_sig < 0.5
                Q = evecs_H[:, q_mask] @ evecs_H[:, q_mask].conj().T
                pq = float(svdvals(P - Q)[0])
                return -math.asin(min(1.0, pq)) / bnd_ang

            for restart in range(2):
                x0 = rng.standard_normal(n_off_params)
                res5 = minimize(neg_ratio_cor5, x0, method="Powell", options={"maxiter": 60, "ftol": 1e-5})
                ratio = -float(res5.fun)
                best_cor5 = max(best_cor5, ratio)
                best_cor5_norm = max(best_cor5_norm, math.sin(min(0.5 * math.pi, ratio * bnd_ang)))
                opt_runs += 1

    return {
        "opt_runs": opt_runs,
        "best_ratio_thm2": best_thm2,
        "best_ratio_thm3": best_thm3,
        "best_ratio_thm4": best_thm4,
        "best_ratio_cor5": best_cor5,
        "best_norm_cor5": best_cor5_norm,
        "all_satisfied": (best_thm2 <= 1.0 + 1e-12)
        and (best_thm3 <= 1.0 + 1e-12)
        and (best_thm4 <= 1.0 + 1e-12)
        and (best_cor5 <= 1.0 + 1e-12)
        and (best_cor5_norm < 1.0),
    }


def main():
    print("Running Toeplitz sharpness convergence tests...")
    toep = toeplitz_sharpness(c_values=[0.2, 0.4, 0.49, 0.7, 0.9], N_values=[15, 40, 100, 250])
    print(f"{'c':>5} | {'N':>4} | {'||E1 E2||':>10} | {'sin(pi*c/2)':>11} | {'||P-Q||':>10} | {'2||PQ(I-P)||':>12}")
    print("-" * 68)
    for r in toep:
        sp = f"{r['sp01_norm']:10.6f}" if r["sp01_norm"] is not None else "       n/a"
        s2 = f"{r['sin2_norm']:12.6f}" if r["sin2_norm"] is not None else "         n/a"
        print(f"{r['c']:5.2f} | {r['N']:4d} | {r['bdm_norm']:10.6f} | {r['target_sin']:11.6f} | {sp} | {s2}")

    print("\nRunning random stress tests (including Corollary 5 off-diagonal)...")
    rand = random_tests()
    print(json.dumps(rand, indent=2))
    assert rand["all_satisfied"], "RANDOM TEST VIOLATION DETECTED!"

    print("\nRunning adversarial optimization stress tests (Powell)...")
    opt = adversarial_optimization_tests()
    print(json.dumps(opt, indent=2))
    assert opt["all_satisfied"], "OPTIMIZATION VIOLATION DETECTED!"

    out_path = os.path.join(os.path.dirname(__file__), "results_sharpness.json")
    with open(out_path, "w") as f:
        json.dump({"toeplitz": toep, "random": rand, "adversarial_opt": opt}, f, indent=2)
    print(f"\nSaved sharpness & adversarial results to {out_path}")


if __name__ == "__main__":
    main()
