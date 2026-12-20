module

public import NonlinearBohrFavard.ZeroFree
public import NonlinearBohrFavard.KernelPositivity
public import NonlinearBohrFavard.ContourKernel
public import NonlinearBohrFavard.Theorem1
public import NonlinearBohrFavard.FourierEquivalence
public import NonlinearBohrFavard.SphericalGeometry
public import NonlinearBohrFavard.SubspacePerturbation

/-!
# Sharp Nonlinear Bohr–Favard Inequality and Spectral Subspace Perturbation

Root library file importing all seven modules of the Lean 4 formalization:

1. `NonlinearBohrFavard.ZeroFree`: Entireness and zero-freeness of `chiHat c` on
   `[-1, 1] × [0, ∞)` and strict negativity `Im F_c(1 + i y) < 0`.
2. `NonlinearBohrFavard.KernelPositivity`: Exact cancellation `h_y(0) = 0` and
   unimodal pointwise positivity `h_y(u) > 0` for all `u ∈ (0, π)`.
3. `NonlinearBohrFavard.ContourKernel`: Contour shift theorem, `L¹` integrability
   of `nu c`, exact moments `I_k(0)`, and strict pointwise positivity `I_k(u) > 0`
   on `(0, π)` (`I_k_pos`, `I_k_nonneg`).
4. `NonlinearBohrFavard.Theorem1`: **Theorem 1.1** (`nonlinear_bohr_favard_zero`,
   `nonlinear_bohr_favard`) and **Exact Sharpness** (`nonlinear_bohr_favard_sharp`).
5. `NonlinearBohrFavard.FourierEquivalence`: Arcsine speed equivalence
   (`spherical_speed_iff_arcsin_lipschitz`), distributional Fourier-support implication
   (**Remark 2.6**, `integral_nu_shift_eq_zero_of_fourier_support`), Theorem 1.1 directly
   from distributional Fourier support (`nonlinear_bohr_favard_fourier`), and extremizer
   Fourier support (`phiStar_fourier_support`).
6. `NonlinearBohrFavard.SphericalGeometry`: Infinite-dimensional Hilbert-space
   spherical triangle inequality (`dS_triangle`), exact projection identities
   (`norm_sub_proj_eq_max`, `sin_two_theta_algebra`), and the geodesic projection
   angle triangle inequality (`proj_angle_triangle`).
7. `NonlinearBohrFavard.SubspacePerturbation`: High-pass orthogonality of `nu c`,
   **Theorem 1.2** (`sharp_nonlinear_bdm`), **Theorem 1.3** (`sharp_nonlinear_sin2theta`),
   **Theorem 1.4** (`sharp_sp01_resolution`), off-diagonal spectral localization
   (`off_diagonal_spectral_localization`), and **Corollary 1.5** (`off_diagonal_threshold`).
-/
