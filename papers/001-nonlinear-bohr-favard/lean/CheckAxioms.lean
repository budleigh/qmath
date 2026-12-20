module

import NonlinearBohrFavard

/-!
Axiom audit for all main theorems in the `NonlinearBohrFavard` library.
Every `#print axioms` output must depend ONLY on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) — ZERO `sorryAx`, ZERO custom axioms.
-/

open NonlinearBohrFavard

#print axioms chiHat_ne_zero_half_strip
#print axioms neg_im_F_one_add_I_mul_pos
#print axioms h_y_zero
#print axioms h_y_pos
#print axioms nu_eq_contour
#print axioms integrable_nu
#print axioms I_k_zero
#print axioms I_k_pos
#print axioms I_k_nonneg
#print axioms nonlinear_bohr_favard_zero
#print axioms nonlinear_bohr_favard
#print axioms nonlinear_bohr_favard_sharp
#print axioms spherical_speed_iff_arcsin_lipschitz
#print axioms integral_nu_shift_eq_zero_of_fourier_support
#print axioms nonlinear_bohr_favard_fourier
#print axioms phiStar_fourier_support
#print axioms dS_triangle
#print axioms norm_sub_proj_eq_max
#print axioms sin_two_theta_algebra
#print axioms proj_angle_triangle
#print axioms integral_nu_mul_cos_eq_zero
#print axioms integral_nu_mul_cexp_re_eq_zero
#print axioms sharp_nonlinear_bdm
#print axioms sharp_nonlinear_sin2theta
#print axioms sharp_sp01_resolution
#print axioms off_diagonal_spectral_localization
#print axioms off_diagonal_threshold
