import Mathlib

/-!
# The Ford–Roman tradeoff on a horizon generator

Chiral quantum energy inequality (Fewster–Hollands, central charge 1):
`∫ F g² ≥ -(1/12π) ∫ (g')²`.  With the half-sine window `g(v) = cos(π v/τ)` on
`[-τ/2, τ/2]` one has `∫ g² = τ/2` and `∫ (g')² = π²/(2τ)`.
-/

open Real MeasureTheory intervalIntegral

namespace HawkingExtremal

/-- `∫_{-τ/2}^{τ/2} cos²(π v/τ) dv = τ/2`. -/
theorem window_sq_integral {τ : ℝ} (hτ : 0 < τ) :
    ∫ v in (-τ / 2)..(τ / 2), Real.cos (π / τ * v) ^ 2 = τ / 2 := by
  have hc : π / τ ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) hc, integral_cos_sq]
  have e1 : π / τ * (τ / 2) = π / 2 := by field_simp
  have e2 : π / τ * (-τ / 2) = -(π / 2) := by field_simp
  rw [e1, e2]
  simp [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two]
  field_simp

/-- `∫_{-τ/2}^{τ/2} ((π/τ) sin(π v/τ))² dv = π²/(2τ)`. -/
theorem window_deriv_sq_integral {τ : ℝ} (hτ : 0 < τ) :
    ∫ v in (-τ / 2)..(τ / 2), (π / τ * Real.sin (π / τ * v)) ^ 2 = π ^ 2 / (2 * τ) := by
  have hc : π / τ ≠ 0 := by positivity
  have : (fun v => (π / τ * Real.sin (π / τ * v)) ^ 2)
      = fun v => (π / τ) ^ 2 * Real.sin (π / τ * v) ^ 2 := by
    funext v; ring
  rw [this, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) hc, integral_sin_sq]
  have e1 : π / τ * (τ / 2) = π / 2 := by field_simp
  have e2 : π / τ * (-τ / 2) = -(π / 2) := by field_simp
  rw [e1, e2]
  simp [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two]
  field_simp

/-- The half-sine window is the derivative-optimal choice: its value of the
Rayleigh quotient `∫(g')²/∫g²` is `(π/τ)²`. -/
theorem window_rayleigh {τ : ℝ} (hτ : 0 < τ) :
    (∫ v in (-τ / 2)..(τ / 2), (π / τ * Real.sin (π / τ * v)) ^ 2)
      / (∫ v in (-τ / 2)..(τ / 2), Real.cos (π / τ * v) ^ 2) = (π / τ) ^ 2 := by
  rw [window_deriv_sq_integral hτ, window_sq_integral hτ]
  field_simp

/-- **The cap.** If a flux `F` stays below `-D` on a window of length `τ` and obeys the
chiral quantum energy inequality for the half-sine window, then `D ≤ π/(12 τ²)`. -/
theorem flux_cap {F : ℝ → ℝ} {D τ : ℝ} (hτ : 0 < τ)
    (hF : ∀ v ∈ Set.Icc (-τ / 2) (τ / 2), F v ≤ -D)
    (hint : IntervalIntegrable (fun v => F v * Real.cos (π / τ * v) ^ 2) volume (-τ / 2) (τ / 2))
    (hQEI : -(1 / (12 * π)) * (∫ v in (-τ / 2)..(τ / 2), (π / τ * Real.sin (π / τ * v)) ^ 2)
      ≤ ∫ v in (-τ / 2)..(τ / 2), F v * Real.cos (π / τ * v) ^ 2) :
    D ≤ π / (12 * τ ^ 2) := by
  have hle : (-τ / 2) ≤ τ / 2 := by linarith
  have hmono : (∫ v in (-τ / 2)..(τ / 2), F v * Real.cos (π / τ * v) ^ 2)
      ≤ ∫ v in (-τ / 2)..(τ / 2), (-D) * Real.cos (π / τ * v) ^ 2 := by
    apply intervalIntegral.integral_mono_on hle hint
    · apply Continuous.intervalIntegrable; fun_prop
    · intro v hv
      exact mul_le_mul_of_nonneg_right (hF v hv) (sq_nonneg _)
  rw [intervalIntegral.integral_const_mul, window_sq_integral hτ] at hmono
  rw [window_deriv_sq_integral hτ] at hQEI
  have key : -(1 / (12 * π)) * (π ^ 2 / (2 * τ)) ≤ -D * (τ / 2) := le_trans hQEI hmono
  have hπ : 0 < π := Real.pi_pos
  have e : -(1 / (12 * π)) * (π ^ 2 / (2 * τ)) = -(π / (12 * τ ^ 2)) * (τ / 2) := by
    field_simp
  rw [e] at key
  have h2 : 0 < τ / 2 := by positivity
  nlinarith

/-- **Saturation by the Hawking influx.** The depth `π T²/12` obeys the cap on a window of
length `τ` exactly when `τ ≤ 1/T`, with equality at the thermal time `τ = 1/T`. -/
theorem hawking_depth_le_cap_iff {T τ : ℝ} (hT : 0 < T) (hτ : 0 < τ) :
    π * T ^ 2 / 12 ≤ π / (12 * τ ^ 2) ↔ τ ≤ 1 / T := by
  have hπ : 0 < π := Real.pi_pos
  rw [div_le_div_iff₀ (by norm_num) (by positivity), le_div_iff₀ hT]
  constructor
  · intro h
    have : (T * τ) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (T * τ - 1), mul_pos hT hτ]
  · intro h
    have h0 : 0 ≤ τ * T := by positivity
    have : (τ * T) ^ 2 ≤ 1 := by nlinarith
    nlinarith

theorem hawking_depth_eq_cap {T : ℝ} (hT : 0 < T) :
    π * T ^ 2 / 12 = π / (12 * (1 / T) ^ 2) := by
  field_simp

/-- An eternal negative flux obeying the cap for every window length vanishes. -/
theorem eternal_depth_nonpos {D : ℝ} (h : ∀ τ : ℝ, 0 < τ → D ≤ π / (12 * τ ^ 2)) : D ≤ 0 := by
  by_contra hD
  push Not at hD
  have hπ : 0 < π := Real.pi_pos
  set τ := Real.sqrt (π / (6 * D)) with hτdef
  have hpos : 0 < π / (6 * D) := by positivity
  have hτ : 0 < τ := Real.sqrt_pos.mpr hpos
  have hsq : τ ^ 2 = π / (6 * D) := Real.sq_sqrt hpos.le
  have := h τ hτ
  rw [hsq] at this
  have e : π / (12 * (π / (6 * D))) = D / 2 := by field_simp; ring
  rw [e] at this
  linarith

/-- **No Hawking radiation under the tradeoff principle.** If the Hawking influx of depth
`π T²/12` obeys the cap on every window, the temperature vanishes. -/
theorem no_hawking_under_tradeoff {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ τ : ℝ, 0 < τ → π * T ^ 2 / 12 ≤ π / (12 * τ ^ 2)) : T = 0 := by
  have := eternal_depth_nonpos h
  have hπ : 0 < π := Real.pi_pos
  have : T ^ 2 ≤ 0 := by nlinarith
  nlinarith [sq_nonneg T]

/-- Converse: zero temperature satisfies the principle on every window. -/
theorem zero_temp_obeys_tradeoff (τ : ℝ) (hτ : 0 < τ) :
    π * (0 : ℝ) ^ 2 / 12 ≤ π / (12 * τ ^ 2) := by
  have hπ : 0 < π := Real.pi_pos
  simp; positivity

/-- The equivalence in one statement. -/
theorem tradeoff_iff_zero_temp {T : ℝ} (hT : 0 ≤ T) :
    (∀ τ : ℝ, 0 < τ → π * T ^ 2 / 12 ≤ π / (12 * τ ^ 2)) ↔ T = 0 := by
  constructor
  · exact no_hawking_under_tradeoff hT
  · rintro rfl τ hτ; exact zero_temp_obeys_tradeoff τ hτ

/-- Weighted budget: the weighted absorbed energy of a window is at least `-π/(24 τ)`. -/
theorem weighted_budget {τ : ℝ} (hτ : 0 < τ) :
    -(1 / (12 * π)) * (π ^ 2 / (2 * τ)) = -(π / (24 * τ)) := by
  field_simp; ring

/-- Breach of extremality in one window: if `δM - Ω δJ ≥ -π/(24τ)` then the extremality
parameter drops by at most `(2(M²+a²)/M) π/(24τ)`. -/
theorem extremality_breach_bound {M a τ X : ℝ} (hM : 0 < M) (hX : -(π / (24 * τ)) ≤ X) :
    -(2 * (M ^ 2 + a ^ 2) / M * (π / (24 * τ))) ≤ 2 * (M ^ 2 + a ^ 2) / M * X := by
  have hk : 0 ≤ 2 * (M ^ 2 + a ^ 2) / M := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hX hk]

/-- Entropy in one window: with `T δS = δM - Ω δJ ≥ -π/(24τ)` and `T > 0`,
`δS ≥ -π/(24 τ T)`. -/
theorem entropy_window_bound {T τ dS : ℝ} (hT : 0 < T)
    (h : -(π / (24 * τ)) ≤ T * dS) : -(π / (24 * τ * T)) ≤ dS := by
  have e : -(π / (24 * τ * T)) = -(π / (24 * τ)) / T := by
    rw [neg_div, div_div]
  rw [e, div_le_iff₀ hT]
  linarith [mul_comm T dS]

/-- Over one thermal time `τ = 1/T` the bound is `π/24` nats, less than one bit. -/
theorem entropy_one_thermal_time {T : ℝ} (hT : 0 < T) :
    π / (24 * (1 / T) * T) = π / 24 ∧ π / 24 < Real.log 2 := by
  constructor
  · field_simp
  · have h1 := Real.pi_lt_d2
    have h2 := Real.log_two_gt_d9
    linarith [show π / 24 < 3.15 / 24 by linarith]

/-! ## Stationary states of the two-dimensional conformal field -/

/-- Horizon value of the anomalous part of `⟨T_vv⟩`: with `f'(r₊) = 2κ` and `f(r₊) = 0`,
`-(1/12π)(f'²/16 - f f''/8) = -κ²/(48π)`. -/
theorem anomaly_at_horizon (κ fpp : ℝ) :
    -(1 / (12 * π)) * ((2 * κ) ^ 2 / 16 - 0 * fpp / 8) = -(κ ^ 2 / (48 * π)) := by
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  field_simp; ring

/-- The thermal flux at infinity `κ²/(48π)` equals `π T²/12` with `T = κ/(2π)`. -/
theorem thermal_flux_eq (κ : ℝ) : κ ^ 2 / (48 * π) = π * (κ / (2 * π)) ^ 2 / 12 := by
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  field_simp; ring

/-- **No net evaporation.** A stationary state with outgoing constant `t_u` and incoming
constant `t_v`, regular on the future horizon (`t_u = κ²/48π`) and obeying the principle on
the horizon for every window (so the horizon influx `t_v - κ²/48π` is nonnegative), has
nonpositive net energy flux `t_u - t_v` at infinity. -/
theorem no_net_evaporation {κ tu tv : ℝ} (hreg : tu = κ ^ 2 / (48 * π))
    (hP : ∀ τ : ℝ, 0 < τ → -(tv - κ ^ 2 / (48 * π)) ≤ π / (12 * τ ^ 2)) : tu - tv ≤ 0 := by
  have := eternal_depth_nonpos hP
  linarith

/-- **Isolated hole.** With no incoming flux (`t_v = 0`) the principle forces `κ = 0`. -/
theorem isolated_forces_zero_kappa {κ : ℝ}
    (hP : ∀ τ : ℝ, 0 < τ → -((0 : ℝ) - κ ^ 2 / (48 * π)) ≤ π / (12 * τ ^ 2)) : κ = 0 := by
  have h := eternal_depth_nonpos hP
  have hπ : 0 < π := Real.pi_pos
  have h1 : κ ^ 2 / (48 * π) ≤ 0 := by linarith
  have h2 : 0 ≤ κ ^ 2 / (48 * π) := by positivity
  have h3 : κ ^ 2 = 0 := by
    have : κ ^ 2 / (48 * π) = 0 := le_antisymm h1 h2
    rcases div_eq_zero_iff.mp this with h | h
    · exact h
    · exact absurd h (by positivity)
  exact pow_eq_zero_iff (by norm_num) |>.mp h3

end HawkingExtremal
