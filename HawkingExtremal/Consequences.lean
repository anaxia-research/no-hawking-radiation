import Mathlib

/-!
# Physics without Hawking radiation

Algebraic and analytic cores of the consequences section: the spider-arm clutch
on the horizon, entropy budgets of evaporation, heat capacity, the attractor
rates, superradiant drift and the effective string.
-/

open Real

namespace HawkingExtremal

/-! ## The spider-arm clutch on the horizon -/

/-- The cap on the `n`-th dyadic arm falls fourfold per arm. -/
theorem clutch_bound {τ₀ : ℝ} (hτ : 0 < τ₀) (n : ℕ) :
    π / (12 * (2 ^ n * τ₀) ^ 2) = (π / (12 * τ₀ ^ 2)) / 4 ^ n := by
  have h4 : (4 : ℝ) ^ n = (2 ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4]
  have : (0 : ℝ) < 2 ^ n := by positivity
  field_simp

/-- The budget of the `n`-th arm halves per arm. -/
theorem clutch_budget_arm {τ₀ : ℝ} (hτ : 0 < τ₀) (n : ℕ) :
    π / (12 * (2 ^ n * τ₀) ^ 2) * (2 ^ n * τ₀) = (π / (12 * τ₀)) / 2 ^ n := by
  have : (0 : ℝ) < 2 ^ n := by positivity
  field_simp

/-- The whole dyadic mesh holds the finite budget `π/(6 τ₀)`. -/
theorem clutch_budget_sum {τ₀ : ℝ} (hτ : 0 < τ₀) :
    HasSum (fun n : ℕ => π / (12 * (2 ^ n * τ₀) ^ 2) * (2 ^ n * τ₀)) (π / (6 * τ₀)) := by
  have h := hasSum_geometric_two' (π / (6 * τ₀))
  convert h using 1
  funext n
  rw [clutch_budget_arm hτ n]
  congr 1
  field_simp
  ring

/-- The Hawking gate is trapped on the `n`-th arm iff `2^n τ₀ T ≤ 1`. -/
theorem clutch_trap_iff {τ₀ T : ℝ} (hτ : 0 < τ₀) (hT : 0 < T) (n : ℕ) :
    π * T ^ 2 / 12 ≤ π / (12 * (2 ^ n * τ₀) ^ 2) ↔ 2 ^ n * τ₀ * T ≤ 1 := by
  have h2 : (0 : ℝ) < 2 ^ n * τ₀ := by positivity
  have hx : 0 < 2 ^ n * τ₀ * T := by positivity
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  constructor
  · intro h
    have h' : (2 ^ n * τ₀ * T) ^ 2 ≤ 1 := by nlinarith [pi_pos]
    nlinarith
  · intro h
    have h' : (2 ^ n * τ₀ * T) ^ 2 ≤ 1 := by nlinarith
    nlinarith [pi_pos]

/-- On the `n`-th arm the Hawking influx exceeds the budget by `(2^n T τ₀)²`. -/
theorem clutch_ratio {τ₀ T : ℝ} (hτ : 0 < τ₀) (n : ℕ) :
    (π * T ^ 2 / 12 * (2 ^ n * τ₀)) / (π / (12 * (2 ^ n * τ₀))) = (2 ^ n * T * τ₀) ^ 2 := by
  have : (0 : ℝ) < 2 ^ n := by positivity
  field_simp

/-! ## Information and thermodynamics of evaporation -/

/-- Entropy production of black hole plus radiation, exact form. -/
theorem entropy_production {c T Tb : ℝ} (hT : 0 < T) :
    c * π * (Tb ^ 2 - T ^ 2) / (12 * T) + c * π * (T - Tb) / 6
      = c * π * (Tb - T) ^ 2 / (12 * T) := by
  field_simp
  ring

theorem entropy_production_nonneg {c T Tb : ℝ} (hc : 0 ≤ c) (hT : 0 < T) :
    0 ≤ c * π * (Tb ^ 2 - T ^ 2) / (12 * T) + c * π * (T - Tb) / 6 := by
  rw [entropy_production hT]
  positivity

/-- Under the principle (`Tb ≥ T`) the black hole entropy does not decrease. -/
theorem entropy_rate_nonneg {c T Tb : ℝ} (hc : 0 ≤ c) (hT : 0 < T) (hb : T ≤ Tb) :
    0 ≤ c * π * (Tb ^ 2 - T ^ 2) / (12 * T) := by
  have : 0 ≤ Tb ^ 2 - T ^ 2 := by nlinarith
  positivity

/-- Radiated entropy is twice the entropy lost by the black hole. -/
theorem radiated_entropy_twice (c T : ℝ) : c * π * T / 6 = 2 * (c * π * T / 12) := by
  ring

/-- Schwarzschild mass loss in the two-dimensional model with `c` species. -/
theorem schwarzschild_mass_loss {c M : ℝ} (hM : 0 < M) :
    c * π * (1 / (8 * π * M)) ^ 2 / 12 = c / (768 * π * M ^ 2) := by
  have := pi_pos
  field_simp
  ring

/-- `M(t)^3 = M₀^3 - c t/256π` solves `dM/dt = -c/(768 π M²)`. -/
theorem lifetime_law {c M : ℝ} (hM : 0 < M) :
    3 * M ^ 2 * (-(c / (768 * π * M ^ 2))) = -(c / (256 * π)) := by
  have := pi_pos
  field_simp
  ring

/-- The Page time: entropy `4πM²` halves at `M₀/√2`. -/
theorem page_time (c M₀ : ℝ) :
    256 * π * (M₀ ^ 3 - (M₀ / Real.sqrt 2) ^ 3) / c = 64 * π * (4 - Real.sqrt 2) * M₀ ^ 3 / c := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  congr 1
  field_simp
  have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, hs]
  rw [h3]
  ring_nf
  rw [hs]
  ring

/-! ## Heat capacity -/

/-- Static temperature `T(r) = (r² - Q)/(4π r³)` has derivative `(3Q - r²)/(4π r⁴)`. -/
theorem static_temp_deriv {Q r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x => (x ^ 2 - Q) / (4 * π * x ^ 3)) ((3 * Q - r ^ 2) / (4 * π * r ^ 4)) r := by
  have hpi := pi_pos
  have hden : (4 * π * r ^ 3) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x => x ^ 2 - Q) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).sub_const Q
  have h2 : HasDerivAt (fun x => 4 * π * x ^ 3) (4 * π * (3 * r ^ 2)) r := by
    simpa using (hasDerivAt_pow 3 r).const_mul (4 * π)
  have h := h1.div h2 hden
  convert h using 1
  field_simp
  ring

/-- Static heat capacity `C = T dS/dT` with `S = π r²`. -/
theorem heat_static {Q r : ℝ} (hr : 0 < r) :
    (r ^ 2 - Q) / (4 * π * r ^ 3) * (2 * π * r) / ((3 * Q - r ^ 2) / (4 * π * r ^ 4))
      = 2 * π * r ^ 2 * (r ^ 2 - Q) / (3 * Q - r ^ 2) := by
  have := pi_pos
  field_simp

/-- Schwarzschild: `C = -8π M²`. -/
theorem heat_schwarzschild {M : ℝ} (hM : 0 < M) :
    2 * π * (2 * M) ^ 2 * ((2 * M) ^ 2 - 0) / (3 * 0 - (2 * M) ^ 2) = -8 * π * M ^ 2 := by
  have : (2 * M) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Sign of the static heat capacity: negative beyond the Davies point. -/
theorem heat_static_neg {Q r : ℝ} (hr : 0 < r) (hne : Q < r ^ 2) (hD : 3 * Q < r ^ 2) :
    2 * π * r ^ 2 * (r ^ 2 - Q) / (3 * Q - r ^ 2) < 0 := by
  apply div_neg_of_pos_of_neg
  · have := pi_pos; have : 0 < r ^ 2 - Q := by linarith
    positivity
  · linarith

theorem heat_static_pos {Q r : ℝ} (hr : 0 < r) (hne : Q < r ^ 2) (hD : r ^ 2 < 3 * Q) :
    0 < 2 * π * r ^ 2 * (r ^ 2 - Q) / (3 * Q - r ^ 2) := by
  have := pi_pos; have : 0 < r ^ 2 - Q := by linarith
  have : 0 < 3 * Q - r ^ 2 := by linarith
  positivity

/-- The denominator `D` of the general heat capacity. -/
noncomputable def heatD (r a Q : ℝ) : ℝ := 3 * (a ^ 2 + Q) ^ 2 + 2 * (3 * a ^ 2 + Q) * r ^ 2 - r ^ 4

/-- The two forms of the general heat capacity agree. -/
theorem heat_two_forms {r a Q : ℝ} (hr : 0 < r) (hD : heatD r a Q ≠ 0) :
    2 * π * (r ^ 2 + a ^ 2) * (r ^ 2 - a ^ 2 - Q) * (r ^ 2 + a ^ 2 + Q) / heatD r a Q
      = 8 * π ^ 2 * r * (r ^ 2 + a ^ 2) ^ 2 * (r ^ 2 + a ^ 2 + Q) / heatD r a Q
          * ((r ^ 2 - a ^ 2 - Q) / (4 * π * r * (r ^ 2 + a ^ 2))) := by
  have := pi_pos
  have : 0 < r ^ 2 + a ^ 2 := by positivity
  field_simp
  ring

/-- On the extremal surface `D = 4 r² (r² + a²)`. -/
theorem heatD_extremal (r a : ℝ) : heatD r a (r ^ 2 - a ^ 2) = 4 * r ^ 2 * (r ^ 2 + a ^ 2) := by
  unfold heatD; ring

/-- At the silent surface `C/T = 4π² r (r² + a²) = 4π M S_ext`. -/
theorem heat_ratio_extremal {r a : ℝ} (hr : 0 < r) :
    8 * π ^ 2 * r * (r ^ 2 + a ^ 2) ^ 2 * (r ^ 2 + a ^ 2 + (r ^ 2 - a ^ 2)) / heatD r a (r ^ 2 - a ^ 2)
      = 4 * π * r * (π * (r ^ 2 + a ^ 2)) := by
  rw [heatD_extremal]
  have : 0 < r ^ 2 + a ^ 2 := by positivity
  field_simp
  ring

/-- The static Davies point lies at `Q = 3M²/4`. -/
theorem davies_static {M s Q : ℝ} (hM : 0 < M) (hs : 0 ≤ s) (hsq : s ^ 2 = M ^ 2 - Q)
    (hD : (M + s) ^ 2 = 3 * Q) : Q = 3 / 4 * M ^ 2 := by
  have h : (2 * s - M) * (s + M) = 0 := by nlinarith
  rcases mul_eq_zero.mp h with h1 | h1
  · have : s = M / 2 := by linarith
    subst this; nlinarith
  · nlinarith

/-! ## The attractor -/

/-- Rate bounds behind the attractor theorem: `1/(16M³) ≤ M/r⁴ ≤ 1/M³` for `M ≤ r ≤ 2M`. -/
theorem attractor_rate_bounds {M r : ℝ} (hM : 0 < M) (h1 : M ≤ r) (h2 : r ≤ 2 * M) :
    1 / (16 * M ^ 3) ≤ M / r ^ 4 ∧ M / r ^ 4 ≤ 1 / M ^ 3 := by
  have hr : 0 < r := lt_of_lt_of_le hM h1
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : r ^ 4 ≤ (2 * M) ^ 4 := by gcongr
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : M ^ 4 ≤ r ^ 4 := by gcongr
    nlinarith

/-- `1/M³ ≤ 1/Q^{3/2}` once `M² ≥ Q > 0`, written with `√Q`. -/
theorem attractor_upper {M Q : ℝ} (hQ : 0 < Q) (hMQ : Real.sqrt Q ≤ M) :
    1 / M ^ 3 ≤ 1 / Real.sqrt Q ^ 3 := by
  have : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

/-- Static surface gravity: `(r₊ - r₋)/(2 r₊²) = √ε / r₊²`. -/
theorem kappa_static (M ε : ℝ) :
    ((M + Real.sqrt ε) - (M - Real.sqrt ε)) / (2 * (M + Real.sqrt ε) ^ 2)
      = Real.sqrt ε / (M + Real.sqrt ε) ^ 2 := by
  by_cases h : (M + Real.sqrt ε) = 0
  · simp [h]
  · field_simp; ring

/-! ## Superradiant drift and the effective string -/

/-- Each superradiant quantum raises the extremality parameter. -/
theorem superradiant_drift {M a ω m Ω : ℝ} (hM : 0 < M) (hω : ω < m * Ω) :
    0 < 2 * (M ^ 2 + a ^ 2) / M * (-ω - Ω * (-m)) := by
  have : 0 < -ω - Ω * (-m) := by nlinarith
  positivity

/-- `2/T_H = 1/T_L + 1/T_R` gives `T_H = 2 T_L T_R/(T_L + T_R)`. -/
theorem string_temperature {TH TL TR : ℝ} (hH : 0 < TH) (hL : 0 < TL) (hR : 0 < TR)
    (h : 2 / TH = 1 / TL + 1 / TR) : TH = 2 * TL * TR / (TL + TR) := by
  field_simp at h ⊢
  nlinarith

/-- The Hawking temperature of the effective string vanishes iff `T_L T_R = 0`. -/
theorem string_temperature_zero_iff {TL TR : ℝ} (hs : 0 < TL + TR) :
    2 * TL * TR / (TL + TR) = 0 ↔ TL * TR = 0 := by
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · linarith
  · intro h; left; linarith

/-- At `N_R = 0` the entropy is the Strominger–Vafa value. -/
theorem strominger_vafa {Q₁ Q₅ N : ℝ} (h1 : 0 ≤ Q₁ * Q₅) :
    2 * π * Real.sqrt (Q₁ * Q₅) * (Real.sqrt N + Real.sqrt 0) = 2 * π * Real.sqrt (Q₁ * Q₅ * N) := by
  rw [Real.sqrt_zero, add_zero, mul_assoc (2 * π), ← Real.sqrt_mul h1]

/-- The right-moving occupation vanishes as `T_R → 0⁺`. -/
theorem occupation_right_vanishes {ω : ℝ} (hω : 0 < ω) :
    Filter.Tendsto (fun T : ℝ => 1 / (Real.exp (ω / 2 / T) - 1)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
  have h1 : Filter.Tendsto (fun T : ℝ => ω / 2 / T) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    exact (Filter.Tendsto.const_mul_atTop (show (0 : ℝ) < ω / 2 by positivity)
      tendsto_inv_nhdsGT_zero).congr (fun T => by ring)
  have h2 : Filter.Tendsto (fun T : ℝ => Real.exp (ω / 2 / T) - 1) (nhdsWithin 0 (Set.Ioi 0))
      Filter.atTop := (Real.tendsto_exp_atTop.comp h1).atTop_add tendsto_const_nhds
  exact h2.inv_tendsto_atTop.congr (fun T => by simp [one_div])

end HawkingExtremal
