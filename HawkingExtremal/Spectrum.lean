import Mathlib

/-!
# Occupation numbers at zero temperature, mass gaps, `ζ(2)`, and the ring singularity
-/

open Real Filter Topology

namespace HawkingExtremal

/-- A non-superradiant mode (`ω - mΩ > 0`) empties as `T → 0⁺`. -/
theorem occupation_vanishes {x : ℝ} (hx : 0 < x) :
    Tendsto (fun T : ℝ => 1 / (Real.exp (x / T) - 1)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ => x / T) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop hx
  have h2 : Tendsto (fun T : ℝ => Real.exp (x / T) - 1) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_right _ (-1) (Real.tendsto_exp_atTop.comp h1)
  have h3 := tendsto_inv_atTop_zero.comp h2
  refine h3.congr (fun T => ?_)
  simp [one_div]

/-- A superradiant mode (`ω - mΩ < 0`) tends to `-1` (spontaneous emission `-Γ > 0`). -/
theorem occupation_superradiant {x : ℝ} (hx : x < 0) :
    Tendsto (fun T : ℝ => 1 / (Real.exp (x / T) - 1)) (𝓝[>] 0) (𝓝 (-1)) := by
  have h1 : Tendsto (fun T : ℝ => x / T) (𝓝[>] 0) atBot := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hx
  have h2 : Tendsto (fun T : ℝ => Real.exp (x / T)) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h1
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).div (h2.sub_const 1) (by norm_num)
  have e : (1 : ℝ) / (0 - 1) = -1 := by norm_num
  rw [e] at h3
  exact h3

/-- Mass-gap bound for a single mode: for `ω ≥ m > 0`,
`1/(e^{ω/T} - 1) ≤ e^{-ω/T} / (1 - e^{-m/T})`. -/
theorem massive_mode_bound {ω m T : ℝ} (hm : 0 < m) (hω : m ≤ ω) (hT : 0 < T) :
    1 / (Real.exp (ω / T) - 1) ≤ Real.exp (-(ω / T)) / (1 - Real.exp (-(m / T))) := by
  have hmT : 0 < m / T := div_pos hm hT
  have hωT : m / T ≤ ω / T := div_le_div_of_nonneg_right hω hT.le
  have e1 : 1 < Real.exp (m / T) := Real.one_lt_exp_iff.mpr hmT
  have e2 : Real.exp (m / T) ≤ Real.exp (ω / T) := Real.exp_le_exp.mpr hωT
  have hy : Real.exp (-(m / T)) < 1 := by
    rw [Real.exp_neg]; exact inv_lt_one_of_one_lt₀ e1
  have hden : 0 < 1 - Real.exp (-(m / T)) := by linarith
  have hx1 : 0 < Real.exp (ω / T) - 1 := by linarith
  rw [div_le_div_iff₀ hx1 hden, Real.exp_neg, Real.exp_neg]
  have hX : 0 < Real.exp (ω / T) := Real.exp_pos _
  have hY : 0 < Real.exp (m / T) := Real.exp_pos _
  rw [one_mul]
  have : (Real.exp (ω / T))⁻¹ * (Real.exp (ω / T) - 1) = 1 - (Real.exp (ω / T))⁻¹ := by
    field_simp
  rw [this]
  have : (Real.exp (ω / T))⁻¹ ≤ (Real.exp (m / T))⁻¹ := inv_anti₀ hY e2
  linarith

/-- The two-dimensional Hawking flux `π T²/12` is `(T²/2π) ζ(2)`. -/
theorem flux_zeta_two (T : ℝ) :
    HasSum (fun n : ℕ => T ^ 2 / (2 * π) * (1 / (n : ℝ) ^ 2)) (π * T ^ 2 / 12) := by
  have h := hasSum_zeta_two.mul_left (T ^ 2 / (2 * π))
  have e : T ^ 2 / (2 * π) * (π ^ 2 / 6) = π * T ^ 2 / 12 := by
    field_simp; ring
  rwa [e] at h

/-- Radial potential at the disk `r = 0`: `R(0) = -Q(ξ - a)² - (a² + Q) η`. -/
theorem radial_at_zero (a Q ξ η : ℝ) :
    ((0 : ℝ) ^ 2 + a ^ 2 - a * ξ) ^ 2 - ((0 : ℝ) ^ 2 - 2 * 0 * 0 + a ^ 2 + Q) * (η + (ξ - a) ^ 2)
      = -Q * (ξ - a) ^ 2 - (a ^ 2 + Q) * η := by
  ring

/-- Kerr (`Q = 0`): a photon that can reach `r = 0` (`R(0) ≥ 0`) and the equator (`η ≥ 0`)
has `η = 0`. -/
theorem ring_kerr {a ξ η : ℝ} (ha : a ≠ 0) (hR : 0 ≤ -0 * (ξ - a) ^ 2 - (a ^ 2 + 0) * η)
    (hη : 0 ≤ η) : η = 0 := by
  have : 0 < a ^ 2 := by positivity
  nlinarith

/-- Positive tidal charge: reaching both `r = 0` and the equator forces `ξ = a` and `η = 0`. -/
theorem ring_positive_tidal {a Q ξ η : ℝ} (hQ : 0 < Q) (hR : 0 ≤ -Q * (ξ - a) ^ 2 - (a ^ 2 + Q) * η)
    (hη : 0 ≤ η) : ξ = a ∧ η = 0 := by
  have h1 : 0 ≤ Q * (ξ - a) ^ 2 := by positivity
  have h2 : 0 ≤ (a ^ 2 + Q) * η := by positivity
  have h3 : Q * (ξ - a) ^ 2 = 0 := by linarith
  have h4 : (a ^ 2 + Q) * η = 0 := by linarith
  have hpos : 0 < a ^ 2 + Q := by positivity
  constructor
  · have := (mul_eq_zero.mp h3).resolve_left hQ.ne'
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · exact (mul_eq_zero.mp h4).resolve_left hpos.ne'

end HawkingExtremal
