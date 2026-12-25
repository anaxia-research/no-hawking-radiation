import Mathlib

/-!
# Shadow edges, the photon sphere and the Bekenstein bound
-/

open Real

namespace HawkingExtremal

/-- Static photon sphere radius `r_ph = (3M + √(9M² - 8Q))/2` solves `r² - 3Mr + 2Q = 0`. -/
theorem photon_sphere_root {M Q : ℝ} (h : 0 ≤ 9 * M ^ 2 - 8 * Q) :
    let r := (3 * M + Real.sqrt (9 * M ^ 2 - 8 * Q)) / 2
    r ^ 2 - 3 * M * r + 2 * Q = 0 := by
  intro r
  have hs := Real.sq_sqrt h
  simp only [r]
  linear_combination hs / 4

/-- At the static extremal point `Q = M²` the photon sphere is at `2M` and the critical
impact parameter squared is `16 M²`, so the shadow radius is `4M`. -/
theorem extremal_static_shadow {M : ℝ} (hM : 0 < M) :
    (3 * M + Real.sqrt (9 * M ^ 2 - 8 * M ^ 2)) / 2 = 2 * M ∧
    (2 * M) ^ 4 / ((2 * M) ^ 2 - 2 * M * (2 * M) + M ^ 2) = (4 * M) ^ 2 := by
  constructor
  · have : 9 * M ^ 2 - 8 * M ^ 2 = M ^ 2 := by ring
    rw [this, Real.sqrt_sq hM.le]; ring
  · have : M ^ 2 ≠ 0 := by positivity
    field_simp; ring

/-- Pointwise monotonicity behind the envelope argument: at fixed `r` the impact function
`r⁴/(r² - 2Mr + Q)` strictly decreases when the tidal charge increases. -/
theorem impact_strict_anti {M r Q₁ Q₂ : ℝ} (hr : r ≠ 0) (hQ : Q₁ < Q₂)
    (hpos : 0 < r ^ 2 - 2 * M * r + Q₁) :
    r ^ 4 / (r ^ 2 - 2 * M * r + Q₂) < r ^ 4 / (r ^ 2 - 2 * M * r + Q₁) := by
  have h4 : 0 < r ^ 4 := by positivity
  apply div_lt_div_of_pos_left h4 hpos
  linarith

/-- Envelope step: if `b₂² ≤ r₁⁴/Δ₂(r₁)` (minimality at `Q₂`) and `Q₁ < Q₂`, then
`b₂² < b₁² = r₁⁴/Δ₁(r₁)`. -/
theorem envelope_strict {M r₁ Q₁ Q₂ b₂sq : ℝ} (hr : r₁ ≠ 0) (hQ : Q₁ < Q₂)
    (hpos : 0 < r₁ ^ 2 - 2 * M * r₁ + Q₁)
    (hmin : b₂sq ≤ r₁ ^ 4 / (r₁ ^ 2 - 2 * M * r₁ + Q₂)) :
    b₂sq < r₁ ^ 4 / (r₁ ^ 2 - 2 * M * r₁ + Q₁) :=
  lt_of_le_of_lt hmin (impact_strict_anti hr hQ hpos)

/-- Prograde equatorial photon orbit: with `s² = Mr - Q` and `r² - 3Mr + 2Q = -2as`,
`Δ(r) = (s - a)²`. -/
theorem delta_prograde {M a Q r s : ℝ} (hs : s ^ 2 = M * r - Q)
    (hpro : r ^ 2 - 3 * M * r + 2 * Q = -2 * a * s) :
    r ^ 2 - 2 * M * r + a ^ 2 + Q = (s - a) ^ 2 := by
  linear_combination hpro - hs

/-- Retrograde: with `r² - 3Mr + 2Q = 2as`, `Δ(r) = (s + a)²` and `r² - 2Mr + Q = s² + 2as`. -/
theorem delta_retrograde {M a Q r s : ℝ} (hs : s ^ 2 = M * r - Q)
    (hret : r ^ 2 - 3 * M * r + 2 * Q = 2 * a * s) :
    r ^ 2 - 2 * M * r + a ^ 2 + Q = (s + a) ^ 2 ∧ r ^ 2 - 2 * M * r + Q = s ^ 2 + 2 * a * s := by
  constructor
  · linear_combination hret - hs
  · linear_combination hret - hs

/-- The critical azimuthal parameter minus `a` on a prograde orbit:
`ξ - a = 2r(s - a)/(r - M)`. -/
theorem xi_minus_a_prograde {M a Q r s : ℝ} (ha : a ≠ 0) (hrM : r - M ≠ 0)
    (hpro : r ^ 2 - 3 * M * r + 2 * Q = -2 * a * s) :
    -(M * a ^ 2 - 3 * M * r ^ 2 + 2 * Q * r + a ^ 2 * r + r ^ 3) / (a * (r - M)) - a
      = 2 * r * (s - a) / (r - M) := by
  rw [div_sub' (by positivity), div_eq_div_iff (by positivity) hrM]
  have : r ^ 3 - 3 * M * r ^ 2 + 2 * Q * r = -2 * a * s * r := by linear_combination r * hpro
  linear_combination (-(r - M)) * this

/-- Retrograde: `ξ - a = -2r(s + a)/(r - M)`. -/
theorem xi_minus_a_retrograde {M a Q r s : ℝ} (ha : a ≠ 0) (hrM : r - M ≠ 0)
    (hret : r ^ 2 - 3 * M * r + 2 * Q = 2 * a * s) :
    -(M * a ^ 2 - 3 * M * r ^ 2 + 2 * Q * r + a ^ 2 * r + r ^ 3) / (a * (r - M)) - a
      = -2 * r * (s + a) / (r - M) := by
  rw [div_sub' (by positivity), div_eq_div_iff (by positivity) hrM]
  have : r ^ 3 - 3 * M * r ^ 2 + 2 * Q * r = 2 * a * s * r := by linear_combination r * hret
  linear_combination (-(r - M)) * this

/-- Outside `r = M`, on a black hole (`a² + Q ≤ M²`), `s = √(Mr - Q)` exceeds `|a|`. -/
theorem s_gt_abs_a {M a Q r : ℝ} (hM : 0 < M) (hr : M < r) (hbh : a ^ 2 + Q ≤ M ^ 2) :
    |a| < Real.sqrt (M * r - Q) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_lt_sqrt (sq_nonneg a)
  nlinarith

/-- Implicit-function sign for the prograde edge: `dξ/dQ = -(ξ - a)²/(2 s (s - a) |ξ - a|) < 0`
in the form used in the paper, `-(ξ-a)²/R_ξ` with `R_ξ = -2 s (s - a)|ξ - a|`. -/
theorem prograde_edge_decreasing {s a w : ℝ} (hsa : a < s) (hs : 0 < s) (hw : 0 < w) :
    w ^ 2 / (-2 * s * (s - a) * w) < 0 := by
  apply div_neg_of_pos_of_neg (by positivity)
  have : 0 < s - a := by linarith
  have : 0 < 2 * s * (s - a) * w := by positivity
  linarith

theorem retrograde_edge_increasing {s a w : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hw : 0 < w) :
    0 < w ^ 2 / (2 * s * (s + a) * w) := by
  have : 0 < s + a := by linarith
  positivity

/-- **Bekenstein bound for the static hole** (`a = 0`): `r₊ ≤ 2M` iff `Q ≥ 0`. -/
theorem bekenstein_static_iff {M Q : ℝ} (hM : 0 < M) (hQ : Q ≤ M ^ 2) :
    M + Real.sqrt (M ^ 2 - Q) ≤ 2 * M ↔ 0 ≤ Q := by
  have h0 : 0 ≤ M ^ 2 - Q := by linarith
  constructor
  · intro h
    have h1 : Real.sqrt (M ^ 2 - Q) ≤ M := by linarith
    have h2 := Real.sq_sqrt h0
    have h3 : Real.sqrt (M ^ 2 - Q) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    linarith
  · intro hQ0
    have : Real.sqrt (M ^ 2 - Q) ≤ M := by
      have h := Real.sqrt_le_sqrt (show M ^ 2 - Q ≤ M ^ 2 by linarith)
      rwa [Real.sqrt_sq hM.le] at h
    linarith

/-- General criterion: `R² = 2Mr₊ - Q ≤ 4M²` is equivalent, for `Q < 0` with `2M² + Q ≥ 0`, to
`4M²(M² - a² - Q) ≤ (2M² + Q)²`, i.e. `0 ≤ Q² + 8M²Q + 4M²a²`. -/
theorem bekenstein_criterion_poly (M a Q : ℝ) :
    (2 * M ^ 2 + Q) ^ 2 - 4 * M ^ 2 * (M ^ 2 - a ^ 2 - Q) = Q ^ 2 + 8 * M ^ 2 * Q + 4 * M ^ 2 * a ^ 2 := by
  ring

/-- Photon-sphere Lyapunov exponent at the static extremal point: with `f = 1 - 2M/r + M²/r²`
at `r = 2M`, `f = 1/4`, `r² f'' = -1/2` and `λ² = f (2f - r² f'')/(2 r²) = 1/(32 M²)`. -/
theorem lyapunov_extremal {M : ℝ} (hM : 0 < M) :
    let r := 2 * M
    let f := 1 - 2 * M / r + M ^ 2 / r ^ 2
    let rsqfpp := r ^ 2 * (-4 * M / r ^ 3 + 6 * M ^ 2 / r ^ 4)
    f = 1 / 4 ∧ rsqfpp = -1 / 2 ∧ f * (2 * f - rsqfpp) / (2 * r ^ 2) = 1 / (32 * M ^ 2) := by
  intro r f rsqfpp
  have hM0 : M ≠ 0 := hM.ne'
  refine ⟨?_, ?_, ?_⟩
  · simp only [f, r]; field_simp; ring
  · simp only [rsqfpp, r]; field_simp; ring
  · simp only [f, rsqfpp, r]; field_simp; ring

end HawkingExtremal
