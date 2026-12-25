import Mathlib

/-!
# Horizon thermodynamics of the spinning braneworld black hole

Metric function `Δ(r) = r^2 - 2 M r + a^2 + Q`, with tidal charge `Q`.
-/

open Real

namespace HawkingExtremal

/-- The extremality parameter `ε = M^2 - a^2 - Q`. -/
def ext (M a Q : ℝ) : ℝ := M ^ 2 - a ^ 2 - Q

/-- Outer horizon radius. -/
noncomputable def rPlus (M a Q : ℝ) : ℝ := M + Real.sqrt (ext M a Q)

/-- Inner horizon radius. -/
noncomputable def rMinus (M a Q : ℝ) : ℝ := M - Real.sqrt (ext M a Q)

/-- Hawking temperature `T = (r₊ - r₋) / (4π (r₊² + a²))`. -/
noncomputable def temp (M a Q : ℝ) : ℝ :=
  (rPlus M a Q - rMinus M a Q) / (4 * π * (rPlus M a Q ^ 2 + a ^ 2))

/-- Bekenstein–Hawking entropy `S = A/4 = π (r₊² + a²)`. -/
noncomputable def entropy (M a Q : ℝ) : ℝ := π * (rPlus M a Q ^ 2 + a ^ 2)

/-- Both radii are roots of `Δ`. -/
theorem rPlus_root (M a Q : ℝ) (h : 0 ≤ ext M a Q) :
    rPlus M a Q ^ 2 - 2 * M * rPlus M a Q + a ^ 2 + Q = 0 := by
  have hs := Real.sq_sqrt h
  unfold rPlus
  unfold ext at hs ⊢
  linear_combination hs

theorem rMinus_root (M a Q : ℝ) (h : 0 ≤ ext M a Q) :
    rMinus M a Q ^ 2 - 2 * M * rMinus M a Q + a ^ 2 + Q = 0 := by
  have hs := Real.sq_sqrt h
  unfold rMinus
  unfold ext at hs ⊢
  linear_combination hs

theorem rPlus_pos {M a Q : ℝ} (hM : 0 < M) : 0 < rPlus M a Q := by
  unfold rPlus; have := Real.sqrt_nonneg (ext M a Q); linarith

theorem temp_denom_pos {M a Q : ℝ} (hM : 0 < M) :
    0 < 4 * π * (rPlus M a Q ^ 2 + a ^ 2) := by
  have h1 := rPlus_pos (a := a) (Q := Q) hM
  have : 0 < rPlus M a Q ^ 2 + a ^ 2 := by positivity
  positivity

/-- The temperature is `2 √ε / (4π(r₊²+a²))`. -/
theorem temp_eq (M a Q : ℝ) :
    temp M a Q = 2 * Real.sqrt (ext M a Q) / (4 * π * (rPlus M a Q ^ 2 + a ^ 2)) := by
  unfold temp rPlus rMinus; ring_nf

/-- **Zero temperature is extremality.** -/
theorem temp_eq_zero_iff {M a Q : ℝ} (hM : 0 < M) (h : 0 ≤ ext M a Q) :
    temp M a Q = 0 ↔ M ^ 2 = a ^ 2 + Q := by
  rw [temp_eq, div_eq_zero_iff]
  have hd := (temp_denom_pos (a := a) (Q := Q) hM).ne'
  constructor
  · rintro (h1 | h1)
    · have : Real.sqrt (ext M a Q) = 0 := by linarith
      rw [Real.sqrt_eq_zero h] at this
      unfold ext at this; linarith
    · exact absurd h1 hd
  · intro he
    left
    have : ext M a Q = 0 := by unfold ext; linarith
    rw [this, Real.sqrt_zero]; ring

/-- Positive temperature off extremality. -/
theorem temp_pos_iff {M a Q : ℝ} (hM : 0 < M) (_h : 0 ≤ ext M a Q) :
    0 < temp M a Q ↔ a ^ 2 + Q < M ^ 2 := by
  rw [temp_eq]
  have hd := temp_denom_pos (a := a) (Q := Q) hM
  constructor
  · intro hp
    have : 0 < 2 * Real.sqrt (ext M a Q) := by
      by_contra hc; push Not at hc
      have : 2 * Real.sqrt (ext M a Q) / (4 * π * (rPlus M a Q ^ 2 + a ^ 2)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hc hd.le
      linarith
    have : 0 < Real.sqrt (ext M a Q) := by linarith
    have := Real.sqrt_pos.mp this
    unfold ext at this; linarith
  · intro hlt
    have : 0 < ext M a Q := by unfold ext; linarith
    have := Real.sqrt_pos.mpr this
    positivity

/-- **Entropy at extremality**: `S = π (M² + a²) = π (2M² - Q)`, nonzero although `T = 0`. -/
theorem entropy_extremal {M a Q : ℝ} (he : M ^ 2 = a ^ 2 + Q) :
    entropy M a Q = π * (M ^ 2 + a ^ 2) ∧ entropy M a Q = π * (2 * M ^ 2 - Q) := by
  have h0 : ext M a Q = 0 := by unfold ext; linarith
  unfold entropy rPlus
  rw [h0, Real.sqrt_zero, add_zero]
  constructor
  · ring
  · rw [show a ^ 2 = M ^ 2 - Q by linarith]; ring

theorem entropy_extremal_pos {M a Q : ℝ} (hM : 0 < M) (he : M ^ 2 = a ^ 2 + Q) :
    0 < entropy M a Q := by
  rw [(entropy_extremal he).1]; positivity

/-! ## First law and Smarr relation, parametrised by `r₊` -/

/-- Mass as a function of `r₊`. -/
noncomputable def massOf (rp a Q : ℝ) : ℝ := (rp ^ 2 + a ^ 2 + Q) / (2 * rp)
noncomputable def tempOf (rp a Q : ℝ) : ℝ := (rp - (a ^ 2 + Q) / rp) / (4 * π * (rp ^ 2 + a ^ 2))
noncomputable def omegaOf (rp a : ℝ) : ℝ := a / (rp ^ 2 + a ^ 2)
noncomputable def entropyOf (rp a : ℝ) : ℝ := π * (rp ^ 2 + a ^ 2)
noncomputable def phiOf (rp a : ℝ) : ℝ := rp / (2 * (rp ^ 2 + a ^ 2))

/-- **Smarr relation** `M = 2TS + 2ΩJ + 2Φ_Q Q` with `J = aM`. -/
theorem smarr {rp a Q : ℝ} (hrp : 0 < rp) :
    massOf rp a Q = 2 * tempOf rp a Q * entropyOf rp a
      + 2 * omegaOf rp a * (a * massOf rp a Q) + 2 * phiOf rp a * Q := by
  have h1 : rp ^ 2 + a ^ 2 ≠ 0 := by positivity
  unfold massOf tempOf omegaOf entropyOf phiOf
  field_simp
  ring

/-- First law, `r₊`-component: `∂M/∂r₊ = T ∂S/∂r₊ + Ω ∂J/∂r₊`. -/
theorem first_law_rp {rp a Q : ℝ} (hrp : 0 < rp) :
    (rp ^ 2 - a ^ 2 - Q) / (2 * rp ^ 2) =
      tempOf rp a Q * (2 * π * rp)
        + omegaOf rp a * (a * (rp ^ 2 - a ^ 2 - Q) / (2 * rp ^ 2)) := by
  have h1 : rp ^ 2 + a ^ 2 ≠ 0 := by positivity
  unfold tempOf omegaOf
  field_simp
  ring

/-- First law, `Q`-component: `∂M/∂Q = Φ_Q + Ω ∂J/∂Q` at fixed `r₊, a`. -/
theorem first_law_Q {rp a : ℝ} (hrp : 0 < rp) :
    1 / (2 * rp) = phiOf rp a + omegaOf rp a * (a / (2 * rp)) := by
  have h1 : rp ^ 2 + a ^ 2 ≠ 0 := by positivity
  unfold phiOf omegaOf
  field_simp

/-! ## Variation of the extremality parameter -/

/-- With `J = aM`, the first-order variation of `M² - J²/M² - Q` at fixed `Q` is
`(2(M²+a²)/M) (δM - Ω_ext δJ)` with `Ω_ext = a/(M²+a²)`, the angular velocity at extremality. -/
theorem ext_variation {M a dM dJ : ℝ} (hM : 0 < M) :
    (2 * M + 2 * (a * M) ^ 2 / M ^ 3) * dM - 2 * (a * M) / M ^ 2 * dJ
      = 2 * (M ^ 2 + a ^ 2) / M * (dM - a / (M ^ 2 + a ^ 2) * dJ) := by
  have h1 : M ^ 2 + a ^ 2 ≠ 0 := by positivity
  have h2 : M ≠ 0 := hM.ne'
  field_simp

end HawkingExtremal
