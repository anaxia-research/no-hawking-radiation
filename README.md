# No Hawking Radiation under the Ford–Roman Quantum Energy–Time Tradeoff

Lean 4 / Mathlib formalization accompanying the paper

> D. Bhattacharjee, *No Hawking Radiation under the Ford–Roman Quantum Energy–Time Tradeoff*,
> Preprints.org 202104.0315 (version 3).

The paper studies spinning braneworld black holes, with metric function
`Δ(r) = r² − 2Mr + a² + Q` (tidal charge `Q`). It proves that the Ford–Roman tradeoff,
imposed on the horizon influx in the black hole's own clock for every window length,
is equivalent to zero Hawking temperature, that is, to extremality `M² = a² + Q`. It also
proves the accompanying results on Bekenstein–Hawking entropy, shadow observables and the
zero-temperature spectrum, the spider-arm clutch on the horizon, and the consequences of the
absence of Hawking radiation for information, statistical physics, thermodynamics, relativity
and string theory. Every algebraic and analytic step listed below is checked here.

## Contents

| Module | Theorems | What is checked |
|---|---|---|
| `Thermo` | 13 | horizons, Hawking temperature, `T = 0 ⇔ M² = a² + Q`, extremal entropy `π(2M² − Q)`, Smarr relation, first law, variation of the extremality parameter |
| `Tradeoff` | 18 | half-sine window integrals, the Ford–Roman cap `D ≤ π/(12τ²)`, saturation by the Hawking depth `πT²/12` at `τ = 1/T`, eternal fluxes, tradeoff ⇔ zero temperature, horizon anomaly value, no net evaporation, isolated hole ⇒ `κ = 0`, extremality-breach and entropy-window bounds (`π/24 < log 2`) |
| `Shadow` | 14 | photon sphere, static extremal shadow radius `4M`, envelope monotonicity in `Q`, equatorial photon-orbit identities `Δ = (s ∓ a)²`, `ξ − a` formulas, edge-motion signs, Bekenstein bound for static holes, photon-ring Lyapunov exponent at extremality |
| `Spectrum` | 7 | zero-temperature limits of occupation numbers (ordinary and superradiant modes), mass-gap bound, Hawking flux as `(T²/2π) ζ(2)`, ring-singularity access |
| `Consequences` | 29 | spider-arm clutch on the horizon (bound `Y₀/4ⁿ`, arm budget `B₀/2ⁿ`, mesh budget `π/(6τ₀)`, trap ⇔ `2ⁿτ₀T ≤ 1`, excess factor `(2ⁿTτ₀)²`), exact entropy production `cπ(T_b − T)²/(12T)`, radiated entropy twice the lost entropy, Schwarzschild mass loss and lifetime law, Page time `64π(4 − √2)M³/c`, static temperature derivative and heat capacity, Schwarzschild `C = −8πM²`, Davies point `Q = 3M²/4`, general heat capacity and its limit `4πM·S_ext` at extremality, attractor rate bounds, superradiant drift, effective-string temperature and the Strominger–Vafa entropy, vanishing right-moving occupation |
| `Axioms` | — | `#print axioms` for every main theorem (67 audited) |

All theorems depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`;
there is no `sorry`.

## Build

```bash
lake exe cache get
lake build
lake env lean HawkingExtremal/Axioms.lean   # axiom audit
```

Toolchain: Lean `v4.37.1`, Mathlib `v4.37.1`.

## Licence

MIT (see `LICENSE`).
