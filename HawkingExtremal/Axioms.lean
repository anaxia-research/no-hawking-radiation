import HawkingExtremal.Thermo
import HawkingExtremal.Tradeoff
import HawkingExtremal.Shadow
import HawkingExtremal.Spectrum
import HawkingExtremal.Consequences

/-! Axiom audit: every main theorem depends only on `propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms HawkingExtremal.temp_eq_zero_iff
#print axioms HawkingExtremal.temp_pos_iff
#print axioms HawkingExtremal.entropy_extremal
#print axioms HawkingExtremal.entropy_extremal_pos
#print axioms HawkingExtremal.smarr
#print axioms HawkingExtremal.first_law_rp
#print axioms HawkingExtremal.first_law_Q
#print axioms HawkingExtremal.ext_variation
#print axioms HawkingExtremal.window_sq_integral
#print axioms HawkingExtremal.window_deriv_sq_integral
#print axioms HawkingExtremal.flux_cap
#print axioms HawkingExtremal.hawking_depth_le_cap_iff
#print axioms HawkingExtremal.eternal_depth_nonpos
#print axioms HawkingExtremal.no_hawking_under_tradeoff
#print axioms HawkingExtremal.tradeoff_iff_zero_temp
#print axioms HawkingExtremal.extremality_breach_bound
#print axioms HawkingExtremal.entropy_window_bound
#print axioms HawkingExtremal.entropy_one_thermal_time
#print axioms HawkingExtremal.photon_sphere_root
#print axioms HawkingExtremal.extremal_static_shadow
#print axioms HawkingExtremal.envelope_strict
#print axioms HawkingExtremal.delta_prograde
#print axioms HawkingExtremal.delta_retrograde
#print axioms HawkingExtremal.xi_minus_a_prograde
#print axioms HawkingExtremal.xi_minus_a_retrograde
#print axioms HawkingExtremal.s_gt_abs_a
#print axioms HawkingExtremal.bekenstein_static_iff
#print axioms HawkingExtremal.lyapunov_extremal
#print axioms HawkingExtremal.occupation_vanishes
#print axioms HawkingExtremal.occupation_superradiant
#print axioms HawkingExtremal.massive_mode_bound
#print axioms HawkingExtremal.flux_zeta_two
#print axioms HawkingExtremal.ring_kerr
#print axioms HawkingExtremal.ring_positive_tidal
#print axioms HawkingExtremal.anomaly_at_horizon
#print axioms HawkingExtremal.thermal_flux_eq
#print axioms HawkingExtremal.no_net_evaporation
#print axioms HawkingExtremal.isolated_forces_zero_kappa
#print axioms HawkingExtremal.clutch_bound
#print axioms HawkingExtremal.clutch_budget_arm
#print axioms HawkingExtremal.clutch_budget_sum
#print axioms HawkingExtremal.clutch_trap_iff
#print axioms HawkingExtremal.clutch_ratio
#print axioms HawkingExtremal.entropy_production
#print axioms HawkingExtremal.entropy_production_nonneg
#print axioms HawkingExtremal.entropy_rate_nonneg
#print axioms HawkingExtremal.radiated_entropy_twice
#print axioms HawkingExtremal.schwarzschild_mass_loss
#print axioms HawkingExtremal.lifetime_law
#print axioms HawkingExtremal.page_time
#print axioms HawkingExtremal.static_temp_deriv
#print axioms HawkingExtremal.heat_static
#print axioms HawkingExtremal.heat_schwarzschild
#print axioms HawkingExtremal.heat_static_neg
#print axioms HawkingExtremal.heat_static_pos
#print axioms HawkingExtremal.heat_two_forms
#print axioms HawkingExtremal.heatD_extremal
#print axioms HawkingExtremal.heat_ratio_extremal
#print axioms HawkingExtremal.davies_static
#print axioms HawkingExtremal.attractor_rate_bounds
#print axioms HawkingExtremal.attractor_upper
#print axioms HawkingExtremal.kappa_static
#print axioms HawkingExtremal.superradiant_drift
#print axioms HawkingExtremal.string_temperature
#print axioms HawkingExtremal.string_temperature_zero_iff
#print axioms HawkingExtremal.strominger_vafa
#print axioms HawkingExtremal.occupation_right_vanishes
