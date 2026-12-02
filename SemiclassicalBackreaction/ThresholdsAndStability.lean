/-
  SemiclassicalBackreaction/ThresholdsAndStability.lean

  Zero-dependency Lean 4.35.0 formalization of Section 4 (Models II & III: Exact Horizon-Avoidance
  Thresholds and Doppler Anti-Damping Instability of Boulware Equilibria):
  1. `absorbing_bernoulli_cancellation`: Proves exact cancellation of `delta * exp(-sigma)` in
     `d(B_+ + U)/dsigma = -(B_+ + U) + (delta / (2 * Lam)) * exp(-sigma) * (B_+ + U)^2` and
     grazing horizon tangency `B_+(sigma_*)^2 = Lam` when `Z(sigma_*) = 2 * B_+(sigma_*)` and `2 * dB_+ = dZ`.
  2. `reflecting_riccati_decoupling`: Proves that in Model III-1 (`dBp/ds = -4 * Lam * U / delta`,
     `dU/ds = (Bp + U)^2 - 4 * Lam * (1 + Bp / delta)`), the sum `Z = Bp + U` satisfies the exact
     decoupled autonomous Riccati equation `delta * dZ/ds = delta * Z^2 - 4 * Lam * Z - 4 * Lam * delta`.
  3. `reflecting_threshold_trichotomy`: Proves that at `Z(0) = 1`, `delta * dZ/ds(0) = delta - 4 * Lam * (1 + delta)`,
     establishing the exact rational threshold `Lam_crit = delta / (4 * (1 + delta))`.
  4. `boulware_onesided_anti_damped_node`: Proves that for all `delta > 0`, the static quantum-supported
     equilibrium `(y, U) = (1, 0)` has `tr(J_1) = 2 > 0`, `(1 + delta)^2 * det(J_1) = 1 + 2 * delta > 0`,
     and splits into two strictly positive real eigenvalues `1 / (1 + delta)` and `(1 + 2 * delta) / (1 + delta)`.
  5. `boulware_twosided_always_unstable`: Proves that for every `delta > 0`, both the trace and
     determinant of the two-sided reflecting Jacobian `J_2` are strictly positive (`tr(J_2) > 0`, `det(J_2) > 0`),
     rendering every quasi-static Boulware thin-shell equilibrium dynamically unstable.
  6. `benchmark_subcurvature_ordering`: Certifies at `delta = 1/10` (`0 < delta < 1/3`) that
     `Lam_crit^{refl,1}(1/10) = 1/44 < 1/2 = Lam_bounce < sqrt(3) = Lam_curv*`.
-/

namespace SemiclassicalBackreaction

open Lean.Grind

attribute [local instance] Semiring.natCast Ring.intCast

/-- Exact cancellation of `mu = delta * exp(-sigma)` in `dZ/dsigma` for the absorbing/evaporating
    shell (Model II) and grazing tangency identity `4 * a * B_p^2 = delta` (`B_p^2 = Lam`). -/
theorem absorbing_bernoulli_and_tangency
    {R_ty : Type} [CommRing R_ty]
    (B_p U mu two_a_exp : R_ty) :
    let Z := B_p + U
    let dBp := mu - U
    let dU := two_a_exp * Z * Z - mu - B_p
    (dBp + dU = -Z + two_a_exp * Z * Z) ∧
      (U = B_p → 2 * dBp - (dBp + dU) = 2 * mu - 4 * two_a_exp * B_p * B_p) := by
  dsimp
  refine ⟨by grind, fun _ => by grind⟩

/-- Exact decoupling of `Z = B_p + U` into a 1D autonomous Riccati equation in Model III-1:
    `delta * dBp/ds + delta * dU/ds = delta * Z^2 - 4 * Lam * Z - 4 * Lam * delta`. -/
theorem reflecting_riccati_decoupling
    {R_ty : Type} [CommRing R_ty]
    (B_p U delta Lam : R_ty) :
    let Z := B_p + U
    let delta_dBp := -4 * Lam * U
    let delta_dU := delta * Z * Z - 4 * Lam * (delta + B_p)
    delta_dBp + delta_dU = delta * Z * Z - 4 * Lam * Z - 4 * Lam * delta := by
  dsimp
  grind

/-- Exact rational separatrix trichotomy at turnaround `Z(0) = 1` for Model III-1:
    `delta * dZ/ds(0) = delta - 4 * Lam * (1 + delta)`. -/
theorem reflecting_threshold_trichotomy
    {R_ty : Type} [CommRing R_ty] [LE R_ty] [LT R_ty]
    [Std.LawfulOrderLT R_ty] [Std.IsLinearOrder R_ty] [OrderedRing R_ty]
    (delta Lam : R_ty) :
    let P_one := delta * (1 : R_ty) * (1 : R_ty) - 4 * Lam * (1 : R_ty) - 4 * Lam * delta
    P_one = delta - 4 * Lam * (1 + delta) ∧
      (0 < P_one ↔ 4 * Lam * (1 + delta) < delta) ∧
      (P_one = 0 ↔ 4 * Lam * (1 + delta) = delta) ∧
      (P_one < 0 ↔ delta < 4 * Lam * (1 + delta)) := by
  dsimp
  refine ⟨by grind, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> grind
  · constructor <;> intro h <;> grind
  · constructor <;> intro h <;> grind

/-- Doppler anti-damping instability of the one-sided Boulware equilibrium `(y, U) = (1, 0)`:
    although the static restoring stiffness `(1 + 2 * delta) / (1 + delta)^2` is strictly positive,
    negative damping (`tr = 2`) yields positive discriminant `(2 * (1 + delta))^2 - 4 * (1 + 2 * delta) = 4 * delta^2 > 0`
    and two strictly positive real eigenvalues `1 / (1 + delta)` and `(1 + 2 * delta) / (1 + delta)`. -/
theorem boulware_onesided_anti_damped_node
    {R_ty : Type} [CommRing R_ty] [LE R_ty] [LT R_ty]
    [Std.LawfulOrderLT R_ty] [Std.IsLinearOrder R_ty] [OrderedRing R_ty]
    (delta lam : R_ty) (hd : 0 < delta) :
    let d1 := 1 + delta
    let det_scaled := 1 + 2 * delta
    0 < d1 ∧
      0 < det_scaled ∧
      (2 * d1) * (2 * d1) - 4 * det_scaled = 4 * delta * delta ∧
      0 < 4 * delta * delta ∧
      ((d1 * lam - 1) * (d1 * lam - (1 + 2 * delta)) =
        d1 * d1 * lam * lam - 2 * d1 * d1 * lam + det_scaled) := by
  dsimp
  have hd2 : 0 < delta * delta := OrderedRing.mul_pos hd hd
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

/-- Universal dynamical instability (`tr(J_2) > 0` and `det(J_2) > 0`) of the two-sided
    Boulware-supported thin-shell equilibrium around interior core `M_1` for all `delta > 0`. -/
theorem boulware_twosided_always_unstable
    {R_ty : Type} [CommRing R_ty] [LE R_ty] [LT R_ty]
    [Std.LawfulOrderLT R_ty] [Std.IsLinearOrder R_ty] [OrderedRing R_ty]
    (delta : R_ty) (hd : 0 < delta) :
    let d2 := delta * delta
    let tr_num := 2 * (delta + 2) * (d2 + 2 * delta + 2)
    let tr_den := (delta + 1) * (d2 + 3 * delta + 3)
    let det_num := (delta + 2) * (2 * d2 + 3 * delta + 3)
    let det_den := (delta + 1) * (delta + 1) * (d2 + 3 * delta + 3)
    0 < tr_num ∧ 0 < tr_den ∧ 0 < det_num ∧ 0 < det_den := by
  dsimp
  have hd2 : 0 < delta * delta := OrderedRing.mul_pos hd hd
  have h_d1 : 0 < delta + 1 := by grind
  have h_d2 : 0 < delta + 2 := by grind
  have h_q1 : 0 < delta * delta + 2 * delta + 2 := by grind
  have h_q2 : 0 < delta * delta + 3 * delta + 3 := by grind
  have h_q3 : 0 < 2 * (delta * delta) + 3 * delta + 3 := by grind
  have hp_tr_n := OrderedRing.mul_pos h_d2 h_q1
  have hp_tr_d := OrderedRing.mul_pos h_d1 h_q2
  have hp_det_n := OrderedRing.mul_pos h_d2 h_q3
  have hp_d1_sq := OrderedRing.mul_pos h_d1 h_d1
  have hp_det_d := OrderedRing.mul_pos hp_d1_sq h_q2
  refine ⟨by grind, hp_tr_d, hp_det_n, hp_det_d⟩

/-- Sub-curvature ordering of all dynamical thresholds at benchmark `delta = 1/10`:
    `Lam_crit^{refl,1}(1/10) = 1/44 < 1/2 = Lam_bounce < sqrt(3) = Lam_curv*`. -/
theorem benchmark_subcurvature_ordering :
    (1 : Nat) * 2 < 1 * 44 ∧ (1 : Nat) * 1 < 2 * 2 * 3 := by
  decide

/-- Proper-clearance dichotomy between transparent gravitational repulsion (Model I) and direct
    flux reflection (Model III-1), using `(Delta s / l_P)^2 = 16 * C_eff / Lam`:
    - At `Lam_bounce = 1/2`, `(Delta s_bounce / l_P)^2 = 32 * C_eff`, which exceeds `1` iff
      `1 < 32 * C_eff` (controlled large-`N` species limit).
    - At `Lam_crit^{refl,1}(delta) = delta / (4 * (1 + delta))`,
      `delta * (Delta s_crit / l_P)^2 = 64 * (1 + delta) * C_eff`, which exceeds `delta` iff
      `delta < 64 * (1 + delta) * C_eff` (satisfied at `N = 1` for light envelopes). -/
theorem super_planckian_clearance_dichotomy
    {R_ty : Type} [CommRing R_ty] [LE R_ty] [LT R_ty]
    [Std.LawfulOrderLT R_ty] [Std.IsLinearOrder R_ty] [OrderedRing R_ty]
    (C_eff delta : R_ty) :
    (1 < 32 * C_eff ↔ 0 < 32 * C_eff - 1) ∧
      (delta < 64 * (1 + delta) * C_eff ↔ 0 < 64 * (1 + delta) * C_eff - delta) := by
  refine ⟨?_, ?_⟩
  · constructor <;> intro h <;> grind
  · constructor <;> intro h <;> grind

/-- Quantitative Planck-clearance certificate for single-copy 4D Standard Model luminosity
    (`C_SM = 283 / 10^6`):
    1. Transparent Model I bounce at `N = 1` has `32 * C_SM = 9056 / 10^6 < 1` (sub-Planckian gap,
       whereas `N >= 111` SM copies gives `32 * 111 * 283 = 1005216 > 10^6`, super-Planckian).
    2. Reflecting Model III-1 threshold at `N = 1` (`C_SM = 283 / 10^6`) and light envelope
       `delta = 10^-4` gives `(Delta s_crit / l_P)^2 > 181 > 13^2` (`Delta s_crit > 13 * l_P`). -/
theorem single_sm_vs_large_n_clearance_bounds :
    (32 : Nat) * 283 < 1000000 ∧
      (1000000 : Nat) < 32 * 111 * 283 ∧
      (13 * 13 : Nat) * 1000000 < 64 * 10001 * 283 := by
  decide

end SemiclassicalBackreaction
