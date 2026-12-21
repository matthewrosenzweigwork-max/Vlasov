module

public import KineticRiesz.Impl.LaneH.Packet.Scale
public import KineticRiesz.Impl.LaneD.TimeCont
public import KineticRiesz.Impl.LaneD.SpatialDecay
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow

/-! # Lane H checked helper: lem:packet P5 (conformal map, field dilation identity, eq:conformal; source l.7299-7322)
Author: worker-H (Claude Sonnet 5.5), 2026-12-15. Reviewer: C / Q (lem:packet).
Node plan: Workers/H/notes/LEMPACKET_NODES.txt (e8dd0c12...), node P5. Source: "`τ = t/(1+t)`, `Y = X/(1+t)`, `Y' = (1+t)V - X`, ...
`F_t((1+t)y) = (1+t)^{-1-s} E_τ(y)`, `Y'' = (1+t)^2 d/dt((1+t)V - X) = λ(1+t)^3 F_t(X)`, thus `Y'' = λ (1-τ)^{s-2} E_τ(Y)`,
`(Y(0), Y'(0)) = (ξ, w) = (X(0), V(0) - X(0))`".
* `confT u = u/(1-u)`, `confY Φ z u = (1-u) X(u/(1-u))`, `confW` (= `Y'`), `confE s f u = F[scaleDatum (1-u) (f_{u/(1-u)})]` (the field `E_u` of the
  conformal density `ρ_τ(y) = (1+t)^d ρ_t((1+t) y)`, `A = 1-u = (1+t)⁻¹`; the carrier of `E_u` is the frozen `rieszFieldSmooth`);
* `hasDerivWithinAt_confX/Y/W`: the chain rule `d/du = (1-u)⁻² d/dt` through the characteristic flow `Φ` of an `IsSmoothCharFlow` (the `(Y, Y')` system);
* `continuous_field_projIcc`: joint continuity of `(t, x) ↦ F_t(x)` (staged `TimeCont`), used for the `C²` regularity;
* `field_dilation_identity` (**P5, dilation half**): `F[scaleDatum A f_t](y) = A^{-(s+1)} F[f_t](y/A)` for `f_t` from an `IsSmoothRieszSol`;
* `conformal_ode` (**P5**): for `0 < u* < 1`, `u*/(1-u*) ≤ T` the conformal `Y` is `C²` on `[0,u*]`, `Y(0) = ξ`, `Y'(0) = w = V(0) - X(0)`, `Y' = (1+t)V - X`
  and `Y'' = λ (1-u)^{s-2} E_u(Y)` (the exact hypothesis shape of lane P's `ysmall_bound_of_ode`); the field dilation identity is the staged
  `rieszFieldSmooth_scaleDatum` applied with `A = 1-u` (needs `C^∞` and rapid decay of `f_t`, which `IsSmoothRieszSol` provides).
Side conditions (no new premise of the plan): `0 < T`, `0 < u*` (non-degenerate interval so `derivWithin` is the derivative), `u* < 1`.
No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.Packet

open Set MeasureTheory Filter Topology
open KineticRiesz KineticRiesz.Impl.LaneD.SpatialDecay KineticRiesz.Impl.LaneD.TimeCont

variable {d : ℕ}

/-- Conformal time `t = u/(1-u)` (inverse of `τ = t/(1+t)`). -/
@[expose] noncomputable def confT (u : ℝ) : ℝ := u / (1 - u)

/-- `Y(u) = (1-u) X(u/(1-u)) = X/(1+t)`. -/
@[expose] noncomputable def confY (Φ : ℝ → Phase d → Phase d) (z : Phase d) (u : ℝ) : Pos d :=
  (1 - u) • (Φ (confT u) z).1

/-- `E_u = F[ρ_τ]`: the field of the density in conformal variables (`scaleDatum (1-u)` is `ρ_τ(y) = (1+t)^d ρ_t((1+t) y)`). -/
@[expose] noncomputable def confE (s : ℝ) (f : ℝ → Phase d → ℝ) (u : ℝ) : Pos d → Pos d :=
  rieszFieldSmooth s (scaleDatum (1 - u) (f (confT u)))

/-- `Y'(u) = (1+t) V - X`. -/
@[expose] noncomputable def confW (Φ : ℝ → Phase d → Phase d) (z : Phase d) (u : ℝ) : Pos d :=
  (1 - u)⁻¹ • (Φ (confT u) z).2 - (Φ (confT u) z).1

theorem confT_nonneg {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) : 0 ≤ confT u :=
  div_nonneg h0 (by linarith)

theorem confT_mono {u v : ℝ} (huv : u ≤ v) (hv : v < 1) : confT u ≤ confT v := by
  unfold confT
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem hasDerivAt_confT {u : ℝ} (hu : u ≠ 1) : HasDerivAt confT (((1 - u) ^ 2)⁻¹) u := by
  have h1 : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
  have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
  have hne : (1 - u) ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
  have h3 := h1.div h2 hne
  have e : confT = fun x : ℝ => x / (1 - x) := rfl
  rw [e]
  convert h3 using 1
  field_simp
  ring

theorem hasDerivAt_one_sub (u : ℝ) : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
  simpa using (hasDerivAt_id u).const_sub 1

theorem hasDerivAt_inv_one_sub {u : ℝ} (hu : u ≠ 1) :
    HasDerivAt (fun x : ℝ => (1 - x)⁻¹) (((1 - u) ^ 2)⁻¹) u := by
  have hne : (1 - u) ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
  have h := (hasDerivAt_one_sub u).inv hne
  convert h using 1
  field_simp

theorem aux_smul_1 (a : ℝ) (ha : a ≠ 0) (V X : Pos d) :
    a • ((a ^ 2)⁻¹ • V) + (-1 : ℝ) • X = a⁻¹ • V - X := by
  rw [smul_smul, neg_smul, one_smul, ← sub_eq_add_neg]
  congr 2
  field_simp

theorem aux_smul_2 (a : ℝ) (ha : a ≠ 0) (V Q : Pos d) :
    a⁻¹ • ((a ^ 2)⁻¹ • Q) + (a ^ 2)⁻¹ • V - (a ^ 2)⁻¹ • V = (a ^ 3)⁻¹ • Q := by
  rw [add_sub_cancel_right, smul_smul]
  congr 1
  field_simp


/-! ### The characteristic flow in conformal variables -/

theorem flow_deriv {s lam T : ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s lam f 0 T Φ) (z : Phase d) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => (Φ u z).1) (Φ t z).2 (Icc 0 T) t ∧
    HasDerivWithinAt (fun u => (Φ u z).2) (lam • rieszFieldSmooth s (f t) (Φ t z).1) (Icc 0 T) t := by
  have h0 := hΦ.2 z t ht
  have h : HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, lam • rieszFieldSmooth s (f t) (Φ t z).1)
      (Icc 0 T) t := by simpa using h0
  refine ⟨?_, ?_⟩
  · have h1 := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt t h
    exact h1
  · have h1 := (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt t h
    exact h1

theorem maps_confT {ustar T : ℝ} (hu1 : ustar < 1) (hTu : confT ustar ≤ T) :
    MapsTo confT (Icc 0 ustar) (Icc 0 T) := fun _ hv =>
  ⟨confT_nonneg hv.1 (lt_of_le_of_lt hv.2 hu1), (confT_mono hv.2 hu1).trans hTu⟩

theorem hasDerivWithinAt_confX {s lam T ustar : ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s lam f 0 T Φ) (z : Phase d) (hu1 : ustar < 1) (hTu : confT ustar ≤ T)
    {u : ℝ} (hu : u ∈ Icc 0 ustar) :
    HasDerivWithinAt (fun v => (Φ (confT v) z).1) (((1 - u) ^ 2)⁻¹ • (Φ (confT u) z).2)
      (Icc 0 ustar) u := by
  have hu1' : u < 1 := lt_of_le_of_lt hu.2 hu1
  have hmem : confT u ∈ Icc 0 T := maps_confT hu1 hTu hu
  have hτ : HasDerivWithinAt confT (((1 - u) ^ 2)⁻¹) (Icc 0 ustar) u :=
    (hasDerivAt_confT hu1'.ne).hasDerivWithinAt
  have hX := (flow_deriv hΦ z hmem).1
  exact hX.scomp u hτ (maps_confT hu1 hTu)

theorem hasDerivWithinAt_confY {s lam T ustar : ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s lam f 0 T Φ) (z : Phase d) (hu1 : ustar < 1) (hTu : confT ustar ≤ T)
    {u : ℝ} (hu : u ∈ Icc 0 ustar) :
    HasDerivWithinAt (confY Φ z) (confW Φ z u) (Icc 0 ustar) u := by
  have hu1' : u < 1 := lt_of_le_of_lt hu.2 hu1
  have hXc := hasDerivWithinAt_confX hΦ z hu1 hTu hu
  have hc : HasDerivWithinAt (fun v : ℝ => 1 - v) (-1) (Icc 0 ustar) u :=
    (hasDerivAt_one_sub u).hasDerivWithinAt
  have h := hc.smul hXc
  have e := aux_smul_1 (1 - u) (sub_ne_zero.2 hu1'.ne') (Φ (confT u) z).2 (Φ (confT u) z).1
  unfold confW
  rw [← e]
  exact h

theorem hasDerivWithinAt_confW {s lam T ustar : ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s lam f 0 T Φ) (z : Phase d) (hu1 : ustar < 1) (hTu : confT ustar ≤ T)
    {u : ℝ} (hu : u ∈ Icc 0 ustar) :
    HasDerivWithinAt (confW Φ z)
      (((1 - u) ^ 3)⁻¹ • (lam • rieszFieldSmooth s (f (confT u)) (Φ (confT u) z).1)) (Icc 0 ustar) u := by
  have hu1' : u < 1 := lt_of_le_of_lt hu.2 hu1
  have hmem : confT u ∈ Icc 0 T := maps_confT hu1 hTu hu
  have hτ : HasDerivWithinAt confT (((1 - u) ^ 2)⁻¹) (Icc 0 ustar) u :=
    (hasDerivAt_confT hu1'.ne).hasDerivWithinAt
  have hXc := hasDerivWithinAt_confX hΦ z hu1 hTu hu
  have hV := (flow_deriv hΦ z hmem).2
  have hVc : HasDerivWithinAt (fun v => (Φ (confT v) z).2)
      (((1 - u) ^ 2)⁻¹ • (lam • rieszFieldSmooth s (f (confT u)) (Φ (confT u) z).1)) (Icc 0 ustar) u :=
    hV.scomp u hτ (maps_confT hu1 hTu)
  have hinv : HasDerivWithinAt (fun v : ℝ => (1 - v)⁻¹) (((1 - u) ^ 2)⁻¹) (Icc 0 ustar) u :=
    (hasDerivAt_inv_one_sub hu1'.ne).hasDerivWithinAt
  have h := (hinv.smul hVc).sub hXc
  have e := aux_smul_2 (1 - u) (sub_ne_zero.2 hu1'.ne') (Φ (confT u) z).2
    (lam • rieszFieldSmooth s (f (confT u)) (Φ (confT u) z).1)
  unfold confW
  rw [← e]
  exact h


/-! ### The conformal system (eq:conformal) -/

theorem aux_scalar (a s lam : ℝ) (ha : 0 < a) (F : Pos d) :
    (a ^ 3)⁻¹ • (lam • F) = lam • (a ^ (s - 2) • ((a ^ (s + 1))⁻¹ • F)) := by
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  have h3 : a ^ ((3 : ℕ) : ℝ) = a ^ 3 := Real.rpow_natCast a 3
  have h1 : a ^ (s - 2) = a ^ (s + 1) / a ^ 3 := by
    rw [show s - 2 = (s + 1) - ((3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_sub ha, h3]
  have h2 : a ^ (s + 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have h4 : a ^ 3 ≠ 0 := pow_ne_zero 3 ha.ne'
  rw [h1]
  field_simp

theorem continuous_field_projIcc {s lam T : ℝ} {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ}
    (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hT : 0 < T) (hsol : IsSmoothRieszSol s lam f₀ 0 T f) :
    Continuous fun p : ℝ × Pos d => rieszFieldSmooth s (f ((projIcc 0 T hT.le p.1 : Icc 0 T) : ℝ)) p.2 := by
  have h := continuous_iteratedFDeriv_rieszFieldSmooth_projIcc hs hT hsol.smooth hsol.decay 0
  have h3 : Continuous (fun p : ℝ × Pos d => iteratedFDeriv ℝ 0
      (rieszFieldSmooth s (f ((projIcc 0 T hT.le p.1 : Icc 0 T) : ℝ))) p.2 (0 : Fin 0 → Pos d)) :=
    (continuous_eval_const (0 : Fin 0 → Pos d)).comp h
  have e : (fun p : ℝ × Pos d => iteratedFDeriv ℝ 0
      (rieszFieldSmooth s (f ((projIcc 0 T hT.le p.1 : Icc 0 T) : ℝ))) p.2 (0 : Fin 0 → Pos d)) =
      fun p : ℝ × Pos d => rieszFieldSmooth s (f ((projIcc 0 T hT.le p.1 : Icc 0 T) : ℝ)) p.2 :=
    funext fun p => iteratedFDeriv_zero_apply _
  rw [e] at h3
  exact h3

/-- **The field dilation identity of P5**: for `A = (1+t)⁻¹`, `F_t((1+t) y) = (1+t)^{-1-s} E_τ(y)` with `E_τ = F[ρ_τ]`,
`ρ_τ = scaleDatum A f_t`; equivalently `F[scaleDatum A f_t](y) = A^{-(s+1)} F[f_t](y/A)`. -/
theorem field_dilation_identity {s lam T t A : ℝ} {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ}
    (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hsol : IsSmoothRieszSol s lam f₀ 0 T f)
    (ht : t ∈ Icc 0 T) (hA : 0 < A) (y : Pos d) :
    rieszFieldSmooth s (scaleDatum A (f t)) y = (A ^ (s + 1))⁻¹ • rieszFieldSmooth s (f t) (A⁻¹ • y) := by
  have hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f t) := contDiff_slice ht hsol.smooth
  have hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ y, ‖y‖ ^ L * ‖iteratedFDeriv ℝ k (f t) y‖ ≤ C := fun k L => by
    obtain ⟨C, hC⟩ := hsol.decay k L
    exact ⟨C, fun y => hC _ ht y k le_rfl⟩
  exact rieszFieldSmooth_scaleDatum hs hA hq hdec y

/-- **P5 (eq:conformal).** For a smooth solution on `[0,T]` with characteristic flow `Φ` and `t(u) = u/(1-u) ≤ T` on `[0,u*]`
(`0 < u* < 1`), the conformal variable `Y(u) = (1-u) X(u/(1-u))` (that is `X/(1+t)`) is `C²` on `[0,u*]` with `Y(0) = ξ`,
`Y'(0) = w = V(0) - X(0)`, `Y' = (1+t) V - X`, and `Y'' = λ (1-u)^{s-2} E_u(Y)` where `E_u = F[ρ_τ]` is the field of the dilated
density (`scaleDatum (1-u)`); the field dilation identity `F_t((1+t)y) = (1+t)^{-1-s} E_τ(y)` is the staged
`rieszFieldSmooth_scaleDatum` (with `A = 1-u = (1+t)⁻¹`). -/
theorem conformal_ode {s lam T ustar : ℝ} {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hT : 0 < T)
    (hsol : IsSmoothRieszSol s lam f₀ 0 T f) (hΦ : IsSmoothCharFlow s lam f 0 T Φ)
    (hu0 : 0 < ustar) (hu1 : ustar < 1) (hTu : confT ustar ≤ T) (z : Phase d) :
    ContDiffOn ℝ 2 (confY Φ z) (Icc 0 ustar) ∧ confY Φ z 0 = z.1 ∧
      derivWithin (confY Φ z) (Icc 0 ustar) 0 = z.2 - z.1 ∧
      (∀ u ∈ Icc (0 : ℝ) ustar, HasDerivWithinAt (confY Φ z)
        ((1 - u)⁻¹ • (Φ (confT u) z).2 - (Φ (confT u) z).1) (Icc 0 ustar) u) ∧
      ∀ u ∈ Icc (0 : ℝ) ustar,
        derivWithin (derivWithin (confY Φ z) (Icc 0 ustar)) (Icc 0 ustar) u =
          lam • ((1 - u) ^ (s - 2) • confE s f u (confY Φ z u)) := by
  have hS : UniqueDiffOn ℝ (Icc (0 : ℝ) ustar) := uniqueDiffOn_Icc hu0
  have hY' : ∀ u ∈ Icc (0 : ℝ) ustar, derivWithin (confY Φ z) (Icc 0 ustar) u = confW Φ z u :=
    fun u hu => (hasDerivWithinAt_confY hΦ z hu1 hTu hu).derivWithin (hS u hu)
  have hW' : ∀ u ∈ Icc (0 : ℝ) ustar, derivWithin (confW Φ z) (Icc 0 ustar) u =
      ((1 - u) ^ 3)⁻¹ • (lam • rieszFieldSmooth s (f (confT u)) (Φ (confT u) z).1) :=
    fun u hu => (hasDerivWithinAt_confW hΦ z hu1 hTu hu).derivWithin (hS u hu)
  have hdiffY : DifferentiableOn ℝ (confY Φ z) (Icc 0 ustar) := fun u hu =>
    (hasDerivWithinAt_confY hΦ z hu1 hTu hu).differentiableWithinAt
  have hdiffW : DifferentiableOn ℝ (confW Φ z) (Icc 0 ustar) := fun u hu =>
    (hasDerivWithinAt_confW hΦ z hu1 hTu hu).differentiableWithinAt
  -- continuity of the right-hand side of the second derivative
  have hXcont : ContinuousOn (fun v => (Φ (confT v) z).1) (Icc 0 ustar) := fun u hu =>
    (hasDerivWithinAt_confX hΦ z hu1 hTu hu).continuousWithinAt
  have hTcont : ContinuousOn confT (Icc 0 ustar) := fun u hu =>
    (hasDerivAt_confT (lt_of_le_of_lt hu.2 hu1).ne).continuousAt.continuousWithinAt
  have hFc : ContinuousOn (fun u => rieszFieldSmooth s (f (confT u)) (Φ (confT u) z).1) (Icc 0 ustar) := by
    have hc := continuous_field_projIcc hs hT hsol
    have hcomp := hc.comp_continuousOn (hTcont.prodMk hXcont)
    refine hcomp.congr (fun u hu => ?_)
    have hmem : confT u ∈ Icc 0 T := maps_confT hu1 hTu hu
    have hp : ((projIcc 0 T hT.le (confT u) : Icc 0 T) : ℝ) = confT u := by
      rw [projIcc_of_mem hT.le hmem]
    simp only [Function.comp, hp]
  have hG : ContinuousOn (fun u : ℝ => ((1 - u) ^ 3)⁻¹ • (lam • rieszFieldSmooth s (f (confT u)) (Φ (confT u) z).1))
      (Icc 0 ustar) := by
    have h1 : ContinuousOn (fun u : ℝ => ((1 - u) ^ 3)⁻¹) (Icc 0 ustar) := by
      refine ContinuousOn.inv₀ (by fun_prop) (fun u hu => ?_)
      exact pow_ne_zero 3 (sub_ne_zero.2 (lt_of_le_of_lt hu.2 hu1).ne')
    exact h1.smul (hFc.const_smul lam)
  have hW1 : ContDiffOn ℝ 1 (confW Φ z) (Icc 0 ustar) :=
    (contDiffOn_one_iff_derivWithin hS).2 ⟨hdiffW, hG.congr hW'⟩
  have hdW : ContDiffOn ℝ 1 (derivWithin (confY Φ z) (Icc 0 ustar)) (Icc 0 ustar) := hW1.congr hY'
  have hCk : ContDiffOn ℝ (1 + 1) (confY Φ z) (Icc 0 ustar) :=
    (contDiffOn_succ_iff_derivWithin hS).2 ⟨hdiffY, fun h => absurd h (by simp), hdW⟩
  refine ⟨?_, ?_, ?_, fun u hu => hasDerivWithinAt_confY hΦ z hu1 hTu hu, ?_⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 from one_add_one_eq_two.symm]
    exact hCk
  · simp [confY, confT, hΦ.1 z]
  · refine (hY' 0 ⟨le_rfl, hu0.le⟩).trans ?_
    simp [confW, confT, hΦ.1 z]
  · intro u hu
    have hu1' : u < 1 := lt_of_le_of_lt hu.2 hu1
    have hmem : confT u ∈ Icc 0 T := maps_confT hu1 hTu hu
    have ha : 0 < 1 - u := by linarith
    rw [derivWithin_congr (fun v hv => hY' v hv) (hY' u hu), hW' u hu]
    -- field dilation identity (P5): E_u(Y_u) = (1-u)^{-(s+1)} F_t(X)
    have hE : confE s f u (confY Φ z u) =
        ((1 - u) ^ (s + 1))⁻¹ • rieszFieldSmooth s (f (confT u)) (Φ (confT u) z).1 := by
      unfold confE confY
      rw [field_dilation_identity hs hsol hmem ha, inv_smul_smul₀ ha.ne']
    rw [hE]
    exact aux_scalar (1 - u) s lam ha _

end KineticRiesz.Impl.LaneH.Packet
