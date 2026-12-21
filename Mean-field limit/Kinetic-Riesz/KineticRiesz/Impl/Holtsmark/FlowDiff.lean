module

public import Mathlib
public import KineticRiesz.Impl.Holtsmark.Volterra
public import KineticRiesz.Impl.Holtsmark.FlowGronwall
public import KineticRiesz.Impl.Holtsmark.ReferencePathGeneric

/- Provenance: ported by lane D from Holtsmark commit 64101df08f34530bccdaaeb276df60b1aee1cf0c,
   file lean/CoulombTracking/LaneA/FlowDiff.lean, source sha256 cba2a475b144af94a59bcae554fcc599595eed8a8c832b9604078398b5a70b97.
   Mechanical changes: module header, public imports, namespace Coulomb.LaneA ->
   KineticRiesz.Impl.Holtsmark, @[expose] on defs, autoImplicit false, public section.
   Non-mechanical repairs (if any) are logged in Workers/D/HOLTSMARK_PORT.md. -/

set_option autoImplicit false

public section

/-!
# Lane A: differentiable dependence of ODE flows on the initial point (abstract C¹ theorem)

For `u z t = z + ∫₀ᵗ H s (u z s) ds` with `H` jointly continuous, `C¹` in the space variable with
jointly continuous derivative `D` and `‖D‖ ≤ L`, the map `z ↦ u z t` is `C¹` with derivative the
solution `Φ z t` of the linearised Volterra equation `Φ = id + ∫ (D s (u z s)) ∘ Φ`, and
`‖Φ z t‖ ≤ exp (L t)`.  All declarations are unconditional.
-/

open MeasureTheory Set Filter Topology intervalIntegral Metric
open scoped Interval

set_option linter.unusedSectionVars false

namespace KineticRiesz.Impl.Holtsmark

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Hypotheses on the field: jointly continuous, `C¹` in the space variable with jointly
continuous derivative `D`, uniformly bounded by `L`. -/
structure IsC1Field (H : ℝ → B → B) (D : ℝ → B → B →L[ℝ] B) (L : ℝ) : Prop where
  cont : Continuous (fun p : ℝ × B => H p.1 p.2)
  hasDeriv : ∀ s y, HasFDerivAt (H s) (D s y) y
  dcont : Continuous (fun p : ℝ × B => D p.1 p.2)
  bound : ∀ s y, ‖D s y‖ ≤ L

variable {H : ℝ → B → B} {D : ℝ → B → B →L[ℝ] B} {L : ℝ}

lemma IsC1Field.L_nonneg (hF : IsC1Field H D L) : 0 ≤ L :=
  (norm_nonneg _).trans (hF.bound 0 0)

lemma IsC1Field.lipschitz (hF : IsC1Field H D L) (s : ℝ) (y y' : B) :
    ‖H s y - H s y'‖ ≤ L * ‖y - y'‖ :=
  Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := H s) (f' := D s)
    (s := univ) (C := L) (fun x _ => (hF.hasDeriv s x).hasFDerivWithinAt)
    (fun x _ => hF.bound s x) convex_univ (mem_univ y') (mem_univ y)

lemma intervalIntegrable_of_continuousOn_Icc {F : Type*} [NormedAddCommGroup F] {f : ℝ → F}
    {T t : ℝ} (hc : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable f volume 0 t :=
  ContinuousOn.intervalIntegrable_of_Icc ht.1 (hc.mono (Icc_subset_Icc_right ht.2))

/-- `s ↦ H s (y s)` is continuous on `[0,T]` when `y` is. -/
lemma IsC1Field.continuousOn_comp (hF : IsC1Field H D L) {y : ℝ → B} {T : ℝ}
    (hy : ContinuousOn y (Icc 0 T)) : ContinuousOn (fun s => H s (y s)) (Icc 0 T) :=
  hF.cont.comp_continuousOn (continuousOn_id.prodMk hy)

lemma IsC1Field.continuousOn_comp_D (hF : IsC1Field H D L) {y : ℝ → B} {T : ℝ}
    (hy : ContinuousOn y (Icc 0 T)) : ContinuousOn (fun s => D s (y s)) (Icc 0 T) :=
  hF.dcont.comp_continuousOn (continuousOn_id.prodMk hy)

/-- Solutions of the integral equation depend Lipschitz-continuously on the initial point. -/
lemma flow_lip_z (hF : IsC1Field H D L) {T : ℝ} {u : B → ℝ → B}
    (hu : ∀ z, ContinuousOn (u z) (Icc 0 T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, u z t = z + ∫ s in (0 : ℝ)..t, H s (u z s))
    (z z' : B) : ∀ t ∈ Icc (0 : ℝ) T, ‖u z t - u z' t‖ ≤ ‖z - z'‖ * Real.exp (L * t) := by
  have hφ : ContinuousOn (fun t => ‖u z t - u z' t‖) (Icc 0 T) :=
    ((hu z).1.sub (hu z').1).norm
  refine gronwall_integral hF.L_nonneg hφ (fun t ht => ?_)
  have hi : IntervalIntegrable (fun s => H s (u z s)) volume 0 t :=
    intervalIntegrable_of_continuousOn_Icc (hF.continuousOn_comp (hu z).1) ht
  have hi' : IntervalIntegrable (fun s => H s (u z' s)) volume 0 t :=
    intervalIntegrable_of_continuousOn_Icc (hF.continuousOn_comp (hu z').1) ht
  have hφi : IntervalIntegrable (fun s => ‖u z s - u z' s‖) volume 0 t :=
    intervalIntegrable_of_continuousOn_Icc hφ ht
  have hdiff : u z t - u z' t = (z - z') + ∫ s in (0 : ℝ)..t, (H s (u z s) - H s (u z' s)) := by
    rw [(hu z).2 t ht, (hu z').2 t ht, intervalIntegral.integral_sub hi hi']; abel
  have hbound : ‖∫ s in (0 : ℝ)..t, (H s (u z s) - H s (u z' s))‖ ≤
      ∫ s in (0 : ℝ)..t, L * ‖u z s - u z' s‖ := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1
      (Eventually.of_forall fun s hs => hF.lipschitz _ _ _) (hφi.const_mul L)
  rw [intervalIntegral.integral_const_mul] at hbound
  calc ‖u z t - u z' t‖ ≤ ‖z - z'‖ + ‖∫ s in (0 : ℝ)..t, (H s (u z s) - H s (u z' s))‖ := by
        rw [hdiff]; exact norm_add_le _ _
    _ ≤ _ := by linarith

/-- Uniform differentiability remainder on `[0,T] × closedBall 0 R` (uses compactness, hence
`ProperSpace`). -/
lemma IsC1Field.uniform_remainder [ProperSpace B] (hF : IsC1Field H D L) (T R : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ s ∈ Icc (0 : ℝ) T, ∀ y : B, ‖y‖ ≤ R → ∀ y' : B,
      ‖y' - y‖ < η → ‖H s y' - H s y - D s y (y' - y)‖ ≤ ε * ‖y' - y‖ := by
  have hS : IsCompact (Icc (0 : ℝ) T ×ˢ closedBall (0 : B) (R + 1)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have huc := hS.uniformContinuousOn_of_continuous hF.dcont.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, ?_⟩
  intro s hs y hy y' hy'
  have hy1 : ‖y' - y‖ < 1 := hy'.trans_le (min_le_right _ _)
  have hyδ : ‖y' - y‖ < δ := hy'.trans_le (min_le_left _ _)
  have hmem : ∀ w ∈ ball y (min δ 1), (s, w) ∈ Icc (0 : ℝ) T ×ˢ closedBall (0 : B) (R + 1) := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    refine ⟨hs, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    calc ‖w‖ = ‖(w - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ 1 + R := add_le_add (hw.le.trans (min_le_right _ _)) hy
      _ = R + 1 := add_comm _ _
  have hymem : (s, y) ∈ Icc (0 : ℝ) T ×ˢ closedBall (0 : B) (R + 1) := by
    refine ⟨hs, ?_⟩
    rw [mem_closedBall, dist_zero_right]; linarith [norm_nonneg y, hy]
  have hb : ∀ w ∈ ball y (min δ 1), ‖D s w - D s y‖ ≤ ε := by
    intro w hw
    have hw' : dist w y < min δ 1 := mem_ball.1 hw
    have hd : dist ((s, w) : ℝ × B) (s, y) < δ := by
      rw [Prod.dist_eq, dist_self]
      exact max_lt hδ (hw'.trans_le (min_le_left _ _))
    have h1 := hδ' (s, w) (hmem w hw) (s, y) hymem hd
    simpa [dist_eq_norm] using h1.le
  have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (f := fun w => H s w - D s y w) (f' := fun w => D s w - D s y) (s := ball y (min δ 1))
    (C := ε) (x := y) (y := y')
    (fun w _ => ((hF.hasDeriv s w).sub (D s y).hasFDerivAt).hasFDerivWithinAt) hb
    (convex_ball _ _) (mem_ball_self (lt_min hδ one_pos))
    (by rw [mem_ball, dist_eq_norm]; exact hy')
  simpa [map_sub, sub_sub_eq_add_sub, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this

/-- Existence of the linearised flow (first variation) along a continuous path `y`. -/
lemma IsC1Field.exists_linearized [CompleteSpace B] (hF : IsC1Field H D L) {T : ℝ} (hT : 0 ≤ T)
    {y : ℝ → B} (hy : ContinuousOn y (Icc 0 T)) :
    ∃ Φ : ℝ → (B →L[ℝ] B), ContinuousOn Φ (Icc 0 T) ∧ ∀ t ∈ Icc (0 : ℝ) T,
      Φ t = ContinuousLinearMap.id ℝ B + ∫ s in (0 : ℝ)..t, (D s (y s)).comp (Φ s) := by
  set yc : ℝ → B := fun r => y (max 0 (min r T)) with hyc
  have hycc : Continuous yc := hy.comp_continuous (by fun_prop) (clamp_mem hT)
  have hyceq : ∀ s ∈ Icc (0 : ℝ) T, yc s = y s := fun s hs => by simp [hyc, clamp_eq hs]
  let Gl : ℝ → (B →L[ℝ] B) → (B →L[ℝ] B) := fun r Ψ => (D r (yc r)).comp Ψ
  have hGc : Continuous (fun p : ℝ × (B →L[ℝ] B) => Gl p.1 p.2) :=
    (hF.dcont.comp (continuous_fst.prodMk (hycc.comp continuous_fst))).clm_comp continuous_snd
  have hGl : ∀ r Ψ Ψ', ‖Gl r Ψ - Gl r Ψ'‖ ≤ L * ‖Ψ - Ψ'‖ := by
    intro r Ψ Ψ'
    simp only [Gl]
    rw [← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hF.bound _ _) (norm_nonneg _))
  obtain ⟨Φ, -, hΦc, hΦe⟩ := exists_volterra_solution (G := Gl)
    (a := fun _ => ContinuousLinearMap.id ℝ B) (L := L) (T := T) hF.L_nonneg hT
    continuous_const hGc hGl
  refine ⟨Φ, hΦc, fun t ht => ?_⟩
  have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  rw [hΦe t ht]
  congr 1
  exact intervalIntegral.integral_congr fun s hs => by simp only [Gl, hyceq s (hsub hs)]

/-- Gronwall bound for the linearised flow. -/
lemma IsC1Field.linearized_bound [CompleteSpace B] (hF : IsC1Field H D L) {T : ℝ} {y : ℝ → B}
    {Φ : ℝ → (B →L[ℝ] B)} (hΦc : ContinuousOn Φ (Icc 0 T))
    (hΦ : ∀ t ∈ Icc (0 : ℝ) T,
      Φ t = ContinuousLinearMap.id ℝ B + ∫ s in (0 : ℝ)..t, (D s (y s)).comp (Φ s)) :
    ∀ t ∈ Icc (0 : ℝ) T, ‖Φ t‖ ≤ Real.exp (L * t) := by
  have hφ : ContinuousOn (fun t => ‖Φ t‖) (Icc 0 T) := hΦc.norm
  have := gronwall_integral (A := 1) hF.L_nonneg hφ (fun t ht => by
    have hφi : IntervalIntegrable (fun s => ‖Φ s‖) volume 0 t :=
      intervalIntegrable_of_continuousOn_Icc hφ ht
    have hbound : ‖∫ s in (0 : ℝ)..t, (D s (y s)).comp (Φ s)‖ ≤
        ∫ s in (0 : ℝ)..t, L * ‖Φ s‖ := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall fun s hs => ?_) (hφi.const_mul L)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hF.bound _ _) (norm_nonneg _))
    rw [intervalIntegral.integral_const_mul] at hbound
    calc ‖Φ t‖ ≤ ‖ContinuousLinearMap.id ℝ B‖ + ‖∫ s in (0 : ℝ)..t, (D s (y s)).comp (Φ s)‖ := by
          rw [hΦ t ht]; exact norm_add_le _ _
      _ ≤ 1 + L * ∫ s in (0 : ℝ)..t, ‖Φ s‖ := add_le_add ContinuousLinearMap.norm_id_le hbound)
  intro t ht
  simpa using this t ht

/-- Key remainder estimate: `u (z+h) t - u z t - Φ z t h = o(‖h‖)`, uniformly in `t ∈ [0,T]`. -/
lemma IsC1Field.flow_remainder [CompleteSpace B] [ProperSpace B] (hF : IsC1Field H D L) {T : ℝ}
    (hT : 0 ≤ T) {u : B → ℝ → B}
    (hu : ∀ z, ContinuousOn (u z) (Icc 0 T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, u z t = z + ∫ s in (0 : ℝ)..t, H s (u z s))
    {Φ : B → ℝ → (B →L[ℝ] B)} (hΦc : ∀ z, ContinuousOn (Φ z) (Icc 0 T))
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      Φ z t = ContinuousLinearMap.id ℝ B + ∫ s in (0 : ℝ)..t, (D s (u z s)).comp (Φ z s))
    (z : B) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : B, ‖h‖ < δ → ∀ t ∈ Icc (0 : ℝ) T,
      ‖u (z + h) t - u z t - Φ z t h‖ ≤ ε * ‖h‖ := by
  have hL := hF.L_nonneg
  obtain ⟨R0, hR0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn (hu z).1
  set c : ℝ := Real.exp (L * T) with hc
  have hc1 : 1 ≤ c := Real.one_le_exp (mul_nonneg hL hT)
  have hcle : ∀ t ∈ Icc (0 : ℝ) T, Real.exp (L * t) ≤ c := fun t ht =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hL)
  set ε' : ℝ := ε / (1 + T * c ^ 2) with hε'
  have hε'pos : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨η, hη0, hη1, hη⟩ := hF.uniform_remainder T R0 hε'pos
  refine ⟨η / (c + 1), by positivity, fun h hh t ht => ?_⟩
  have hhη : c * ‖h‖ < η := by
    have : ‖h‖ * (c + 1) < η := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < c + 1)).1 hh
      exact this
    nlinarith [norm_nonneg h]
  -- Lipschitz dependence
  have hlz : ∀ s ∈ Icc (0 : ℝ) T, ‖u (z + h) s - u z s‖ ≤ c * ‖h‖ := by
    intro s hs
    have := flow_lip_z hF hu (z + h) z s hs
    simp only [add_sub_cancel_left] at this
    calc _ ≤ ‖h‖ * Real.exp (L * s) := this
      _ ≤ ‖h‖ * c := mul_le_mul_of_nonneg_left (hcle s hs) (norm_nonneg _)
      _ = c * ‖h‖ := mul_comm _ _
  -- the remainder path
  set δf : ℝ → B := fun r => u (z + h) r - u z r - Φ z r h with hδf
  have hΦh : ContinuousOn (fun r => Φ z r h) (Icc 0 T) := (hΦc z).clm_apply continuousOn_const
  have hδc : ContinuousOn δf (Icc 0 T) := (((hu (z + h)).1.sub (hu z).1)).sub hΦh
  have hAc : ContinuousOn (fun s => D s (u z s)) (Icc 0 T) := hF.continuousOn_comp_D (hu z).1
  set Ψ : ℝ → B := fun s => H s (u (z + h) s) - H s (u z s) - D s (u z s) (Φ z s h) with hΨ
  have hΨc : ContinuousOn Ψ (Icc 0 T) :=
    ((hF.continuousOn_comp (hu (z + h)).1).sub (hF.continuousOn_comp (hu z).1)).sub
      (hAc.clm_apply hΦh)
  have hδeq : ∀ r ∈ Icc (0 : ℝ) T, δf r = ∫ s in (0 : ℝ)..r, Ψ s := by
    intro r hr
    have i1 := intervalIntegrable_of_continuousOn_Icc (hF.continuousOn_comp (hu (z + h)).1) hr
    have i2 := intervalIntegrable_of_continuousOn_Icc (hF.continuousOn_comp (hu z).1) hr
    have i3 := intervalIntegrable_of_continuousOn_Icc (hAc.clm_apply hΦh) hr
    have i4 := intervalIntegrable_of_continuousOn_Icc (hAc.clm_comp (hΦc z)) hr
    have hcomm : (∫ s in (0 : ℝ)..r, (D s (u z s)).comp (Φ z s)) h =
        ∫ s in (0 : ℝ)..r, D s (u z s) (Φ z s h) := by
      have := (ContinuousLinearMap.apply ℝ B h).intervalIntegral_comp_comm i4
      simpa using this.symm
    simp only [hδf, hΨ]
    rw [hΦ z r hr, (hu (z + h)).2 r hr, (hu z).2 r hr, add_apply, hcomm,
      intervalIntegral.integral_sub (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2]
    simp only [ContinuousLinearMap.id_apply]
    abel
  -- pointwise bound for the integrand
  have hΨb : ∀ s ∈ Icc (0 : ℝ) T, ‖Ψ s‖ ≤ ε' * (c * ‖h‖) + L * ‖δf s‖ := by
    intro s hs
    have hsmall : ‖u (z + h) s - u z s‖ < η :=
      lt_of_le_of_lt (hlz s hs) hhη
    have hρ := hη s hs (u z s) (hR0 s hs) (u (z + h) s) hsmall
    have hdecomp : Ψ s = (H s (u (z + h) s) - H s (u z s) - D s (u z s) (u (z + h) s - u z s)) +
        D s (u z s) (δf s) := by
      simp only [hΨ, hδf, map_sub]; abel
    rw [hdecomp]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact hρ.trans (mul_le_mul_of_nonneg_left (hlz s hs) hε'pos.le)
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hF.bound _ _) (norm_nonneg _))
  -- Gronwall
  have hφ : ContinuousOn (fun r => ‖δf r‖) (Icc 0 T) := hδc.norm
  have key := gronwall_integral (A := T * (ε' * (c * ‖h‖))) hF.L_nonneg hφ (fun r hr => by
    have hφi : IntervalIntegrable (fun s => ‖δf s‖) volume 0 r :=
      intervalIntegrable_of_continuousOn_Icc hφ hr
    have hr' : 0 ≤ r := hr.1
    have hbnd : ‖∫ s in (0 : ℝ)..r, Ψ s‖ ≤
        ∫ s in (0 : ℝ)..r, (ε' * (c * ‖h‖) + L * ‖δf s‖) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hr'
        (Eventually.of_forall fun s hs => hΨb s ⟨hs.1.le, hs.2.trans hr.2⟩) ?_
      exact (intervalIntegrable_const).add (hφi.const_mul L)
    have e1 : ∫ s in (0 : ℝ)..r, (ε' * (c * ‖h‖)) = r * (ε' * (c * ‖h‖)) := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have e2 : ∫ s in (0 : ℝ)..r, L * ‖δf s‖ = L * ∫ s in (0 : ℝ)..r, ‖δf s‖ :=
      intervalIntegral.integral_const_mul _ _
    rw [intervalIntegral.integral_add intervalIntegrable_const (hφi.const_mul L), e1, e2]
      at hbnd
    rw [hδeq r hr]
    refine hbnd.trans ?_
    have : r * (ε' * (c * ‖h‖)) ≤ T * (ε' * (c * ‖h‖)) :=
      mul_le_mul_of_nonneg_right hr.2 (by positivity)
    linarith)
  have hfin := key t ht
  have hcz : Real.exp (L * t) ≤ c := hcle t ht
  have hA : 0 ≤ T * (ε' * (c * ‖h‖)) := by positivity
  calc ‖u (z + h) t - u z t - Φ z t h‖ = ‖δf t‖ := rfl
    _ ≤ T * (ε' * (c * ‖h‖)) * Real.exp (L * t) := hfin
    _ ≤ T * (ε' * (c * ‖h‖)) * c := mul_le_mul_of_nonneg_left hcz hA
    _ = (T * c ^ 2 * ε') * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [hε']
      have : 0 < 1 + T * c ^ 2 := by positivity
      rw [mul_div_assoc', div_le_iff₀ this]
      nlinarith [mul_nonneg hT (sq_nonneg c)]

/-- Uniform modulus of continuity of `D` on `[0,T] × closedBall 0 (R+1)`, in the form needed below. -/
lemma IsC1Field.uniform_D [ProperSpace B] (hF : IsC1Field H D L) (T R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ s ∈ Icc (0 : ℝ) T, ∀ y : B, ‖y‖ ≤ R → ∀ y' : B,
      ‖y' - y‖ < η → ‖D s y' - D s y‖ ≤ ε := by
  have hS : IsCompact (Icc (0 : ℝ) T ×ˢ closedBall (0 : B) (R + 1)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have huc := hS.uniformContinuousOn_of_continuous hF.dcont.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, ?_⟩
  intro s hs y hy y' hy'
  have hy1 : ‖y' - y‖ < 1 := hy'.trans_le (min_le_right _ _)
  have hyδ : ‖y' - y‖ < δ := hy'.trans_le (min_le_left _ _)
  have hm1 : (s, y') ∈ Icc (0 : ℝ) T ×ˢ closedBall (0 : B) (R + 1) := by
    refine ⟨hs, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    calc ‖y'‖ = ‖(y' - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖y' - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ 1 + R := add_le_add hy1.le hy
      _ = R + 1 := add_comm _ _
  have hm2 : (s, y) ∈ Icc (0 : ℝ) T ×ˢ closedBall (0 : B) (R + 1) := by
    refine ⟨hs, ?_⟩
    rw [mem_closedBall, dist_zero_right]; linarith [norm_nonneg y, hy]
  have hd : dist ((s, y') : ℝ × B) (s, y) < δ := by
    rw [Prod.dist_eq, dist_self, dist_eq_norm]
    exact max_lt hδ hyδ
  have h1 := hδ' (s, y') hm1 (s, y) hm2 hd
  simpa [dist_eq_norm] using h1.le

/-- Continuity of the first variation in the initial point. -/
lemma IsC1Field.linearized_continuousAt [CompleteSpace B] [ProperSpace B]
    (hF : IsC1Field H D L) {T : ℝ} (hT : 0 ≤ T) {u : B → ℝ → B}
    (hu : ∀ z, ContinuousOn (u z) (Icc 0 T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, u z t = z + ∫ s in (0 : ℝ)..t, H s (u z s))
    {Φ : B → ℝ → (B →L[ℝ] B)} (hΦc : ∀ z, ContinuousOn (Φ z) (Icc 0 T))
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      Φ z t = ContinuousLinearMap.id ℝ B + ∫ s in (0 : ℝ)..t, (D s (u z s)).comp (Φ z s))
    (z : B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : ContinuousAt (fun z => Φ z t) z := by
  have hL := hF.L_nonneg
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨R0, hR0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn (hu z).1
  set c : ℝ := Real.exp (L * T) with hc
  have hc1 : 1 ≤ c := Real.one_le_exp (mul_nonneg hL hT)
  have hcle : ∀ t ∈ Icc (0 : ℝ) T, Real.exp (L * t) ≤ c := fun t ht =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hL)
  set ε' : ℝ := ε / (2 * (1 + T * c ^ 2)) with hε'
  have hε'pos : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨η, hη0, hη1, hη⟩ := hF.uniform_D T R0 hε'pos
  refine ⟨η / (c + 1), by positivity, fun z' hz' => ?_⟩
  set h : B := z' - z with hh
  have hhn : ‖h‖ < η / (c + 1) := by rw [hh, ← dist_eq_norm]; exact hz'
  have hhη : c * ‖h‖ < η := by
    have : ‖h‖ * (c + 1) < η := (lt_div_iff₀ (by positivity : (0 : ℝ) < c + 1)).1 hhn
    nlinarith [norm_nonneg h]
  have hlz : ∀ s ∈ Icc (0 : ℝ) T, ‖u z' s - u z s‖ ≤ c * ‖h‖ := by
    intro s hs
    have := flow_lip_z hF hu z' z s hs
    calc _ ≤ ‖z' - z‖ * Real.exp (L * s) := this
      _ ≤ ‖h‖ * c := mul_le_mul (le_of_eq (by rw [hh])) (hcle s hs) (Real.exp_pos _).le
            (norm_nonneg _)
      _ = c * ‖h‖ := mul_comm _ _
  -- bound for the first variation at `z`
  have hΦz : ∀ s ∈ Icc (0 : ℝ) T, ‖Φ z s‖ ≤ c := fun s hs =>
    (hF.linearized_bound (hΦc z) (hΦ z) s hs).trans (hcle s hs)
  set Ψ : ℝ → (B →L[ℝ] B) := fun r => Φ z' r - Φ z r with hΨ
  have hΨc : ContinuousOn Ψ (Icc 0 T) := (hΦc z').sub (hΦc z)
  have hAc' : ContinuousOn (fun s => D s (u z' s)) (Icc 0 T) := hF.continuousOn_comp_D (hu z').1
  have hAc : ContinuousOn (fun s => D s (u z s)) (Icc 0 T) := hF.continuousOn_comp_D (hu z).1
  set Θ : ℝ → (B →L[ℝ] B) := fun s =>
    (D s (u z' s)).comp (Ψ s) + ((D s (u z' s)) - (D s (u z s))).comp (Φ z s) with hΘ
  have hΘeq : ∀ r ∈ Icc (0 : ℝ) T, Ψ r = ∫ s in (0 : ℝ)..r, Θ s := by
    intro r hr
    have i1 := intervalIntegrable_of_continuousOn_Icc (hAc'.clm_comp (hΦc z')) hr
    have i2 := intervalIntegrable_of_continuousOn_Icc (hAc.clm_comp (hΦc z)) hr
    simp only [hΨ, hΘ]
    rw [hΦ z' r hr, hΦ z r hr, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub i1 i2]
    apply intervalIntegral.integral_congr
    intro s hs
    simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
    abel
  have hΘb : ∀ s ∈ Icc (0 : ℝ) T, ‖Θ s‖ ≤ ε' * c + L * ‖Ψ s‖ := by
    intro s hs
    have hsmall : ‖u z' s - u z s‖ < η := lt_of_le_of_lt (hlz s hs) hhη
    have hD' := hη s hs (u z s) (hR0 s hs) (u z' s) hsmall
    refine (norm_add_le _ _).trans ?_
    rw [add_comm (ε' * c)]
    refine add_le_add ?_ ?_
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hF.bound _ _) (norm_nonneg _))
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hD' (hΦz s hs) (norm_nonneg _) hε'pos.le)
  have hφ : ContinuousOn (fun r => ‖Ψ r‖) (Icc 0 T) := hΨc.norm
  have key := gronwall_integral (A := T * (ε' * c)) hL hφ (fun r hr => by
    have hφi : IntervalIntegrable (fun s => ‖Ψ s‖) volume 0 r :=
      intervalIntegrable_of_continuousOn_Icc hφ hr
    have hbnd : ‖∫ s in (0 : ℝ)..r, Θ s‖ ≤ ∫ s in (0 : ℝ)..r, (ε' * c + L * ‖Ψ s‖) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hr.1
        (Eventually.of_forall fun s hs => hΘb s ⟨hs.1.le, hs.2.trans hr.2⟩) ?_
      exact (intervalIntegrable_const).add (hφi.const_mul L)
    have e1 : ∫ s in (0 : ℝ)..r, (ε' * c) = r * (ε' * c) := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have e2 : ∫ s in (0 : ℝ)..r, L * ‖Ψ s‖ = L * ∫ s in (0 : ℝ)..r, ‖Ψ s‖ :=
      intervalIntegral.integral_const_mul _ _
    rw [intervalIntegral.integral_add intervalIntegrable_const (hφi.const_mul L), e1, e2] at hbnd
    have : r * (ε' * c) ≤ T * (ε' * c) := mul_le_mul_of_nonneg_right hr.2 (by positivity)
    rw [hΘeq r hr]
    refine hbnd.trans ?_
    linarith)
  have hfin := key t ht
  have hA : 0 ≤ T * (ε' * c) := by positivity
  rw [dist_eq_norm]
  have hfin' : ‖Φ z' t - Φ z t‖ ≤ T * (ε' * c) * c :=
    hfin.trans (mul_le_mul_of_nonneg_left (hcle t ht) hA)
  refine lt_of_le_of_lt hfin' ?_
  have hpos : 0 < 1 + T * c ^ 2 := by positivity
  calc T * (ε' * c) * c = ε' * (T * c ^ 2) := by ring
    _ < ε := by
      rw [hε']
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [mul_nonneg hT (sq_nonneg c)]

/-- The first variation is the Fréchet derivative of the flow in the initial point. -/
lemma IsC1Field.hasFDerivAt_flow [CompleteSpace B] [ProperSpace B] (hF : IsC1Field H D L)
    {T : ℝ} (hT : 0 ≤ T) {u : B → ℝ → B}
    (hu : ∀ z, ContinuousOn (u z) (Icc 0 T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, u z t = z + ∫ s in (0 : ℝ)..t, H s (u z s))
    {Φ : B → ℝ → (B →L[ℝ] B)} (hΦc : ∀ z, ContinuousOn (Φ z) (Icc 0 T))
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      Φ z t = ContinuousLinearMap.id ℝ B + ∫ s in (0 : ℝ)..t, (D s (u z s)).comp (Φ z s))
    (z : B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : HasFDerivAt (fun z => u z t) (Φ z t) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := hF.flow_remainder hT hu hΦc hΦ z hε
  filter_upwards [Metric.ball_mem_nhds (0 : B) hδ] with h hh
  have := hδ' h (by simpa using hh) t ht
  simpa using this

/-- **Differentiable dependence on the initial point (abstract C¹ theorem).**
For a `C¹` field `H` (jointly continuous, `C¹` in space with jointly continuous derivative `D`,
`‖D‖ ≤ L`) on a finite-dimensional (proper) real Banach space, the solutions `u z` of
`u z t = z + ∫₀ᵗ H s (u z s) ds` on `[0,T]` have `z ↦ u z t` of class `C¹`; its derivative `Φ z t`
solves the linearised equation `Φ = id + ∫ (D s (u z s)) ∘ Φ`, and `‖Φ z t‖ ≤ exp (L t)`. -/
theorem IsC1Field.flow_c1 [CompleteSpace B] [ProperSpace B] (hF : IsC1Field H D L)
    {T : ℝ} (hT : 0 ≤ T) {u : B → ℝ → B}
    (hu : ∀ z, ContinuousOn (u z) (Icc 0 T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, u z t = z + ∫ s in (0 : ℝ)..t, H s (u z s)) :
    ∃ Φ : B → ℝ → (B →L[ℝ] B),
      (∀ z, ContinuousOn (Φ z) (Icc 0 T) ∧ ∀ t ∈ Icc (0 : ℝ) T,
        Φ z t = ContinuousLinearMap.id ℝ B +
          ∫ s in (0 : ℝ)..t, (D s (u z s)).comp (Φ z s)) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        (∀ z, HasFDerivAt (fun z => u z t) (Φ z t) z) ∧ Continuous (fun z => Φ z t) ∧
        ContDiff ℝ 1 (fun z => u z t) ∧ ∀ z, ‖Φ z t‖ ≤ Real.exp (L * t) := by
  have hex : ∀ z, ∃ Φ : ℝ → (B →L[ℝ] B), ContinuousOn Φ (Icc 0 T) ∧ ∀ t ∈ Icc (0 : ℝ) T,
      Φ t = ContinuousLinearMap.id ℝ B + ∫ s in (0 : ℝ)..t, (D s (u z s)).comp (Φ s) :=
    fun z => hF.exists_linearized hT (hu z).1
  choose Φ hΦc hΦ using hex
  refine ⟨Φ, fun z => ⟨hΦc z, hΦ z⟩, fun t ht => ?_⟩
  have hd : ∀ z, HasFDerivAt (fun z => u z t) (Φ z t) z := fun z =>
    hF.hasFDerivAt_flow hT hu hΦc hΦ z ht
  have hcont : Continuous (fun z => Φ z t) :=
    continuous_iff_continuousAt.2 fun z => hF.linearized_continuousAt hT hu hΦc hΦ z ht
  refine ⟨hd, hcont, ?_, fun z => hF.linearized_bound (hΦc z) (hΦ z) t ht⟩
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z => (hd z).differentiableAt, ?_⟩
  have : fderiv ℝ (fun z => u z t) = fun z => Φ z t := funext fun z => (hd z).fderiv
  rw [this]; exact hcont

end KineticRiesz.Impl.Holtsmark
