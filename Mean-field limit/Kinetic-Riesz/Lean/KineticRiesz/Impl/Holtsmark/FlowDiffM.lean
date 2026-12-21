module

public import Mathlib
public import KineticRiesz.Impl.Holtsmark.Volterra
public import KineticRiesz.Impl.Holtsmark.VolterraCar
public import KineticRiesz.Impl.Holtsmark.FlowGronwall
public import KineticRiesz.Impl.Holtsmark.ReferencePathGeneric

/- Provenance: ported by lane D from Holtsmark commit 64101df08f34530bccdaaeb276df60b1aee1cf0c,
   file lean/CoulombTracking/LaneA/FlowDiffM.lean, source sha256 840eef4cb1033cc8d7563a803a33379a59694d5925c0822c3fc6d7c81ed070e5.
   Mechanical changes: module header, public imports, namespace Coulomb.LaneA ->
   KineticRiesz.Impl.Holtsmark, @[expose] on defs, autoImplicit false, public section.
   Non-mechanical repairs (if any) are logged in Workers/D/HOLTSMARK_PORT.md. -/

set_option autoImplicit false

public section

/-!
# Lane A: C¹ dependence of ODE flows on the initial point, measurable-in-time coefficients

Version of `FlowDiff.lean` in which the derivative `D s y` of the field is only *jointly measurable*
(and continuous in `y` for each `s`), not jointly continuous.  The linearised equation then has
bounded measurable coefficients (Caratheodory), and the remainder is controlled by dominated
convergence instead of uniform continuity.  All declarations are unconditional.
-/

open MeasureTheory Set Filter Topology intervalIntegral Metric
open scoped Interval

set_option linter.unusedSectionVars false

namespace KineticRiesz.Impl.Holtsmark

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [FiniteDimensional ℝ B]

/-- Field with jointly continuous `H`, `C¹` in the state with derivative `D` jointly *measurable*,
continuous in the state, and bounded by `L`. -/
structure IsC1FieldM (H : ℝ → B → B) (D : ℝ → B → B →L[ℝ] B) (L : ℝ) : Prop where
  cont : Continuous (fun p : ℝ × B => H p.1 p.2)
  hasDeriv : ∀ s y, HasFDerivAt (H s) (D s y) y
  dmeas : Measurable (fun p : ℝ × B => D p.1 p.2)
  dcont_y : ∀ s, Continuous (D s)
  bound : ∀ s y, ‖D s y‖ ≤ L

lemma intervalIntegrable_of_meas_le {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F] {g : ℝ → F} {φ : ℝ → ℝ} (hg : Measurable g)
    (hφ : Continuous φ) (hle : ∀ s, ‖g s‖ ≤ φ s) (a b : ℝ) : IntervalIntegrable g volume a b :=
  (hφ.intervalIntegrable a b).mono_fun' hg.aestronglyMeasurable (Eventually.of_forall hle)

lemma measurable_clm_apply' {A : ℝ → B →L[ℝ] B} {ψ : ℝ → B} (hA : Measurable A)
    (hψ : Measurable ψ) : Measurable (fun s => A s (ψ s)) :=
  (continuous_fst.clm_apply continuous_snd : Continuous fun p : (B →L[ℝ] B) × B => p.1 p.2).measurable.comp
    (hA.prodMk hψ)

lemma measurable_clm_comp' {A Ψ : ℝ → B →L[ℝ] B} (hA : Measurable A) (hΨ : Measurable Ψ) :
    Measurable (fun s => (A s).comp (Ψ s)) :=
  (continuous_fst.clm_comp continuous_snd :
    Continuous fun p : (B →L[ℝ] B) × (B →L[ℝ] B) => p.1.comp p.2).measurable.comp (hA.prodMk hΨ)

variable {H : ℝ → B → B} {D : ℝ → B → B →L[ℝ] B} {L : ℝ}

lemma IsC1FieldM.L_nonneg (hF : IsC1FieldM H D L) : 0 ≤ L :=
  (norm_nonneg _).trans (hF.bound 0 0)

lemma IsC1FieldM.lipschitz (hF : IsC1FieldM H D L) (s : ℝ) (y y' : B) :
    ‖H s y - H s y'‖ ≤ L * ‖y - y'‖ :=
  Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := H s) (f' := D s)
    (s := univ) (C := L) (fun x _ => (hF.hasDeriv s x).hasFDerivWithinAt)
    (fun x _ => hF.bound s x) convex_univ (mem_univ y') (mem_univ y)

lemma IsC1FieldM.cont_comp (hF : IsC1FieldM H D L) {y : ℝ → B} (hy : Continuous y) :
    Continuous (fun s => H s (y s)) :=
  hF.cont.comp (continuous_id.prodMk hy)

lemma IsC1FieldM.meas_D (hF : IsC1FieldM H D L) {y : ℝ → B} (hy : Continuous y) :
    Measurable (fun s => D s (y s)) :=
  hF.dmeas.comp (measurable_id.prodMk hy.measurable)

/-- Solutions depend Lipschitz-continuously on the initial point. -/
lemma flow_lip_zM (hF : IsC1FieldM H D L) {T : ℝ} {u : B → ℝ → B}
    (hu : ∀ z, Continuous (u z) ∧
      ∀ t ∈ Icc (0 : ℝ) T, u z t = z + ∫ s in (0 : ℝ)..t, H s (u z s))
    (z z' : B) : ∀ t ∈ Icc (0 : ℝ) T, ‖u z t - u z' t‖ ≤ ‖z - z'‖ * Real.exp (L * t) := by
  have hφ : ContinuousOn (fun t => ‖u z t - u z' t‖) (Icc 0 T) :=
    (((hu z).1.sub (hu z').1).norm).continuousOn
  refine gronwall_integral hF.L_nonneg hφ (fun t ht => ?_)
  have hi : IntervalIntegrable (fun s => H s (u z s)) volume 0 t :=
    (hF.cont_comp (hu z).1).intervalIntegrable _ _
  have hi' : IntervalIntegrable (fun s => H s (u z' s)) volume 0 t :=
    (hF.cont_comp (hu z').1).intervalIntegrable _ _
  have hφi : IntervalIntegrable (fun s => ‖u z s - u z' s‖) volume 0 t :=
    (((hu z).1.sub (hu z').1).norm).intervalIntegrable _ _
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

/-- Existence of the first variation along a continuous path (bounded measurable coefficients). -/
lemma IsC1FieldM.exists_linearized (hF : IsC1FieldM H D L) {T : ℝ} (hT : 0 ≤ T) {y : ℝ → B}
    (hy : Continuous y) :
    ∃ Φ : ℝ → (B →L[ℝ] B), Continuous Φ ∧ (∀ t, ‖Φ t‖ ≤ Real.exp (L * T)) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        Φ t = ContinuousLinearMap.id ℝ B + ∫ s in (0 : ℝ)..t, (D s (y s)).comp (Φ s) := by
  have hL := hF.L_nonneg
  let Gl : ℝ → (B →L[ℝ] B) → (B →L[ℝ] B) := fun r Ψ => (D r (y r)).comp Ψ
  have hGl : ∀ r Ψ Ψ', ‖Gl r Ψ - Gl r Ψ'‖ ≤ L * ‖Ψ - Ψ'‖ := by
    intro r Ψ Ψ'
    simp only [Gl]
    rw [← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hF.bound _ _) (norm_nonneg _))
  have hGi : PathInt Gl := by
    intro Ψ hΨ a b
    refine intervalIntegrable_of_meas_le (φ := fun s => L * ‖Ψ s‖) ?_ (by fun_prop) (fun s => ?_) a b
    · exact measurable_clm_comp' (hF.meas_D hy) hΨ.measurable
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hF.bound _ _) (norm_nonneg _))
  obtain ⟨Φ0, -, hΦc, hΦe⟩ := exists_volterra_solution_car (G := Gl)
    (a := fun _ => ContinuousLinearMap.id ℝ B) (L := L) (T := T) hL hT continuousOn_const hGi hGl
  -- Gronwall bound for `Φ0` on `[0,T]`
  have hφ : ContinuousOn (fun t => ‖Φ0 t‖) (Icc 0 T) := hΦc.norm
  have hbd := gronwall_integral (A := 1) hL hφ (fun t ht => by
    have hφi : IntervalIntegrable (fun s => ‖Φ0 s‖) volume 0 t :=
      ContinuousOn.intervalIntegrable_of_Icc ht.1 (hφ.mono (Icc_subset_Icc_right ht.2))
    have hbound : ‖∫ s in (0 : ℝ)..t, Gl s (Φ0 s)‖ ≤ ∫ s in (0 : ℝ)..t, L * ‖Φ0 s‖ := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall fun s hs => ?_) (hφi.const_mul L)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hF.bound _ _) (norm_nonneg _))
    rw [intervalIntegral.integral_const_mul] at hbound
    calc ‖Φ0 t‖ ≤ ‖ContinuousLinearMap.id ℝ B‖ + ‖∫ s in (0 : ℝ)..t, Gl s (Φ0 s)‖ := by
          rw [hΦe t ht]; exact norm_add_le _ _
      _ ≤ 1 + L * ∫ s in (0 : ℝ)..t, ‖Φ0 s‖ := add_le_add ContinuousLinearMap.norm_id_le hbound)
  refine ⟨fun t => Φ0 (max 0 (min t T)), hΦc.comp_continuous (by fun_prop) (clamp_mem hT),
    fun t => ?_, fun t ht => ?_⟩
  · have := hbd _ (clamp_mem hT t)
    simp only [one_mul] at this
    exact this.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (max_le hT (min_le_right _ _)) hL))
  · have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    simp only [clamp_eq ht]
    rw [hΦe t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    simp only [Gl, clamp_eq (hsub hs)]

/-- Remainder estimate by dominated convergence:
`‖h‖⁻¹ ‖u (z+h) t - u z t - Φ z t h‖ → 0` as `h → 0`, `h ≠ 0`. -/
lemma IsC1FieldM.flow_remainder_unif (hF : IsC1FieldM H D L) {T : ℝ} (hT : 0 ≤ T) {u : B → ℝ → B}
    (hu : ∀ z, Continuous (u z) ∧
      ∀ t ∈ Icc (0 : ℝ) T, u z t = z + ∫ s in (0 : ℝ)..t, H s (u z s))
    {Φ : B → ℝ → (B →L[ℝ] B)} (hΦc : ∀ z, Continuous (Φ z))
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      Φ z t = ContinuousLinearMap.id ℝ B + ∫ s in (0 : ℝ)..t, (D s (u z s)).comp (Φ z s))
    (z : B) :
    ∃ η : B → ℝ, (∀ h, 0 ≤ η h) ∧
      (∀ h, ∀ r ∈ Icc (0 : ℝ) T, ‖u (z + h) r - u z r - Φ z r h‖ ≤ η h) ∧
      Tendsto (fun h : B => ‖h‖⁻¹ * η h) (𝓝[≠] 0) (𝓝 0) := by
  have hL := hF.L_nonneg
  set c : ℝ := Real.exp (L * T) with hc
  have hcle : ∀ s ∈ Icc (0 : ℝ) T, Real.exp (L * s) ≤ c := fun s hs =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hL)
  have hlz : ∀ h : B, ∀ s ∈ Icc (0 : ℝ) T, ‖u (z + h) s - u z s‖ ≤ c * ‖h‖ := by
    intro h s hs
    have := flow_lip_zM hF hu (z + h) z s hs
    simp only [add_sub_cancel_left] at this
    calc _ ≤ ‖h‖ * Real.exp (L * s) := this
      _ ≤ ‖h‖ * c := mul_le_mul_of_nonneg_left (hcle s hs) (norm_nonneg _)
      _ = c * ‖h‖ := mul_comm _ _
  set ρ : B → ℝ → B := fun h s =>
    H s (u (z + h) s) - H s (u z s) - D s (u z s) (u (z + h) s - u z s) with hρdef
  have hAm : Measurable (fun s => D s (u z s)) := hF.meas_D (hu z).1
  have hρm : ∀ h, Measurable (ρ h) := by
    intro h
    have h1 := (hF.cont_comp (hu (z + h)).1).measurable
    have h2 := (hF.cont_comp (hu z).1).measurable
    exact (h1.sub h2).sub (measurable_clm_apply' hAm (((hu (z + h)).1.sub (hu z).1).measurable))
  have hρi : ∀ h, IntervalIntegrable (ρ h) volume 0 T := by
    intro h
    refine (((hF.cont_comp (hu (z + h)).1).intervalIntegrable _ _).sub
      ((hF.cont_comp (hu z).1).intervalIntegrable _ _)).sub ?_
    refine intervalIntegrable_of_meas_le (φ := fun s => L * ‖u (z + h) s - u z s‖)
      (measurable_clm_apply' hAm (((hu (z + h)).1.sub (hu z).1).measurable))
      (by have := (hu (z + h)).1; have := (hu z).1; fun_prop) (fun s => ?_) _ _
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hF.bound _ _) (norm_nonneg _))
  -- Step 1: Gronwall estimate
  have step1 : ∀ h : B, ∀ r ∈ Icc (0 : ℝ) T,
      ‖u (z + h) r - u z r - Φ z r h‖ ≤ (∫ s in (0 : ℝ)..T, ‖ρ h s‖) * Real.exp (L * r) := by
    intro h
    set δf : ℝ → B := fun r => u (z + h) r - u z r - Φ z r h with hδf
    have hΦh : Continuous (fun r => Φ z r h) := (hΦc z).clm_apply continuous_const
    have hδc : Continuous δf := (((hu (z + h)).1.sub (hu z).1)).sub hΦh
    have hδeq : ∀ r ∈ Icc (0 : ℝ) T, δf r = ∫ s in (0 : ℝ)..r, (ρ h s + D s (u z s) (δf s)) := by
      intro r hr
      have i1 : IntervalIntegrable (fun s => H s (u (z + h) s)) volume 0 r :=
        (hF.cont_comp (hu (z + h)).1).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun s => H s (u z s)) volume 0 r :=
        (hF.cont_comp (hu z).1).intervalIntegrable _ _
      have i3 : IntervalIntegrable (fun s => D s (u z s) (Φ z s h)) volume 0 r :=
        intervalIntegrable_of_meas_le (φ := fun s => L * ‖Φ z s h‖)
          (measurable_clm_apply' hAm hΦh.measurable) (by fun_prop)
          (fun s => (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hF.bound _ _) (norm_nonneg _))) _ _
      have i4 : IntervalIntegrable (fun s => (D s (u z s)).comp (Φ z s)) volume 0 r :=
        intervalIntegrable_of_meas_le (φ := fun s => L * ‖Φ z s‖)
          (measurable_clm_comp' hAm (hΦc z).measurable) (by have := hΦc z; fun_prop)
          (fun s => (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (hF.bound _ _) (norm_nonneg _))) _ _
      have hcomm : (∫ s in (0 : ℝ)..r, (D s (u z s)).comp (Φ z s)) h =
          ∫ s in (0 : ℝ)..r, D s (u z s) (Φ z s h) := by
        have := (ContinuousLinearMap.apply ℝ B h).intervalIntegral_comp_comm i4
        simpa using this.symm
      have hpt : ∀ s, ρ h s + D s (u z s) (δf s) =
          H s (u (z + h) s) - H s (u z s) - D s (u z s) (Φ z s h) := by
        intro s; simp only [hρdef, hδf, map_sub]; abel
      simp only [hpt]
      simp only [hδf]
      rw [hΦ z r hr, (hu (z + h)).2 r hr, (hu z).2 r hr, add_apply, hcomm,
        intervalIntegral.integral_sub (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2]
      simp only [ContinuousLinearMap.id_apply]
      abel
    have hφ : ContinuousOn (fun r => ‖δf r‖) (Icc 0 T) := hδc.norm.continuousOn
    have hnρ : IntervalIntegrable (fun s => ‖ρ h s‖) volume 0 T := (hρi h).norm
    have hnρ_nn : ∀ s, 0 ≤ ‖ρ h s‖ := fun s => norm_nonneg _
    refine gronwall_integral (A := ∫ s in (0 : ℝ)..T, ‖ρ h s‖) hL hφ (fun r hr => ?_)
    have hφi : IntervalIntegrable (fun s => ‖δf s‖) volume 0 r := hδc.norm.intervalIntegrable _ _
    have hnρr : IntervalIntegrable (fun s => ‖ρ h s‖) volume 0 r :=
      (hρi h).norm.mono_set (by
        rw [uIcc_of_le hr.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hr.2)
    have hbnd : ‖∫ s in (0 : ℝ)..r, (ρ h s + D s (u z s) (δf s))‖ ≤
        ∫ s in (0 : ℝ)..r, (‖ρ h s‖ + L * ‖δf s‖) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hr.1
        (Eventually.of_forall fun s hs => ?_) (hnρr.add (hφi.const_mul L))
      exact (norm_add_le _ _).trans (add_le_add le_rfl
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hF.bound _ _) (norm_nonneg _))))
    rw [intervalIntegral.integral_add hnρr (hφi.const_mul L),
      intervalIntegral.integral_const_mul] at hbnd
    have hmono : ∫ s in (0 : ℝ)..r, ‖ρ h s‖ ≤ ∫ s in (0 : ℝ)..T, ‖ρ h s‖ :=
      intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (Eventually.of_forall hnρ_nn) hnρ
    show ‖δf r‖ ≤ (∫ s in (0 : ℝ)..T, ‖ρ h s‖) + L * ∫ s in (0 : ℝ)..r, ‖δf s‖
    rw [hδeq r hr]
    linarith
  -- Step 2: dominated convergence
  have step2 : Tendsto (fun h : B => ∫ s in (0 : ℝ)..T, ‖h‖⁻¹ * ‖ρ h s‖) (𝓝[≠] 0) (𝓝 0) := by
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (a := 0) (b := T) (μ := volume) (l := 𝓝[≠] (0 : B))
      (F := fun h s => ‖h‖⁻¹ * ‖ρ h s‖) (f := fun _ => (0 : ℝ)) (fun _ => 2 * L * c)
      (Eventually.of_forall fun h => ((hρm h).norm.const_mul _).aestronglyMeasurable)
      (by
        filter_upwards [self_mem_nhdsWithin] with h hh
        refine Eventually.of_forall fun s hs => ?_
        rw [uIoc_of_le hT] at hs
        have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
        have hhpos : 0 < ‖h‖ := norm_pos_iff.2 hh
        have hk := hlz h s hs'
        have h1 : ‖H s (u (z + h) s) - H s (u z s)‖ ≤ L * (c * ‖h‖) :=
          (hF.lipschitz _ _ _).trans (mul_le_mul_of_nonneg_left hk hL)
        have h2 : ‖D s (u z s) (u (z + h) s - u z s)‖ ≤ L * (c * ‖h‖) :=
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hF.bound _ _) hk (norm_nonneg _) hL))
        have h3 : ‖ρ h s‖ ≤ 2 * L * c * ‖h‖ := by
          simp only [hρdef]
          calc _ ≤ ‖H s (u (z + h) s) - H s (u z s)‖ +
                ‖D s (u z s) (u (z + h) s - u z s)‖ := norm_sub_le _ _
            _ ≤ L * (c * ‖h‖) + L * (c * ‖h‖) := add_le_add h1 h2
            _ = 2 * L * c * ‖h‖ := by ring
        rw [norm_mul, norm_inv, norm_norm, Real.norm_of_nonneg (norm_nonneg _)]
        rw [inv_mul_le_iff₀ hhpos]
        linarith)
      intervalIntegrable_const
      (Eventually.of_forall fun s hs => by
        rw [uIoc_of_le hT] at hs
        have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
        have hk : Tendsto (fun h : B => u (z + h) s - u z s) (𝓝[≠] 0) (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun h => norm_nonneg _) (fun h => hlz h s hs') ?_
          simpa using ((tendsto_norm_zero (E := B)).mono_left nhdsWithin_le_nhds).const_mul c
        have hlo := (hasFDerivAt_iff_isLittleO_nhds_zero.1 (hF.hasDeriv s (u z s))).comp_tendsto hk
        have hbo : (fun h : B => u (z + h) s - u z s) =O[𝓝[≠] (0 : B)] (fun h : B => h) :=
          Asymptotics.IsBigO.of_bound c (Eventually.of_forall fun h => by
            simpa [mul_comm] using hlz h s hs')
        have := (hlo.trans_isBigO hbo).norm_norm.tendsto_div_nhds_zero
        refine this.congr fun h => ?_
        simp only [Function.comp_def, hρdef, add_sub_cancel, div_eq_inv_mul]
        )
    simpa using this
  -- Step 3
  have hEq : ∀ h : B, ∫ s in (0 : ℝ)..T, ‖h‖⁻¹ * ‖ρ h s‖ = ‖h‖⁻¹ * ∫ s in (0 : ℝ)..T, ‖ρ h s‖ :=
    fun h => intervalIntegral.integral_const_mul _ _
  have hfin := (step2.const_mul c)
  rw [mul_zero] at hfin
  refine ⟨fun h => c * ∫ s in (0 : ℝ)..T, ‖ρ h s‖, fun h => ?_, fun h r hr => ?_, ?_⟩
  · exact mul_nonneg (Real.exp_pos _).le
      (intervalIntegral.integral_nonneg hT (fun _ _ => norm_nonneg _))
  · calc ‖u (z + h) r - u z r - Φ z r h‖ ≤ (∫ s in (0 : ℝ)..T, ‖ρ h s‖) * Real.exp (L * r) :=
          step1 h r hr
      _ ≤ (∫ s in (0 : ℝ)..T, ‖ρ h s‖) * c :=
          mul_le_mul_of_nonneg_left (hcle r hr)
            (intervalIntegral.integral_nonneg hT (fun _ _ => norm_nonneg _))
      _ = c * ∫ s in (0 : ℝ)..T, ‖ρ h s‖ := mul_comm _ _
  · refine hfin.congr fun h => ?_
    simp only [hEq h]
    ring

/-- First-order remainder at a single time. -/
lemma IsC1FieldM.flow_little_o (hF : IsC1FieldM H D L) {T : ℝ} (hT : 0 ≤ T) {u : B → ℝ → B}
    (hu : ∀ z, Continuous (u z) ∧
      ∀ t ∈ Icc (0 : ℝ) T, u z t = z + ∫ s in (0 : ℝ)..t, H s (u z s))
    {Φ : B → ℝ → (B →L[ℝ] B)} (hΦc : ∀ z, Continuous (Φ z))
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      Φ z t = ContinuousLinearMap.id ℝ B + ∫ s in (0 : ℝ)..t, (D s (u z s)).comp (Φ z s))
    (z : B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Tendsto (fun h : B => ‖h‖⁻¹ * ‖u (z + h) t - u z t - Φ z t h‖) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨η, hη0, hηb, hη⟩ := hF.flow_remainder_unif hT hu hΦc hΦ z
  refine squeeze_zero' (Eventually.of_forall fun h => by positivity) ?_ hη
  filter_upwards with h
  exact mul_le_mul_of_nonneg_left (hηb h t ht) (inv_nonneg.2 (norm_nonneg _))

lemma intvl_comp {A Ψ : ℝ → B →L[ℝ] B} {K : ℝ} (hA : Measurable A) (hb : ∀ s, ‖A s‖ ≤ K)
    (hΨ : Continuous Ψ) (a b : ℝ) : IntervalIntegrable (fun s => (A s).comp (Ψ s)) volume a b :=
  intervalIntegrable_of_meas_le (φ := fun s => K * ‖Ψ s‖) (measurable_clm_comp' hA hΨ.measurable)
    (continuous_const.mul hΨ.norm)
    (fun s => (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hb s) (norm_nonneg _))) a b

/-- Uniform-in-time continuity of `z ↦ Φ z` (dominated convergence in place of uniform
continuity of `D`). -/
lemma IsC1FieldM.linearized_unif (hF : IsC1FieldM H D L) {T : ℝ} (hT : 0 ≤ T)
    {u : B → ℝ → B}
    (hu : ∀ z, Continuous (u z) ∧
      ∀ t ∈ Icc (0 : ℝ) T, u z t = z + ∫ s in (0 : ℝ)..t, H s (u z s))
    {Φ : B → ℝ → (B →L[ℝ] B)} (hΦc : ∀ z, Continuous (Φ z))
    (hΦb : ∀ z s, ‖Φ z s‖ ≤ Real.exp (L * T))
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      Φ z t = ContinuousLinearMap.id ℝ B + ∫ s in (0 : ℝ)..t, (D s (u z s)).comp (Φ z s))
    (z : B) : ∃ ε : B → ℝ, Tendsto ε (𝓝 z) (𝓝 0) ∧
      ∀ z', ∀ r ∈ Icc (0 : ℝ) T, ‖Φ z' r - Φ z r‖ ≤ ε z' := by
  have hL := hF.L_nonneg
  set c : ℝ := Real.exp (L * T) with hc
  have hcle : ∀ s ∈ Icc (0 : ℝ) T, Real.exp (L * s) ≤ c := fun s hs =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hL)
  have hAm : ∀ z', Measurable (fun s => D s (u z' s)) := fun z' => hF.meas_D (hu z').1
  have hdm : ∀ z', Measurable (fun s => ‖D s (u z' s) - D s (u z s)‖) :=
    fun z' => ((hAm z').sub (hAm z)).norm
  set e : B → ℝ := fun z' => ∫ s in (0 : ℝ)..T, ‖D s (u z' s) - D s (u z s)‖ with he
  have he0 : Tendsto e (𝓝 z) (𝓝 0) := by
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (a := 0) (b := T) (μ := volume) (l := 𝓝 z)
      (F := fun z' s => ‖D s (u z' s) - D s (u z s)‖) (f := fun _ => (0 : ℝ))
      (fun _ => 2 * L)
      (Eventually.of_forall fun z' => (hdm z').aestronglyMeasurable)
      (Eventually.of_forall fun z' => Eventually.of_forall fun s _ => by
        rw [norm_norm]
        calc _ ≤ ‖D s (u z' s)‖ + ‖D s (u z s)‖ := norm_sub_le _ _
          _ ≤ L + L := add_le_add (hF.bound _ _) (hF.bound _ _)
          _ = 2 * L := by ring)
      intervalIntegrable_const
      (Eventually.of_forall fun s hs => by
        rw [uIoc_of_le hT] at hs
        have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
        have hk : Tendsto (fun z' => u z' s) (𝓝 z) (𝓝 (u z s)) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (fun z' => norm_nonneg _)
            (fun z' => flow_lip_zM hF hu z' z s hs') ?_
          have : Tendsto (fun z' : B => ‖z' - z‖) (𝓝 z) (𝓝 0) := by
            exact tendsto_iff_norm_sub_tendsto_zero.1 tendsto_id
          simpa using this.mul_const (Real.exp (L * s))
        have := ((hF.dcont_y s).continuousAt.tendsto.comp hk).sub_const (D s (u z s))
        simpa using this.norm)
    simpa using this
  have hΔ : ∀ z', ∀ r ∈ Icc (0 : ℝ) T, ‖Φ z' r - Φ z r‖ ≤ c * e z' * Real.exp (L * r) := by
    intro z'
    have hφc : Continuous (fun r => ‖Φ z' r - Φ z r‖) := ((hΦc z').sub (hΦc z)).norm
    have hAb : ∀ s, ‖D s (u z' s) - D s (u z s)‖ ≤ 2 * L := fun s =>
      calc _ ≤ ‖D s (u z' s)‖ + ‖D s (u z s)‖ := norm_sub_le _ _
        _ ≤ L + L := add_le_add (hF.bound _ _) (hF.bound _ _)
        _ = 2 * L := by ring
    have hdi : IntervalIntegrable (fun s => ‖D s (u z' s) - D s (u z s)‖) volume 0 T :=
      intervalIntegrable_of_meas_le (φ := fun _ => 2 * L) (hdm z') continuous_const
        (fun s => by rw [norm_norm]; exact hAb s) _ _
    refine gronwall_integral (A := c * e z') hL hφc.continuousOn (fun r hr => ?_)
    have hdir : IntervalIntegrable (fun s => ‖D s (u z' s) - D s (u z s)‖) volume 0 r :=
      hdi.mono_set (by rw [uIcc_of_le hr.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hr.2)
    have hφi : IntervalIntegrable (fun s => ‖Φ z' s - Φ z s‖) volume 0 r :=
      hφc.intervalIntegrable _ _
    have iX := intvl_comp (K := L) (hF.meas_D (hu z').1) (fun s => hF.bound _ _) (hΦc z') 0 r
    have iY := intvl_comp (K := L) (hF.meas_D (hu z).1) (fun s => hF.bound _ _) (hΦc z) 0 r
    have hdiff : Φ z' r - Φ z r = ∫ s in (0 : ℝ)..r,
        ((D s (u z' s) - D s (u z s)).comp (Φ z' s) +
          (D s (u z s)).comp (Φ z' s - Φ z s)) := by
      rw [hΦ z' r hr, hΦ z r hr, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub iX iY]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
      abel
    have hbd : ‖Φ z' r - Φ z r‖ ≤ ∫ s in (0 : ℝ)..r,
        (c * ‖D s (u z' s) - D s (u z s)‖ + L * ‖Φ z' s - Φ z s‖) := by
      rw [hdiff]
      refine intervalIntegral.norm_integral_le_of_norm_le hr.1
        (Eventually.of_forall fun s hs => ?_) ((hdir.const_mul c).add (hφi.const_mul L))
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [mul_comm c]
        exact mul_le_mul le_rfl (hΦb z' s) (norm_nonneg _) (norm_nonneg _)
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hF.bound _ _) (norm_nonneg _))
    rw [intervalIntegral.integral_add (hdir.const_mul c) (hφi.const_mul L),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hbd
    have hmono : ∫ s in (0 : ℝ)..r, ‖D s (u z' s) - D s (u z s)‖ ≤ e z' :=
      intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (Eventually.of_forall fun s => norm_nonneg _) hdi
    have hcn : 0 ≤ c := (Real.exp_pos _).le
    nlinarith
  have hb : ∀ z', ∀ r ∈ Icc (0 : ℝ) T, ‖Φ z' r - Φ z r‖ ≤ c * c * e z' := fun z' r hr =>
    (hΔ z' r hr).trans (by
      have := hcle r hr
      have hen : 0 ≤ e z' := intervalIntegral.integral_nonneg hT (fun _ _ => norm_nonneg _)
      have hcn : 0 ≤ c := (Real.exp_pos _).le
      nlinarith [mul_nonneg hcn hen])
  refine ⟨fun z' => c * c * e z', ?_, hb⟩
  simpa using he0.const_mul (c * c)

/-- Continuity of `z ↦ Φ z t`. -/
lemma IsC1FieldM.linearized_continuousAt (hF : IsC1FieldM H D L) {T : ℝ} (hT : 0 ≤ T)
    {u : B → ℝ → B}
    (hu : ∀ z, Continuous (u z) ∧
      ∀ t ∈ Icc (0 : ℝ) T, u z t = z + ∫ s in (0 : ℝ)..t, H s (u z s))
    {Φ : B → ℝ → (B →L[ℝ] B)} (hΦc : ∀ z, Continuous (Φ z))
    (hΦb : ∀ z s, ‖Φ z s‖ ≤ Real.exp (L * T))
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      Φ z t = ContinuousLinearMap.id ℝ B + ∫ s in (0 : ℝ)..t, (D s (u z s)).comp (Φ z s))
    (z : B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : ContinuousAt (fun z' => Φ z' t) z := by
  obtain ⟨ε, hε, hb⟩ := hF.linearized_unif hT hu hΦc hΦb hΦ z
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun z' => norm_nonneg _) (fun z' => hb z' t ht) hε

/-- Differentiability of the flow in the initial point. -/
lemma IsC1FieldM.hasFDerivAt_flow (hF : IsC1FieldM H D L) {T : ℝ} (hT : 0 ≤ T) {u : B → ℝ → B}
    (hu : ∀ z, Continuous (u z) ∧
      ∀ t ∈ Icc (0 : ℝ) T, u z t = z + ∫ s in (0 : ℝ)..t, H s (u z s))
    {Φ : B → ℝ → (B →L[ℝ] B)} (hΦc : ∀ z, Continuous (Φ z))
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      Φ z t = ContinuousLinearMap.id ℝ B + ∫ s in (0 : ℝ)..t, (D s (u z s)).comp (Φ z s))
    (z : B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : HasFDerivAt (fun z => u z t) (Φ z t) z := by
  have hlo := hF.flow_little_o hT hu hΦc hΦ z ht
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have h1 := (tendsto_order.1 hlo).2 ε hε
  have h2 := (eventually_nhdsWithin_iff.1 h1)
  filter_upwards [h2] with h hh
  by_cases h0 : h = 0
  · subst h0
    simp
  · have := hh h0
    have hpos : 0 < ‖h‖ := norm_pos_iff.2 h0
    rw [inv_mul_lt_iff₀ hpos] at this
    simpa [mul_comm] using this.le

/-- Integrability along a path that is only continuous on `[0,T]`. -/
lemma IsC1FieldM.intvl_comp_on (hF : IsC1FieldM H D L) {T : ℝ} (hT : 0 ≤ T) {y : ℝ → B}
    (hy : ContinuousOn y (Icc 0 T)) {Ψ : ℝ → (B →L[ℝ] B)} (hΨ : Continuous Ψ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable (fun s => (D s (y s)).comp (Ψ s)) volume 0 t := by
  have hyc : Continuous (fun s => y (max 0 (min s T))) :=
    hy.comp_continuous (by fun_prop) (clamp_mem hT)
  refine (intvl_comp (K := L) (hF.meas_D hyc) (fun s => hF.bound _ _) hΨ 0 t).congr ?_
  intro s hs
  rw [uIoc_of_le ht.1] at hs
  simp only [clamp_eq (⟨hs.1.le, hs.2.trans ht.2⟩ : s ∈ Icc (0 : ℝ) T)]

lemma IsC1FieldM.intvl_apply_on (hF : IsC1FieldM H D L) {T : ℝ} (hT : 0 ≤ T) {y : ℝ → B}
    (hy : ContinuousOn y (Icc 0 T)) {ψ : ℝ → B} (hψ : Continuous ψ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable (fun s => D s (y s) (ψ s)) volume 0 t := by
  have hyc : Continuous (fun s => y (max 0 (min s T))) :=
    hy.comp_continuous (by fun_prop) (clamp_mem hT)
  refine (intervalIntegrable_of_meas_le (φ := fun s => L * ‖ψ s‖)
    (measurable_clm_apply' (hF.meas_D hyc) hψ.measurable) (continuous_const.mul hψ.norm)
    (fun s => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hF.bound _ _) (norm_nonneg _))) 0 t).congr ?_
  intro s hs
  rw [uIoc_of_le ht.1] at hs
  simp only [clamp_eq (⟨hs.1.le, hs.2.trans ht.2⟩ : s ∈ Icc (0 : ℝ) T)]

/-- Sharp norm bound for solutions of the linearised equation. -/
lemma IsC1FieldM.linearized_bound (hF : IsC1FieldM H D L) {T : ℝ} {y : ℝ → B}
    {Φ : ℝ → (B →L[ℝ] B)} (hΦc : Continuous Φ)
    (hΦ : ∀ t ∈ Icc (0 : ℝ) T,
      Φ t = ContinuousLinearMap.id ℝ B + ∫ s in (0 : ℝ)..t, (D s (y s)).comp (Φ s)) :
    ∀ t ∈ Icc (0 : ℝ) T, ‖Φ t‖ ≤ Real.exp (L * t) := by
  have hL := hF.L_nonneg
  have hbd := gronwall_integral (A := 1) hL hΦc.norm.continuousOn (fun t ht => by
    have hφi : IntervalIntegrable (fun s => ‖Φ s‖) volume 0 t := hΦc.norm.intervalIntegrable _ _
    have hbound : ‖∫ s in (0 : ℝ)..t, (D s (y s)).comp (Φ s)‖ ≤ ∫ s in (0 : ℝ)..t, L * ‖Φ s‖ := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall fun s hs => ?_) (hφi.const_mul L)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hF.bound _ _) (norm_nonneg _))
    rw [intervalIntegral.integral_const_mul] at hbound
    calc ‖Φ t‖ ≤ ‖ContinuousLinearMap.id ℝ B‖ + ‖∫ s in (0 : ℝ)..t, (D s (y s)).comp (Φ s)‖ := by
          rw [hΦ t ht]; exact norm_add_le _ _
      _ ≤ 1 + L * ∫ s in (0 : ℝ)..t, ‖Φ s‖ := add_le_add ContinuousLinearMap.norm_id_le hbound)
  intro t ht
  simpa using hbd t ht

/-- **Differentiable dependence on the initial point, measurable-in-time coefficients.**
Same conclusion as `IsC1Field.flow_c1`, with `D` only jointly measurable. -/
theorem IsC1FieldM.flow_c1 (hF : IsC1FieldM H D L) {T : ℝ} (hT : 0 ≤ T) {u : B → ℝ → B}
    (hu : ∀ z, ContinuousOn (u z) (Icc 0 T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, u z t = z + ∫ s in (0 : ℝ)..t, H s (u z s)) :
    ∃ Φ : B → ℝ → (B →L[ℝ] B),
      (∀ z, Continuous (Φ z) ∧ ∀ t ∈ Icc (0 : ℝ) T,
        Φ z t = ContinuousLinearMap.id ℝ B +
          ∫ s in (0 : ℝ)..t, (D s (u z s)).comp (Φ z s)) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        (∀ z, HasFDerivAt (fun z => u z t) (Φ z t) z) ∧ Continuous (fun z => Φ z t) ∧
        ContDiff ℝ 1 (fun z => u z t) ∧ ∀ z, ‖Φ z t‖ ≤ Real.exp (L * t) := by
  -- clamp time to get globally continuous paths
  set ũ : B → ℝ → B := fun z s => u z (max 0 (min s T)) with hũ
  have hũc : ∀ z, Continuous (ũ z) := fun z =>
    (hu z).1.comp_continuous (by fun_prop) (clamp_mem hT)
  have hũe : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, ũ z t = z + ∫ s in (0 : ℝ)..t, H s (ũ z s) := by
    intro z t ht
    have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    simp only [hũ, clamp_eq ht]
    rw [(hu z).2 t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    simp only [clamp_eq (hsub hs)]
  have hũu : ∀ z, ∀ s ∈ Icc (0 : ℝ) T, ũ z s = u z s := fun z s hs => by
    simp only [hũ, clamp_eq hs]
  have hũ' : ∀ z, Continuous (ũ z) ∧
      ∀ t ∈ Icc (0 : ℝ) T, ũ z t = z + ∫ s in (0 : ℝ)..t, H s (ũ z s) :=
    fun z => ⟨hũc z, hũe z⟩
  have hex : ∀ z, ∃ Φ : ℝ → (B →L[ℝ] B), Continuous Φ ∧ (∀ t, ‖Φ t‖ ≤ Real.exp (L * T)) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        Φ t = ContinuousLinearMap.id ℝ B + ∫ s in (0 : ℝ)..t, (D s (ũ z s)).comp (Φ s) :=
    fun z => hF.exists_linearized hT (hũc z)
  choose Φ hΦc hΦb hΦ using hex
  have hΦu : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
      Φ z t = ContinuousLinearMap.id ℝ B + ∫ s in (0 : ℝ)..t, (D s (u z s)).comp (Φ z s) := by
    intro z t ht
    have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    rw [hΦ z t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    simp only [hũu z s (hsub hs)]
  refine ⟨Φ, fun z => ⟨hΦc z, hΦu z⟩, fun t ht => ?_⟩
  have hd : ∀ z, HasFDerivAt (fun z => ũ z t) (Φ z t) z := fun z =>
    hF.hasFDerivAt_flow hT hũ' hΦc hΦ z ht
  have hcont : Continuous (fun z => Φ z t) :=
    continuous_iff_continuousAt.2 fun z => hF.linearized_continuousAt hT hũ' hΦc hΦb hΦ z ht
  have hfun : (fun z => ũ z t) = fun z => u z t := funext fun z => hũu z t ht
  rw [hfun] at hd
  refine ⟨hd, hcont, ?_, fun z => hF.linearized_bound (hΦc z) (hΦ z) t ht⟩
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z => (hd z).differentiableAt, ?_⟩
  have : fderiv ℝ (fun z => u z t) = fun z => Φ z t := funext fun z => (hd z).fderiv
  rw [this]; exact hcont

end KineticRiesz.Impl.Holtsmark
