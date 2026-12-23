module

public import KineticRiesz.Impl.LaneE.CriterionFlat
public import KineticRiesz.Impl.LaneE.CriterionTField
public import KineticRiesz.Impl.Holtsmark.FlowKineticM
public import KineticRiesz.Impl.IntFlow

/-!
# prop:criterion, #localflow: truncated `N`-particle flows `X^R` (PRD-23)

For `R ≥ 1` the truncated pair field `pairField c K^{⟨R⟩}` has a forward flow `X a t` on `[a,T]`
(`0 ≤ a ≤ T`) that solves the ODE (within `[a,T]`) and is continuous, injective and
measure preserving (l.971-972). It is built in flattened kinetic form: Holtsmark
`exists_kineticFlowM` gives existence, lane B `IntFlow.intFlow_measurePreserving` gives volume.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace KineticRiesz.Impl.LaneE.Criterion

variable {d N : ℕ}

noncomputable def flatCLM : (Fin N → Pos d) →L[ℝ] Pos (N * d) :=
  LinearMap.toContinuousLinearMap flatL

noncomputable def unflatCLM : Pos (N * d) →L[ℝ] (Fin N → Pos d) :=
  LinearMap.toContinuousLinearMap unflatL

noncomputable def cfgUnflatL : Phase (N * d) →ₗ[ℝ] Config d N where
  toFun := cfgUnflat
  map_add' p q := by
    funext i
    simp only [cfgUnflat, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    rw [show unflat (p.1 + q.1) = unflat p.1 + unflat q.1 from unflatL.map_add p.1 q.1,
      show unflat (p.2 + q.2) = unflat p.2 + unflat q.2 from unflatL.map_add p.2 q.2]
    rfl
  map_smul' r p := by
    funext i
    simp only [cfgUnflat, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
    rw [show unflat (r • p.1) = r • unflat p.1 from unflatL.map_smul r p.1,
      show unflat (r • p.2) = r • unflat p.2 from unflatL.map_smul r p.2]
    rfl

noncomputable def cfgUnflatCLM : Phase (N * d) →L[ℝ] Config d N :=
  LinearMap.toContinuousLinearMap cfgUnflatL

/-- The flattened truncated accelerations. -/
noncomputable def gFlat (c R : ℝ) (K : Pos d → Pos d) (x : Pos (N * d)) : Pos (N * d) :=
  flat (truncAcc c R K (unflat x))

theorem cfgUnflat_kinetic (c R : ℝ) (K : Pos d → Pos d) (p : Phase (N * d)) :
    cfgUnflat (p.2, gFlat c R K p.1) = pairField c (truncK R K) (cfgUnflat p) := by
  rw [pairField_truncK]
  funext i
  simp only [cfgUnflat, gFlat, unflat_flat]

theorem gFlat_lipschitz (c : ℝ) {R : ℝ} {K : Pos d → Pos d} {L : ℝ≥0}
    (hL : LipschitzWith L (truncK R K)) :
    ∃ L' : ℝ≥0, LipschitzWith L' (gFlat (N := N) c R K) := by
  refine ⟨_, ((flatCLM (d := d) (N := N)).lipschitzWith.comp
    (truncAcc_lipschitz c hL)).comp (unflatCLM (d := d) (N := N)).lipschitzWith⟩

theorem gFlat_bound (c : ℝ) {R : ℝ} {K : Pos d → Pos d} {B : ℝ}
    (hB : ∀ y, ‖truncK R K y‖ ≤ B) : ∃ B' : ℝ≥0, ∀ x, ‖gFlat (N := N) c R K x‖ ≤ B' := by
  refine ⟨Real.toNNReal (‖flatCLM (d := d) (N := N)‖ * (|c| * N * max B 0)), fun x => ?_⟩
  refine le_trans ?_ (Real.le_coe_toNNReal _)
  calc ‖gFlat c R K x‖ = ‖flatCLM (truncAcc c R K (unflat x))‖ := rfl
    _ ≤ ‖flatCLM (d := d) (N := N)‖ * ‖truncAcc c R K (unflat x)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by gcongr; exact truncAcc_bound c hB _

theorem gFlat_contDiff (c : ℝ) {R : ℝ} (hR : 0 < R) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) : ContDiff ℝ 1 (gFlat (N := N) c R K) :=
  (flatCLM (d := d) (N := N)).contDiff.comp
    ((truncAcc_contDiff c hR hK2).comp (unflatCLM (d := d) (N := N)).contDiff)

theorem intervalIntegral_pair {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℝ → E} {g : ℝ → F} {a b : ℝ} (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) :
    ∫ u in a..b, (f u, g u) = (∫ u in a..b, f u, ∫ u in a..b, g u) := by
  have hfg : IntervalIntegrable (fun u => (f u, g u)) volume a b :=
    ⟨hf.1.prodMk hg.1, hf.2.prodMk hg.2⟩
  ext
  · exact ((ContinuousLinearMap.fst ℝ E F).intervalIntegral_comp_comm hfg).symm
  · exact ((ContinuousLinearMap.snd ℝ E F).intervalIntegral_comp_comm hfg).symm

/-- Derivative of `t ↦ z + ∫_a^t g` within `[a,T]` for `g` continuous on `[a,T]`. -/
theorem hasDerivWithinAt_integral_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : ℝ → E} {a T t : ℝ} (haT : a ≤ T) (hg : ContinuousOn g (Icc a T))
    (ht : t ∈ Icc a T) :
    HasDerivWithinAt (fun u => ∫ r in a..u, g r) (g t) (Icc a T) t := by
  set g' : ℝ → E := fun r => g (projIcc a T haT r) with hg'
  have hc : Continuous g' := hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    (fun r => (projIcc a T haT r).2)
  have hd : HasDerivAt (fun u => ∫ r in a..u, g' r) (g' t) t :=
    (hc.integral_hasStrictDerivAt a t).hasDerivAt
  have hgt : g' t = g t := by simp only [hg', projIcc_of_mem haT ht]
  rw [← hgt]
  refine hd.hasDerivWithinAt.congr (fun u hu => ?_) ?_
  · refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hu.1] at hr
    simp only [hg', projIcc_of_mem haT ⟨hr.1, hr.2.trans hu.2⟩]
  · refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le ht.1] at hr
    simp only [hg', projIcc_of_mem haT ⟨hr.1, hr.2.trans ht.2⟩]

/-- **Truncated flows.** For `R ≥ 1` and `0 ≤ T` there is `X : ℝ → ℝ → Config → Config` such
that, for every start `a ∈ [0,T]`, `X a a = id`, `t ↦ X a t Z` solves `ż = pairField c K^{⟨R⟩}(z)`
within `[a,T]`, and every `X a t` (`t ∈ [a,T]`) is continuous, injective and measure preserving. -/
theorem exists_truncFlow (c : ℝ) {R : ℝ} (hR1 : 1 ≤ R) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hKb : KernelBounds s CK K) (hs : 0 ≤ s)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ X : ℝ → ℝ → Config d N → Config d N, ∀ a ∈ Icc (0 : ℝ) T,
      (∀ Z, X a a Z = Z) ∧
      (∀ Z, ContinuousOn (fun u => X a u Z) (Icc a T)) ∧
      (∀ Z, ∀ t ∈ Icc a T, HasDerivWithinAt (fun u => X a u Z)
        (pairField c (truncK R K) (X a t Z)) (Icc a T) t) ∧
      (∀ t ∈ Icc a T, Continuous (X a t) ∧ Function.Injective (X a t) ∧
        MeasurePreserving (X a t) volume volume) := by
  have hR : 0 < R := zero_lt_one.trans_le hR1
  obtain ⟨L₀, hL₀⟩ := exists_lipschitz_truncK hK2 hKb hs hR1
  obtain ⟨B₀, hB₀⟩ := exists_bound_truncK hKb hs hR1
  obtain ⟨L, hL⟩ := gFlat_lipschitz (N := N) c hL₀
  obtain ⟨B, hB⟩ := gFlat_bound (N := N) c hB₀
  have hC1 := gFlat_contDiff (N := N) c hR hK2
  set G := gFlat (N := N) c R K with hG
  have hGd : Differentiable ℝ G := hC1.differentiable one_ne_zero
  have hKin : Holtsmark.IsKineticFieldM (fun _ : ℝ => G) (fun _ x => fderiv ℝ G x)
      (fun _ => (0 : Pos (N * d))) T L :=
    { T_nonneg := hT
      cont := hC1.continuous.comp_continuousOn continuous_snd.continuousOn
      hasDeriv := fun _ _ x => (hGd x).hasFDerivAt
      dcont_x := fun _ _ => hC1.continuous_fderiv one_ne_zero
      bound := fun _ _ x => norm_fderiv_le_of_lipschitz ℝ hL
      noise_cont := continuousOn_const }
  obtain ⟨Y, hY⟩ := Holtsmark.exists_kineticFlowM hKin
  refine ⟨fun a t Z => cfgUnflat (Y a t (cfgFlat Z)), fun a ha => ?_⟩
  have hpath := fun z => hY a ha z
  -- the kinetic path in pair-integral form
  have hcont : ∀ z, ContinuousOn (fun t => Y a t z) (Icc a T) := fun z => (hpath z).1
  have hint2 : ∀ z, ContinuousOn (fun r => ((Y a r z).2, G (Y a r z).1)) (Icc a T) := fun z =>
    (continuous_snd.comp_continuousOn (hcont z)).prodMk
      (hC1.continuous.comp_continuousOn (continuous_fst.comp_continuousOn (hcont z)))
  have heq : ∀ z, ∀ t ∈ Icc a T,
      Y a t z = z + ∫ r in a..t, ((Y a r z).2, G (Y a r z).1) := by
    intro z t ht
    have hsub : uIcc a t ⊆ Icc a T := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    have h1 : IntervalIntegrable (fun r => (Y a r z).2) volume a t :=
      ((continuous_snd.comp_continuousOn (hcont z)).mono hsub).intervalIntegrable
    have h2 : IntervalIntegrable (fun r => G (Y a r z).1) volume a t :=
      ((hC1.continuous.comp_continuousOn (continuous_fst.comp_continuousOn (hcont z))).mono
        hsub).intervalIntegrable
    have hp := (hpath z).2 t ht
    simp only at hp
    rw [intervalIntegral_pair h1 h2, hp]
    ext <;> simp
  have hTa : a ≤ T := ha.2
  refine ⟨fun Z => ?_, fun Z => ?_, fun Z t ht => ?_, fun t ht => ?_⟩
  · simp only
    rw [heq _ a ⟨le_rfl, hTa⟩, intervalIntegral.integral_same, add_zero, cfgUnflat_cfgFlat]
  · exact continuous_cfgUnflat.comp_continuousOn (hcont _)
  · have hd : HasDerivWithinAt (fun u => Y a u (cfgFlat Z))
        ((Y a t (cfgFlat Z)).2, G (Y a t (cfgFlat Z)).1) (Icc a T) t := by
      have := (hasDerivWithinAt_integral_Icc hTa (hint2 (cfgFlat Z)) ht).const_add (cfgFlat Z)
      refine this.congr (fun u hu => heq _ u hu) (heq _ t ht)
    have := (cfgUnflatCLM (d := d) (N := N)).hasFDerivAt.comp_hasDerivWithinAt t hd
    have hk := cfgUnflat_kinetic (N := N) c R K (Y a t (cfgFlat Z))
    rw [← hk]
    exact this
  · -- volume preservation from the time-shifted kinetic flow on `[0, T - a]`
    set Φ : ℝ → Phase (N * d) → Phase (N * d) := fun τ z => Y a (a + τ) z with hΦ
    have hmem : ∀ τ ∈ Icc (0 : ℝ) (T - a), a + τ ∈ Icc a T := fun τ hτ =>
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hΦc : ∀ z, ContinuousOn (fun u => ((Φ u z).2, G (Φ u z).1)) (Icc 0 (T - a)) :=
      fun z => (hint2 z).comp (continuous_const.add continuous_id).continuousOn hmem
    have hIΦ : ∀ z, ∀ τ ∈ Icc (0 : ℝ) (T - a),
        IntervalIntegrable (fun u => ((Φ u z).2, G (Φ u z).1)) volume 0 τ := by
      intro z τ hτ
      refine ((hΦc z).mono ?_).intervalIntegrable
      rw [uIcc_of_le hτ.1]; exact Icc_subset_Icc_right hτ.2
    have hEΦ : ∀ z, ∀ τ ∈ Icc (0 : ℝ) (T - a),
        Φ τ z = z + ∫ u in (0 : ℝ)..τ, ((Φ u z).2, G (Φ u z).1) := by
      intro z τ hτ
      simp only [hΦ]
      rw [heq z (a + τ) (hmem τ hτ)]
      congr 1
      rw [intervalIntegral.integral_comp_add_left (fun r => ((Y a r z).2, G (Y a r z).1)) a]
      simp
    have hmp := IntFlow.intFlow_measurePreserving (F := fun _ => G) (Φ := Φ) (T := T - a)
      (fun _ _ => hL) (fun _ _ x => hB x) (fun _ => aestronglyMeasurable_const) hIΦ hEΦ
      (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hYt : Y a t = Φ (t - a) := by simp only [hΦ, add_sub_cancel]
    obtain ⟨hc, hi, hm⟩ := hmp
    rw [← hYt] at hc hi hm
    refine ⟨continuous_cfgUnflat.comp (hc.comp continuous_cfgFlat), ?_, ?_⟩
    · intro Z Z' h
      have h1 := congrArg cfgFlat h
      simp only [cfgFlat_cfgUnflat] at h1
      have := hi h1
      rw [← cfgUnflat_cfgFlat Z, this, cfgUnflat_cfgFlat]
    · exact measurePreserving_cfgUnflat.comp (hm.comp measurePreserving_cfgFlat)

end KineticRiesz.Impl.LaneE.Criterion
