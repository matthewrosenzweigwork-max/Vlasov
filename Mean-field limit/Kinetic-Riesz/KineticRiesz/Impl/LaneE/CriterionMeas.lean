module

public import KineticRiesz.Impl.LaneE.CriterionFlow
public import KineticRiesz.Impl.LaneE.CriterionSurv

/-!
# prop:criterion, #measurability: survival set and `particlePath` are measurable (PRD-23 N4)

With truncated global flows `Y_n = X^{n+1}` (CriterionFlow) one has
`{Z | SurvivesOn (pairField c K) T Z} = ⋃ₙ {Z | ∀ t ∈ [0,T], IsSep (n+1) (Y_n t Z)}`, and each piece is a
countable intersection of closed sets. `particlePath · t` is the pointwise limit of
`Z ↦ if Z ∈ Sₙ then Y_n t Z else 0`. Consumers: C3 (AEMeasurable conjunct), C4 (via `hmeas`), #stopping, #survivor
and F's N7.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace KineticRiesz.Impl.LaneE.Criterion

variable {d N : ℕ}

theorem isClosed_isSep (R : ℝ) : IsClosed {Z : Config d N | IsSep R Z} := by
  have : {Z : Config d N | IsSep R Z} =
      ⋂ i, ⋂ j, {Z : Config d N | i ≠ j → 2 ≤ R * ‖(Z i).1 - (Z j).1‖} := by
    ext Z; simp only [IsSep, mem_setOf_eq, mem_iInter]
  rw [this]
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  by_cases hij : i = j
  · simp only [hij, ne_eq, not_true_eq_false, IsEmpty.forall_iff, setOf_true, isClosed_univ]
  · simp only [ne_eq, hij, not_false_eq_true, forall_const]
    exact isClosed_le continuous_const (by fun_prop)

/-- Uniqueness for the (globally Lipschitz) truncated field on `[0,T]`. -/
theorem truncODE_eqOn (c : ℝ) {R : ℝ} {K : Pos d → Pos d} {L : ℝ≥0}
    (hL : LipschitzWith L (pairField (N := N) c (truncK R K))) {T : ℝ}
    {z z' : ℝ → Config d N} (hz : ContinuousOn z (Icc 0 T)) (hz' : ContinuousOn z' (Icc 0 T))
    (hd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt z (pairField c (truncK R K) (z t)) (Icc 0 T) t)
    (hd' : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt z' (pairField c (truncK R K) (z' t)) (Icc 0 T) t)
    (h0 : z 0 = z' 0) : EqOn z z' (Icc 0 T) := by
  have hnh : ∀ t ∈ Ico (0 : ℝ) T, Icc 0 T ∈ 𝓝[≥] t := fun t ht =>
    mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ) (K := L)
    (v := fun _ => pairField c (truncK R K))
    (fun t _ => hL.lipschitzOnWith) hz
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hnh t ht))
    (fun _ _ => mem_univ _) hz'
    (fun t ht => (hd' t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hnh t ht))
    (fun _ _ => mem_univ _) h0

/-- A truncated trajectory that stays `2/R`-separated is a collision-free solution of the true field. -/
theorem isCFSolution_of_flow_sep (c : ℝ) {R : ℝ} (hR : 0 < R) (K : Pos d → Pos d) {T : ℝ}
    {Z : Config d N} {y : ℝ → Config d N} (hy0 : y 0 = Z)
    (hyd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt y (pairField c (truncK R K) (y t)) (Icc 0 T) t)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, IsSep R (y t)) : IsCFSolution (pairField c K) T Z y :=
  ⟨hy0, fun t ht => isSep_noCollision (hsep t ht), fun t ht => by
    rw [← pairField_truncK_eq hR c K (hsep t ht)]; exact hyd t ht⟩

/-- A `2/R`-separated collision-free solution coincides with the truncated trajectory. -/
theorem flow_eqOn_of_isCFSolution (c : ℝ) {R : ℝ} (hR : 0 < R) {K : Pos d → Pos d} {L : ℝ≥0}
    (hL : LipschitzWith L (pairField (N := N) c (truncK R K))) {T : ℝ} {Z : Config d N}
    {y z : ℝ → Config d N} (hy0 : y 0 = Z) (hyc : ContinuousOn y (Icc 0 T))
    (hyd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt y (pairField c (truncK R K) (y t)) (Icc 0 T) t)
    (hz : IsCFSolution (pairField c K) T Z z) (hsep : ∀ t ∈ Icc (0 : ℝ) T, IsSep R (z t)) :
    EqOn z y (Icc 0 T) :=
  truncODE_eqOn c hL (IsCFSolution.continuousOn hz) hyc
    (IsCFSolution.hasDerivWithinAt_trunc hR hz hsep) hyd (hz.1.trans hy0.symm)

theorem particlePath_eq_zero {F : Config d N → Config d N} {T : ℝ} {Z : Config d N}
    (h : ¬ SurvivesOn F T Z) (t : Icc (0 : ℝ) T) : particlePath F T Z t = 0 := by
  have hu : ¬ SurvivesUniquelyOn F T Z := fun ⟨z, hz, _⟩ => h ⟨z, hz⟩
  simp only [particlePath, dif_neg hu]

/-- The `n`-th separation set for a family of trajectories `Y n` (radius `n+1`). -/
def sepSet (Y : ℕ → ℝ → Config d N → Config d N) (T : ℝ) (n : ℕ) : Set (Config d N) :=
  {Z | ∀ t ∈ Icc (0 : ℝ) T, IsSep ((n : ℝ) + 1) (Y n t Z)}

theorem mem_sepSet {Y : ℕ → ℝ → Config d N → Config d N} {T : ℝ} {n : ℕ} {Z : Config d N} :
    Z ∈ sepSet Y T n ↔ ∀ t ∈ Icc (0 : ℝ) T, IsSep ((n : ℝ) + 1) (Y n t Z) := Iff.rfl

/-- #measurability for any family of truncated flows `Y n = X^{n+1}` started at `0`. -/
theorem measurable_particlePath_of_flows (c : ℝ) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hKb : KernelBounds s CK K) (hs : 0 ≤ s) {T : ℝ}
    (Y : ℕ → ℝ → Config d N → Config d N) (hY0 : ∀ n Z, Y n 0 Z = Z)
    (hYc : ∀ n Z, ContinuousOn (fun u => Y n u Z) (Icc 0 T))
    (hYd : ∀ n Z, ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun u => Y n u Z)
      (pairField c (truncK ((n : ℝ) + 1) K) (Y n t Z)) (Icc 0 T) t)
    (hYcont : ∀ n, ∀ t ∈ Icc (0 : ℝ) T, Continuous (Y n t)) :
    (∀ n Z, Z ∈ sepSet Y T n → IsCFSolution (pairField c K) T Z (fun u => Y n u Z)) ∧
    (∀ Z, SurvivesOn (pairField c K) T Z → ∀ᶠ n in atTop, Z ∈ sepSet Y T n) ∧
    (∀ n, MeasurableSet (sepSet Y T n)) ∧
    {Z : Config d N | SurvivesOn (pairField c K) T Z} = ⋃ n, sepSet Y T n ∧
    MeasurableSet {Z : Config d N | SurvivesOn (pairField c K) T Z} ∧
    ∀ t : Icc (0 : ℝ) T, Measurable (fun Z : Config d N => particlePath (pairField c K) T Z t) := by
  classical
  have hR1 : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n => by
    have := n.cast_nonneg (α := ℝ); linarith
  have hRpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => zero_lt_one.trans_le (hR1 n)
  have hLip : ∀ n : ℕ, ∃ L : ℝ≥0, LipschitzWith L (pairField (N := N) c (truncK ((n : ℝ) + 1) K)) :=
    fun n => by
      obtain ⟨L₀, hL₀⟩ := exists_lipschitz_truncK hK2 hKb hs (hR1 n)
      exact pairField_truncK_lipschitz c hL₀
  choose L hL using hLip
  have hsol : ∀ n Z, Z ∈ sepSet Y T n → IsCFSolution (pairField c K) T Z (fun u => Y n u Z) :=
    fun n Z hZ => isCFSolution_of_flow_sep c (hRpos n) K (hY0 n Z) (hYd n Z) hZ
  have hev : ∀ Z, SurvivesOn (pairField c K) T Z → ∀ᶠ n in atTop, Z ∈ sepSet Y T n := by
    rintro Z ⟨z, hz⟩
    obtain ⟨R₀, hR₀, hs₀⟩ := IsCFSolution.exists_isSep hz
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge R₀
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have hRn : R₀ ≤ (n : ℝ) + 1 := by
      have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hsepz : ∀ t ∈ Icc (0 : ℝ) T, IsSep ((n : ℝ) + 1) (z t) := fun t ht =>
      IsSep.mono (zero_le_one.trans hR₀) hRn (hs₀ t ht)
    have heq := flow_eqOn_of_isCFSolution c (hRpos n) (hL n) (hY0 n Z) (hYc n Z) (hYd n Z) hz hsepz
    intro t ht
    have := hsepz t ht
    rwa [heq ht] at this
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  have hSeq : ∀ n, sepSet Y T n = ⋂ t ∈ D, Y n t ⁻¹' {Z | IsSep ((n : ℝ) + 1) Z} := by
    intro n; ext Z
    rw [mem_iInter₂]
    constructor
    · intro h t _; exact (mem_sepSet.1 h) t t.2
    · intro h
      rw [mem_sepSet]
      intro t ht
      have hcont : Continuous (fun u : Icc (0 : ℝ) T => Y n u Z) :=
        continuousOn_iff_continuous_restrict.1 (hYc n Z)
      have hcl : IsClosed ((fun u : Icc (0 : ℝ) T => Y n u Z) ⁻¹' {W : Config d N | IsSep ((n : ℝ) + 1) W}) :=
        (isClosed_isSep _).preimage hcont
      have hsub : D ⊆ (fun u : Icc (0 : ℝ) T => Y n u Z) ⁻¹' {W : Config d N | IsSep ((n : ℝ) + 1) W} :=
        fun u hu => by
          have hu' := h u hu
          simp only [mem_preimage, mem_setOf_eq] at hu' ⊢
          exact hu'
      have hcl' := hcl.closure_subset_iff.2 hsub
      rw [hDd.closure_eq] at hcl'
      have ht' := hcl' (mem_univ (⟨t, ht⟩ : Icc (0 : ℝ) T))
      simp only [mem_preimage, mem_setOf_eq] at ht'
      exact ht'
  have hSmeas : ∀ n, MeasurableSet (sepSet Y T n) := fun n => by
    rw [hSeq n]
    exact MeasurableSet.biInter hDc fun t _ =>
      ((isClosed_isSep _).preimage (hYcont n t t.2)).measurableSet
  have hsurv_eq : {Z : Config d N | SurvivesOn (pairField c K) T Z} = ⋃ n, sepSet Y T n := by
    ext Z; rw [mem_iUnion]
    constructor
    · intro h; exact (hev Z h).exists
    · rintro ⟨n, hn⟩; exact ⟨_, hsol n Z hn⟩
  refine ⟨hsol, hev, hSmeas, hsurv_eq, hsurv_eq ▸ MeasurableSet.iUnion hSmeas, fun t => ?_⟩
  have hgm : ∀ n, Measurable (fun Z => if Z ∈ sepSet Y T n then Y n t Z else 0) := fun n =>
    Measurable.ite (hSmeas n) (hYcont n t t.2).measurable measurable_const
  refine measurable_of_tendsto_metrizable hgm ?_
  rw [tendsto_pi_nhds]; intro Z
  by_cases hZ : SurvivesOn (pairField c K) T Z
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev Z hZ] with n hn
    rw [if_pos hn, particlePath_eq_of_isCFSolution c hK2 hKb hs (hsol n Z hn) t]
  · have hnot : ∀ n, Z ∉ sepSet Y T n := fun n hn => hZ ⟨_, hsol n Z hn⟩
    simp only [hnot, if_false, particlePath_eq_zero hZ t]
    exact tendsto_const_nhds

/-- #measurability: the survival set is measurable and `particlePath · t` is measurable. -/
theorem measurable_particlePath (c : ℝ) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hKb : KernelBounds s CK K) (hs : 0 ≤ s) {T : ℝ} (hT : 0 ≤ T) :
    MeasurableSet {Z : Config d N | SurvivesOn (pairField c K) T Z} ∧
      ∀ t : Icc (0 : ℝ) T, Measurable (fun Z : Config d N => particlePath (pairField c K) T Z t) := by
  have hR1 : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n => by
    have := n.cast_nonneg (α := ℝ); linarith
  have hex := fun n : ℕ => exists_truncFlow (d := d) (N := N) c (hR1 n) hK2 hKb hs hT
  choose X hX using hex
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have h := measurable_particlePath_of_flows c hK2 hKb hs (fun n => X n 0)
    (fun n => (hX n 0 h0mem).1) (fun n => (hX n 0 h0mem).2.1) (fun n => (hX n 0 h0mem).2.2.1)
    (fun n t ht => ((hX n 0 h0mem).2.2.2 t ht).1)
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem aemeasurable_particlePath (c : ℝ) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hKb : KernelBounds s CK K) (hs : 0 ≤ s) {T : ℝ} (hT : 0 ≤ T)
    (μ : Measure (Config d N)) (t : Icc (0 : ℝ) T) :
    AEMeasurable (fun Z : Config d N => particlePath (pairField c K) T Z t) μ :=
  ((measurable_particlePath c hK2 hKb hs hT).2 t).aemeasurable

end KineticRiesz.Impl.LaneE.Criterion
