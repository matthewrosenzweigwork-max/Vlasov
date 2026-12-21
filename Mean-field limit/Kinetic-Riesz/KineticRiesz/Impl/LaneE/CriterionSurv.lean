module

public import KineticRiesz.Impl.LaneE.CriterionTField
public import KineticRiesz.Shared.Particles
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# prop:criterion, SurvivesOn ↔ SurvivesUniquelyOn for `pairField c K` (any `c`, any horizon)

A collision-free solution on a compact interval keeps every pairwise distance `≥ δ > 0`. So two of
them solve the globally Lipschitz truncated field `pairField c K^{⟨R⟩}` (`2/R ≤ δ`) and agree.
This also gives restriction to shorter horizons. Consumers: C1 and C3 (the `particlePath` guard),
the induction, and F's N7 (horizon `b_N T`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace KineticRiesz.Impl.LaneE.Criterion

variable {d N : ℕ}

theorem isCFSolution_mono {F : Config d N → Config d N} {T T' : ℝ} {Z₀ : Config d N}
    {z : ℝ → Config d N} (hTT : T ≤ T') (h : IsCFSolution F T' Z₀ z) : IsCFSolution F T Z₀ z := by
  have hsub : Icc (0 : ℝ) T ⊆ Icc 0 T' := Icc_subset_Icc_right hTT
  exact ⟨h.1, fun t ht => h.2.1 t (hsub ht), fun t ht => (h.2.2 t (hsub ht)).mono hsub⟩

/-- Restriction of survival to a shorter horizon. -/
theorem SurvivesOn.mono {F : Config d N → Config d N} {T T' : ℝ} {Z₀ : Config d N}
    (hTT : T ≤ T') (h : SurvivesOn F T' Z₀) : SurvivesOn F T Z₀ :=
  let ⟨z, hz⟩ := h; ⟨z, isCFSolution_mono hTT hz⟩

theorem IsCFSolution.continuousOn {F : Config d N → Config d N} {T : ℝ} {Z₀ : Config d N}
    {z : ℝ → Config d N} (h : IsCFSolution F T Z₀ z) : ContinuousOn z (Icc 0 T) :=
  fun t ht => (h.2.2 t ht).continuousWithinAt

/-- A collision-free solution on `[0,T]` is `2/R`-separated for some `R ≥ 1`. -/
theorem IsCFSolution.exists_isSep {F : Config d N → Config d N} {T : ℝ} {Z₀ : Config d N}
    {z : ℝ → Config d N} (h : IsCFSolution F T Z₀ z) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ t ∈ Icc (0 : ℝ) T, IsSep R (z t) := by
  classical
  have hc := IsCFSolution.continuousOn h
  have hpair : ∀ i j : Fin N, ∃ δ : ℝ, 0 < δ ∧ (i ≠ j →
      ∀ t ∈ Icc (0 : ℝ) T, δ ≤ ‖(z t i).1 - (z t j).1‖) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun h => absurd hij h⟩
    by_cases hT : (Icc (0 : ℝ) T).Nonempty
    · have hg : ContinuousOn (fun t => ‖(z t i).1 - (z t j).1‖) (Icc 0 T) :=
        (((continuous_apply i).fst.comp_continuousOn hc).sub
          ((continuous_apply j).fst.comp_continuousOn hc)).norm
      obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hT hg
      refine ⟨‖(z t₀ i).1 - (z t₀ j).1‖, ?_, fun _ t ht => hmin ht⟩
      exact norm_pos_iff.2 (sub_ne_zero.2 (h.2.1 t₀ ht₀ i j hij))
    · exact ⟨1, one_pos, fun _ t ht => absurd ⟨t, ht⟩ hT⟩
  choose δ hδ0 hδ using hpair
  set m : ℝ := ∑ i, ∑ j, (δ i j)⁻¹ with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    (inv_pos.2 (hδ0 i j)).le
  refine ⟨1 + 2 * m, by linarith, fun t ht i j hij => ?_⟩
  have hle : (δ i j)⁻¹ ≤ m := by
    have h1 : (δ i j)⁻¹ ≤ ∑ j', (δ i j')⁻¹ :=
      Finset.single_le_sum (f := fun j' => (δ i j')⁻¹) (fun j' _ => (inv_pos.2 (hδ0 i j')).le)
        (Finset.mem_univ j)
    have h2 : ∑ j', (δ i j')⁻¹ ≤ m :=
      Finset.single_le_sum (f := fun i' => ∑ j', (δ i' j')⁻¹)
        (fun i' _ => Finset.sum_nonneg fun j' _ => (inv_pos.2 (hδ0 i' j')).le) (Finset.mem_univ i)
    exact h1.trans h2
  have hd := hδ i j hij t ht
  have hδp := hδ0 i j
  have : 2 ≤ 2 * m * δ i j := by
    have := mul_le_mul_of_nonneg_right hle hδp.le
    rw [inv_mul_cancel₀ hδp.ne'] at this
    linarith
  nlinarith [norm_nonneg ((z t i).1 - (z t j).1)]

theorem IsSep.mono {R R' : ℝ} (_hR : 0 ≤ R) (hRR : R ≤ R') {Z : Config d N} (h : IsSep R Z) :
    IsSep R' Z := fun i j hij =>
  (h i j hij).trans (mul_le_mul_of_nonneg_right hRR (norm_nonneg _))

/-- The truncated pair field is globally Lipschitz on `𝔻^N`. -/
theorem pairField_truncK_lipschitz (c : ℝ) {R : ℝ} {K : Pos d → Pos d} {L : ℝ≥0}
    (hL : LipschitzWith L (truncK R K)) :
    ∃ L' : ℝ≥0, LipschitzWith L' (pairField (N := N) c (truncK R K)) := by
  have hA := truncAcc_lipschitz (N := N) c hL
  set LA := Real.toNNReal (|c| * N * L * 2)
  refine ⟨max 1 LA, LipschitzWith.of_dist_le_mul fun Z Z' => ?_⟩
  rw [pairField_truncK, pairField_truncK]
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · calc dist (Z i).2 (Z' i).2 ≤ dist (Z i) (Z' i) := by
          rw [Prod.dist_eq]; exact le_max_right _ _
      _ ≤ dist Z Z' := dist_le_pi_dist _ _ _
      _ ≤ (max 1 LA : ℝ≥0) * dist Z Z' := by
          refine le_mul_of_one_le_left dist_nonneg ?_
          exact_mod_cast le_max_left 1 LA
  · have hP : dist (fun j => (Z j).1) (fun j => (Z' j).1) ≤ dist Z Z' :=
      (dist_pi_le_iff dist_nonneg).2 fun j =>
        (by rw [Prod.dist_eq]; exact le_max_left _ _ : dist (Z j).1 (Z' j).1 ≤ dist (Z j) (Z' j)).trans
          (dist_le_pi_dist _ _ _)
    calc dist (truncAcc c R K (fun j => (Z j).1) i) (truncAcc c R K (fun j => (Z' j).1) i)
        ≤ dist (truncAcc c R K (fun j => (Z j).1)) (truncAcc c R K (fun j => (Z' j).1)) :=
          dist_le_pi_dist _ _ _
      _ ≤ LA * dist (fun j => (Z j).1) (fun j => (Z' j).1) := hA.dist_le_mul _ _
      _ ≤ (max 1 LA : ℝ≥0) * dist Z Z' := by
          gcongr
          exact_mod_cast le_max_right 1 LA

/-- On the separated set the true and the truncated derivatives coincide. -/
theorem IsCFSolution.hasDerivWithinAt_trunc {c R : ℝ} (hR : 0 < R) {K : Pos d → Pos d} {T : ℝ}
    {Z₀ : Config d N} {z : ℝ → Config d N} (h : IsCFSolution (pairField c K) T Z₀ z)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, IsSep R (z t)) :
    ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt z (pairField c (truncK R K) (z t)) (Icc 0 T) t :=
  fun t ht => by rw [pairField_truncK_eq hR c K (hsep t ht)]; exact h.2.2 t ht

/-- Uniqueness of collision-free solutions of `pairField c K` on `[0,T]`. -/
theorem isCFSolution_eqOn (c : ℝ) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hKb : KernelBounds s CK K) (hs : 0 ≤ s) {T : ℝ} {Z₀ : Config d N}
    {z z' : ℝ → Config d N} (hz : IsCFSolution (pairField c K) T Z₀ z)
    (hz' : IsCFSolution (pairField c K) T Z₀ z') : EqOn z z' (Icc 0 T) := by
  obtain ⟨R₁, hR₁, hs₁⟩ := IsCFSolution.exists_isSep hz
  obtain ⟨R₂, hR₂, hs₂⟩ := IsCFSolution.exists_isSep hz'
  set R := max R₁ R₂
  have hR1 : 1 ≤ R := hR₁.trans (le_max_left _ _)
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hsep1 : ∀ t ∈ Icc (0 : ℝ) T, IsSep R (z t) := fun t ht =>
    IsSep.mono (zero_le_one.trans hR₁) (le_max_left _ _) (hs₁ t ht)
  have hsep2 : ∀ t ∈ Icc (0 : ℝ) T, IsSep R (z' t) := fun t ht =>
    IsSep.mono (zero_le_one.trans hR₂) (le_max_right _ _) (hs₂ t ht)
  obtain ⟨L₀, hL₀⟩ := exists_lipschitz_truncK hK2 hKb hs hR1
  obtain ⟨L, hL⟩ := pairField_truncK_lipschitz (N := N) c hL₀
  have hd1 := IsCFSolution.hasDerivWithinAt_trunc hR hz hsep1
  have hd2 := IsCFSolution.hasDerivWithinAt_trunc hR hz' hsep2
  have hnh : ∀ t ∈ Ico (0 : ℝ) T, Icc 0 T ∈ 𝓝[≥] t := fun t ht =>
    mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
  refine ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ) (K := L)
    (v := fun _ => pairField c (truncK R K))
    (fun t _ => hL.lipschitzOnWith) (IsCFSolution.continuousOn hz)
    (fun t ht => (hd1 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hnh t ht))
    (fun _ _ => mem_univ _) (IsCFSolution.continuousOn hz')
    (fun t ht => (hd2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hnh t ht))
    (fun _ _ => mem_univ _) (hz.1.trans hz'.1.symm)

theorem survivesUniquelyOn_iff (c : ℝ) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hKb : KernelBounds s CK K) (hs : 0 ≤ s) (T : ℝ) (Z₀ : Config d N) :
    SurvivesUniquelyOn (pairField c K) T Z₀ ↔ SurvivesOn (pairField c K) T Z₀ := by
  refine ⟨fun ⟨z, hz, _⟩ => ⟨z, hz⟩, fun ⟨z, hz⟩ => ⟨z, hz, fun z' hz' => ?_⟩⟩
  exact isCFSolution_eqOn c hK2 hKb hs hz hz'

/-- On survival, `particlePath` is the (unique) collision-free solution. -/
theorem particlePath_eq_of_isCFSolution (c : ℝ) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hKb : KernelBounds s CK K) (hs : 0 ≤ s) {T : ℝ} {Z₀ : Config d N}
    {z : ℝ → Config d N} (hz : IsCFSolution (pairField c K) T Z₀ z) (t : Icc (0 : ℝ) T) :
    particlePath (pairField c K) T Z₀ t = z t := by
  classical
  have hsu : SurvivesUniquelyOn (pairField c K) T Z₀ :=
    (survivesUniquelyOn_iff c hK2 hKb hs T Z₀).2 ⟨z, hz⟩
  simp only [particlePath, dif_pos hsu]
  exact isCFSolution_eqOn c hK2 hKb hs (Classical.choose_spec hsu).1 hz t.2

end KineticRiesz.Impl.LaneE.Criterion
