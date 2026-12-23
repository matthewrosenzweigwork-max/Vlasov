module
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillLabels
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillAxial
public import KineticRiesz.Ext.KRReview.Good
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH KineticRiesz.LaneF
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal
variable {d N k : ℕ}

abbrev allPerms (N : ℕ) : Finset (Equiv.Perm (Fin N)) := Finset.univ

def permWeight (N : ℕ) : ℝ≥0∞ := ((allPerms N).card : ℝ≥0∞)⁻¹

def labelPart (hk : k ≤ N) (Q : Measure (Config d N))
    (S : Finset (Equiv.Perm (Fin N))) : Measure (Config d k) :=
  permWeight N • ∑ σ ∈ S, Q.map (fun Z i => Z (σ (Fin.castLE hk i)))

theorem permWeight_ne_top (N : ℕ) : permWeight N ≠ ∞ := by
  unfold permWeight
  rw [ENNReal.inv_ne_top]
  exact_mod_cast Fintype.card_ne_zero

theorem symmLaw_ac_prod {f : Phase d → ℝ} (hf : IsProbDensity f)
    {Q : Measure (Config d N)} (hQ : Q ≪ prodLaw f N) : symmLaw Q ≪ prodLaw f N := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hAz
  rw [symmLaw_apply Q hA]
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun σ _ => hQ ?_
  have hh := LaneE.prodLaw_isSymmetric (N := N) hf σ
  rw [← Measure.map_apply (measurable_comp_perm σ) hA,hh,hAz]

/-- The exact marginal partition is formed on the original permutation space.
Filling commutes with this partition; it does not create any additional good
mass by discarding the identity of partner labels. -/
theorem filled_symm_marg_split (hk : k ≤ N) {T : Phase d → Phase d} (hT : Measurable T)
    {f : Phase d → ℝ} (hf : IsProbDensity f) (Q : Measure (Config d N)) [IsFiniteMeasure Q]
    (hQ : Q ≪ prodLaw f N) (p : Equiv.Perm (Fin N) → Prop) [DecidablePred p] :
    let H := fillLaw (prodLaw f N) (fun Z i => T (Z i)) Q
    margLE k hk (fillLaw (prodLaw f N) (fun Z i => T (Z i)) (symmLaw Q)) =
      labelPart hk H ((allPerms N).filter p) +
      labelPart hk H ((allPerms N).filter fun σ => ¬ p σ) := by
  intro H
  have : IsFiniteMeasure (symmLaw Q) := ⟨by
    rw [symmLaw_apply_univ]; exact measure_lt_top Q _⟩
  rw [margLE_fillLaw hk hT hf _ (symmLaw_ac_prod hf hQ)]
  let F := fun Q' : Measure (Config d k) => fillLaw (prodLaw f k) (fun Z i => T (Z i)) Q'
  let L := fun σ : Equiv.Perm (Fin N) => H.map (fun Z i => Z (σ (Fin.castLE hk i)))
  have h₁ := congrArg F (margLE_symmLaw k hk Q)
  have h₂ := fillLaw_label_average hf hT hk Q hQ (allPerms N) (permWeight_ne_top N)
  have h₃ : permWeight N • (∑ σ ∈ allPerms N, L σ) =
       permWeight N • (∑ σ ∈ (allPerms N).filter p, L σ) +
       permWeight N • (∑ σ ∈ (allPerms N).filter fun σ => ¬p σ, L σ) := by
    rw [← smul_add,Finset.sum_filter_add_sum_filter_not]
  exact h₁.trans (h₂.trans h₃)

/-- Turning the normalized good-pattern law bound into a subprobability
bound uses only its original sampling weight. The case of no good pattern
has zero mass without requiring inversion of zero. -/
theorem good_part_filled_le (hk : k ≤ N) {T : Phase d → Phase d} (hT : Measurable T)
    {f : Phase d → ℝ} (hf : IsProbDensity f) (Q : Measure (Config d N)) [IsFiniteMeasure Q]
    (hQ : Q ≪ prodLaw f N) (S : Finset (Equiv.Perm (Fin N))) {C : ℝ≥0∞}
    (hGood : (↑S.card : ℝ≥0∞)⁻¹ • (∑ σ ∈ S, Q.map (fun Z i => Z (σ (Fin.castLE hk i)))) ≤
      C • prodLaw f k) :
    labelPart hk (fillLaw (prodLaw f N) (fun Z i => T (Z i)) Q) S ≤ C • prodLaw f k := by
  by_cases hS : S = ∅
  · rw [labelPart,hS,Finset.sum_empty,smul_zero]
    exact bot_le
  have hS0 : (S.card : ℝ≥0∞) ≠ 0 := by simpa [Finset.card_eq_zero] using hS
  have hn := ENNReal.inv_ne_top.mpr hS0
  have hP := LaneE.prodLaw_isProbabilityMeasure hf k
  have hMeas : Measurable (fun (Z : Config d k) i => T (Z i)) :=
    Measurable.of_eval fun i => hT.comp (measurable_pi_apply i)
  have hFill := fillLaw_le_smul hMeas hGood
  rw [fillLaw_label_average hf hT hk Q hQ S hn] at hFill
  apply le_trans ?_ hFill
  have hCards : (S.card : ℝ≥0∞) ≤ ((allPerms N).card : ℝ≥0∞) :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ S))
  have hInv := ENNReal.inv_le_inv.mpr hCards
  intro A
  rw [labelPart,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  gcongr
  exact hInv

end KineticRiesz.Impl.LaneH.GibbsUltra
