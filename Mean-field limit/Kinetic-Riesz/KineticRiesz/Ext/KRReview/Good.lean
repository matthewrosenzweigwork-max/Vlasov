module
public import KineticRiesz.Impl.LaneG.FailEntI4KPos
public import KineticRiesz.Impl.LaneC.FailIII.I3DOfDk

/-! Good patterns for rounded pairs. Adapted from FailEntGoodMarg,
using its KL domination lemma and the k=1 result of FailIII.I3DOfDk. -/
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round
open MeasureTheory Set Filter Real InformationTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal Nat

variable {d n : ℕ}

@[expose] def GoodDom (fc : Phase d → ℝ) (M : ℕ → (n : ℕ) → Measure (Config d (2*n))) : Prop :=
    ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
        ∀ hk : k ≤ 2 * n,
          ENNReal.ofReal (1 - ε) •
              ((((Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * n)) =>
                    Function.Injective fun i : Fin k =>
                      grpIdx (m := 2) (σ (Fin.castLE hk i))).card : ℝ≥0∞)⁻¹) •
                ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * n)) =>
                    Function.Injective fun i : Fin k => grpIdx (m := 2) (σ (Fin.castLE hk i))),
                  (M j n).map fun Z (i : Fin k) => Z (σ (Fin.castLE hk i))) ≤
            prodLaw fc k

variable {fc : Phase d → ℝ} {M : ℕ → (n : ℕ) → Measure (Config d (2*n))}

theorem one_of_good (hI3 : GoodDom fc M) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ hk : 1 ≤ 2 * n,
      (ENNReal.ofReal (1 - ε) • symmLaw (M j n)).map (fun Z => Z ⟨0, hk⟩) ≤ densMeas fc := by
  intro ε hε
  filter_upwards [hI3 1 le_rfl ε hε] with j hj
  filter_upwards [hj] with n hn hk
  exact KineticRiesz.Impl.LaneC.FailIII.i3dk_one_imp_i3d fc (M j n) _ hk (hn hk)

theorem kl_good (hf : IsProbDensity fc) (hp : ∀ᶠ j in atTop, ∀ᶠ n in atTop, IsProbabilityMeasure (M j n))
    (hI3 : GoodDom fc M) :
    ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ hk : k ≤ 2 * n,
        (((Finset.univ : Finset (Equiv.Perm (Fin (2 * n)))).filter (fun σ =>
              Function.Injective fun i : Fin k => grpIdx (m := 2) (σ (Fin.castLE hk i)))).card /
            (Finset.univ : Finset (Equiv.Perm (Fin (2 * n)))).card : ℝ≥0∞) *
          klDiv ((((Finset.univ : Finset (Equiv.Perm (Fin (2 * n)))).filter (fun σ =>
              Function.Injective fun i : Fin k =>
                grpIdx (m := 2) (σ (Fin.castLE hk i)))).card : ℝ≥0∞)⁻¹ •
            ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (2 * n)))).filter (fun σ =>
                Function.Injective fun i : Fin k => grpIdx (m := 2) (σ (Fin.castLE hk i))),
              (M j n).map
                (fun Z : Config d (2 * n) => fun i : Fin k => Z (σ (Fin.castLE hk i))))
            (prodLaw fc k) ≤ ENNReal.ofReal ε := by
  intro k hk1 ε hε
  set ε' : ℝ := 1 - exp (-ε) with hε'
  have hexp : exp (-ε) < 1 := by rw [← exp_zero]; exact exp_lt_exp.2 (by linarith)
  have hε'0 : 0 < ε' := by rw [hε']; linarith
  have hc : 1 - ε' = exp (-ε) := by rw [hε']; ring
  filter_upwards [hI3 k hk1 ε' hε'0, hp] with j hj hpj
  filter_upwards [hj, hpj] with n hn hP hk
  have := KineticRiesz.LaneE.prodLaw_isProbabilityMeasure hf k
  set S := (Finset.univ : Finset (Equiv.Perm (Fin (2 * n)))).filter (fun σ =>
    Function.Injective fun i : Fin k => grpIdx (m := 2) (σ (Fin.castLE hk i))) with hS
  rcases S.eq_empty_or_nonempty with h0 | hne
  · rw [h0, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div, zero_mul]
    exact zero_le
  have hproj : Measurable (fun Z : Config d (2 * n) => fun i : Fin k => Z (Fin.castLE hk i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hmaps : ∀ σ : Equiv.Perm (Fin (2 * n)), IsProbabilityMeasure ((M j n).map
      (fun Z : Config d (2 * n) => fun i : Fin k => Z (σ (Fin.castLE hk i)))) := fun σ =>
    (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_iff.mpr fun i => measurable_pi_apply _).aemeasurable).2 inferInstance
  have := isProbabilityMeasure_avg (fun σ : Equiv.Perm (Fin (2 * n)) =>
    (M j n).map
      (fun Z : Config d (2 * n) => fun i : Fin k => Z (σ (Fin.castLE hk i)))) S hne
  have hkl := klDiv_le_of_smul_le (c := 1 - ε') (by rw [hc]; exact exp_pos _) (hn hk)
  rw [hc, ← exp_neg, neg_neg, log_exp] at hkl
  have hw : ((S.card : ℝ≥0∞) / (Finset.univ : Finset (Equiv.Perm (Fin (2 * n)))).card) ≤ 1 := by
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]; exact_mod_cast Finset.card_filter_le _ _
  calc _ ≤ 1 * ENNReal.ofReal ε := mul_le_mul' hw hkl
    _ = ENNReal.ofReal ε := one_mul _


#print axioms one_of_good
#print axioms kl_good

end KineticRiesz.Pro.Round
