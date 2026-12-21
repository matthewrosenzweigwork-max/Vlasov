module

public import KineticRiesz.Pro.ClassMean

public import KineticRiesz.Impl.LaneA.ThClassKernelMoment
public import KineticRiesz.Impl.LaneP.LemEst.LE10f
public import KineticRiesz.Impl.LaneB.LemStatsA

/-! TC-15 and TC-16. Integrate conditional moments with a distinguished
coordinate and turn them into the pathwise first-moment input. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA.ThClass

theorem diagonal_lintegral_le {E : Type*} [MeasurableSpace E] {n : ℕ}
    (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin n)
    (g : E → (Fin n → E) → ℝ≥0∞)
    (hm : Measurable (fun Z : Fin n → E => g (Z i) Z))
    (hu : ∀ z Z, g z (Function.update Z i z) = g z Z)
    {B : ℝ≥0∞} (h : ∀ᵐ z ∂μ i, ∫⁻ Z, g z Z ∂Measure.pi μ ≤ B) :
    ∫⁻ Z, g (Z i) Z ∂Measure.pi μ ≤ B := by
  let u := fun w : (Fin n → E) × E => Function.update w.1 i w.2
  have hu' : MeasurePreserving u ((Measure.pi μ).prod (μ i)) (Measure.pi μ) :=
    Impl.LaneB.LemStats.measurePreserving_update μ i
  have ht := lintegral_map hm hu'.measurable (μ := (Measure.pi μ).prod (μ i))
  rw [hu'.map_eq] at ht
  rw [ht, lintegral_prod_symm (fun a => g (u a i) (u a)) (hm.comp hu'.measurable).aemeasurable]
  simp only [u, Function.update_self, hu]
  exact (lintegral_mono_ae h).trans_eq (by simp)

theorem first_moment_of_rpow {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (g : X → ℝ≥0∞) (hg : Measurable g)
    {r : ℝ} (hr : 1 ≤ r) {u : ℝ≥0∞} (hu : 0 < u) (hf : u ≠ ⊤) :
    ∫⁻ x, g x ∂μ ≤ u + u ^ (1 - r) * ∫⁻ x, g x ^ r ∂μ := by
  calc
    _ ≤ ∫⁻ x, u + u ^ (1 - r) * g x ^ r ∂μ := by
      apply lintegral_mono
      intro x
      rcases le_total (g x) u with hx | hx
      · exact hx.trans le_self_add
      · refine le_trans ?_ le_add_self
        rw [show r = (r - 1) + 1 by ring] -- separate the excess power
        rw [show 1 - (r - 1 + 1) = -(r - 1) by ring,
          ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hr) zero_le_one, ENNReal.rpow_one, ← mul_assoc]
        have hpow := ENNReal.rpow_le_rpow hx (sub_nonneg.mpr hr)
        have hi : u ^ (-(r - 1)) * u ^ (r - 1) = 1 := by
          rw [← ENNReal.rpow_add _ _ hu.ne' hf, neg_add_cancel, ENNReal.rpow_zero]
        exact le_mul_of_one_le_left' (hi.symm.le.trans (mul_le_mul_right hpow _))
    _ = _ := by
      rw [lintegral_add_left measurable_const, lintegral_const_mul _ (hg.pow_const _)]
      simp

variable {d q n : ℕ} {hq : 2 * q ≤ d} {s : ℝ}

def fluct (s : ℝ) (hq : 2 * q ≤ d) (N : ℕ) (side : Fin n → Fin q → ℕ)
    (μ : Phase d → ℝ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (t : ℝ)
    (i : Fin n) (z : Phase d) (Z : Fin n → Phase d) : Pos d :=
  (n : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
    centeredKernel μ N side Ψ (angAvgForce s q hq) j t z (Z j)

lemma centered_force_measurable {J : Pos d → Pos d → Pos d} (hJ : Measurable (fun p : Pos d × Pos d => J p.1 p.2))
    (ν : Measure (Phase d)) [IsProbabilityMeasure ν] (a : ℝ) (i j : Fin n) :
    Measurable (fun Z : Fin n → Phase d => a • (J (Z i).1 (Z j).1 - ∫ y, J (Z i).1 y.1 ∂ν)) := by
  have h : Measurable (Function.uncurry (fun z y : Phase d => J z.1 y.1)) :=
    hJ.comp (show Measurable (fun p : Phase d × Phase d => (p.1.1, p.2.1)) by fun_prop)
  exact (centered_measurable h ν i j).const_smul a

theorem fluct_measurable (s : ℝ) (hq : 2 * q ≤ d) (N : ℕ) (side : Fin n → Fin q → ℕ)
    (μ : Phase d → ℝ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (t : ℝ)
    (hprob : ∀ j, IsProbabilityMeasure (densMeas (compDens μ Ψ j t))) (i : Fin n) :
    Measurable (fun Z => fluct s hq N side μ Ψ t i (Z i) Z) := by
  have h (j : Fin n) : Measurable (fun Z : Fin n → Phase d =>
      centeredKernel μ N side Ψ (angAvgForce s q hq) j t (Z i) (Z j)) := by
    let : IsProbabilityMeasure (densMeas (compDens μ Ψ j t)) := hprob j
    exact centered_force_measurable (J := angAvgForce s q hq) (Impl.LaneP.LemEst.measurable_angAvgForce_joint s q hq) _ ((n : ℝ) * gridWeight N side j) i j
  exact (Finset.measurable_fun_sum (Finset.univ.erase i) fun j _ => h j).const_smul (n : ℝ)⁻¹

theorem fluct_moment (d q : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hq : 2 * q ≤ d)
    (hp : 2 ≤ d - q) (K : Set (Pos d)) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) (R M W r : ℝ)
    (hM : 0 ≤ M) (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (har : (((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) * r < ((d - q : ℕ) : ℝ)) :
    ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ (n N : ℕ) (side : Fin n → Fin q → ℕ) (μ : Phase d → ℝ)
      (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (t : ℝ) (i : Fin n),
      (∀ j, Measurable (compDens μ Ψ j t)) → (∀ j, IsProbabilityMeasure (densMeas (compDens μ Ψ j t))) →
      (∀ j y, compDens μ Ψ j t y ≤ M) → (∀ j y, compDens μ Ψ j t y ≠ 0 → ‖y.2‖ ≤ R) →
      (∀ j y, compDens μ Ψ j t y ≠ 0 → y.1 ∈ K ∧ ∀ l, δ ≤ planeRadius q hq l y.1) →
      (∀ j, (n : ℝ) * gridWeight N side j ≤ W) →
      ∫⁻ Z, ‖fluct s hq N side μ Ψ t i (Z i) Z‖ₑ ^ r
          ∂(Measure.pi fun j => densMeas (compDens μ Ψ j t)) ≤
        (n : ℝ≥0∞) ^ (1 - r) * ENNReal.ofReal Cst := by
  obtain ⟨Cst, hC, h⟩ := cond_moment_centeredKernel_le d q s hs0 hq hp K hK δ hδ R M W r hM hr1 hr2 har
  refine ⟨Cst, hC, fun n N side μ Ψ t i hm hprob hM' hR hK' hW => ?_⟩
  let : ∀ j, IsProbabilityMeasure (densMeas (compDens μ Ψ j t)) := hprob
  refine diagonal_lintegral_le _ i (fun z Z => ‖fluct s hq N side μ Ψ t i z Z‖ₑ ^ r)
    ((fluct_measurable s hq N side μ Ψ t hprob i).enorm.pow_const _) ?_ ?_
  · intro z Z
    have hu : fluct s hq N side μ Ψ t i z (Function.update Z i z) = fluct s hq N side μ Ψ t i z Z := by
      unfold fluct
      refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hu]
  · exact Impl.LaneF.ae_densMeas_of (hm i) fun z hz =>
      h n N side μ Ψ t i z hm hprob hM' hR hK' hW (hK' i z hz).1 (hK' i z hz).2

end KineticRiesz.Pro.Class
