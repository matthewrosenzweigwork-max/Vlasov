module
public import KineticRiesz.Ext.KRFar.Center
public import KineticRiesz.Ext.KRFar.Envelope
public import KineticRiesz.Ext.KRTight.CutRecord

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged.FarField
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct

variable {d k m N : ℕ} {T : ℝ≥0} {K A : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {ψ : Phase d → ℝ} {R C : ℝ}

def full (A : Pos d → Pos d) (z y : Phase d) := A (z.1-y.1)
def cut (A : Pos d → Pos d) (ψ : Phase d → ℝ) (R : ℝ) (z y : Phase d) :=
  cutKernel A ψ R z.1 y
def loss (A : Pos d → Pos d) (ψ : Phase d → ℝ) (R : ℝ) (z y : Phase d) :=
  cut A ψ R z y - full A z y

theorem full_meas (ha : Measurable A) : Measurable (Function.uncurry (full A)) := by
  unfold full Function.uncurry; fun_prop
theorem cut_meas (ha : Measurable A) (hψ : IsPhaseCutoff ψ) (R : ℝ) :
    Measurable (Function.uncurry (cut A ψ R)) := by
  have hm := hψ.1.continuous.measurable
  unfold cut cutKernel Function.uncurry; fun_prop
theorem loss_meas (ha : Measurable A) (hψ : IsPhaseCutoff ψ) (R : ℝ) :
    Measurable (Function.uncurry (loss A ψ R)) :=
  (cut_meas ha hψ R).sub (full_meas ha)
theorem cut_bd (hb : ∀ x, ‖A x‖ ≤ C) (hψ : IsPhaseCutoff ψ) (R) (z y : Phase d) :
    ‖cut A ψ R z y‖ ≤ C := by
  unfold cut cutKernel
  rw [norm_smul, Real.norm_of_nonneg (hψ.2.1 _).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hψ.2.1 _).2).trans (hb _)
theorem loss_weight (hb : ∀ x, ‖A x‖ ≤ C) (hψ : IsPhaseCutoff ψ) (R) (z y : Phase d) :
    ‖loss A ψ R z y‖ ≤ ‖weight ψ C R y‖ := by
  unfold loss cut cutKernel full weight
  rw [norm_sub_rev, ← one_smul ℝ (A (z.1-y.1)), ← mul_smul, mul_one, ← sub_smul, norm_smul,
    norm_mul]
  exact mul_le_mul_of_nonneg_left ((hb _).trans (Real.le_norm_self _)) (norm_nonneg _)

theorem avg_eq (B : Phase d → Phase d → Pos d) {ρ : Phase d → ℝ}
    (hρ : IsProbDensity ρ) (hN : 2 ≤ N) (i : Fin N) (Z : Config d N) :
    avg B ρ i Z = Real.sqrt N • ((((N:ℝ)-1)⁻¹) • ∑ j ∈ Finset.univ.filter (· ≠ i), B (Z i) (Z j)
      - ∫ y, ρ y • B (Z i) y) := by
  have he : (Finset.univ.filter (· ≠ i)) = Finset.univ.erase i := by ext j; simp
  have he' : ∫ y, B (Z i) y ∂densMeas ρ = ∫ y, ρ y • B (Z i) y := by
    rw [densMeas, integral_withDensity_eq_integral_toReal_smul₀
      hρ.2.1.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun y => by simp [ENNReal.toReal_ofReal (hρ.1 y)])
  have hpos : (N:ℝ)-1 ≠ 0 := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  unfold avg row
  rw [he, he', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem
    (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, div_eq_mul_inv, mul_smul, smul_sub,
    ← mul_smul, inv_mul_cancel₀ hpos, one_smul]

theorem avg_loss {ρ : Phase d → ℝ} (hρ : IsProbDensity ρ)
    (ha : Measurable A) (hb : ∀ x, ‖A x‖ ≤ C) (hψ : IsPhaseCutoff ψ)
    (R) (i : Fin N) (Z : Config d N) :
    avg (loss A ψ R) ρ i Z = avg (cut A ψ R) ρ i Z - avg (full A) ρ i Z := by
  have : IsProbabilityMeasure (densMeas ρ) := densMeas_isProbabilityMeasure' hρ
  have hcut : Integrable (cut A ψ R (Z i)) (densMeas ρ) :=
    Integrable.of_bound ((cut_meas ha hψ R).comp measurable_prodMk_left).aestronglyMeasurable C
      (ae_of_all _ (cut_bd hb hψ R _))
  have hfull : Integrable (full A (Z i)) (densMeas ρ) :=
    Integrable.of_bound ((full_meas ha).comp measurable_prodMk_left).aestronglyMeasurable C
      (ae_of_all _ fun y => hb _)
  unfold avg
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold row loss
  rw [integral_sub hcut hfull, sub_sub_sub_comm]

theorem prob (hf : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (t : Icc (0:ℝ) T) : IsProbDensity (f t) :=
  Impl.LaneE.Criterion.isProbDensity_of_continuous (hsol.regular _ t.2).1.continuous
    (hsol.nonneg _ t.2) (Impl.LaneE.Criterion.densMeas_isProbabilityMeasure_of_sol hf hsol t.2)

#print axioms avg_eq
#print axioms avg_loss
end KineticRiesz.Pro.Tagged.FarField
