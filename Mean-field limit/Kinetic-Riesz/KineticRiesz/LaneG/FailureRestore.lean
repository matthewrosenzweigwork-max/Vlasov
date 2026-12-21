module

public import KineticRiesz.LaneG.FailureSmoothKL
public import KineticRiesz.Impl.LaneF.RestoreEntropy
public import KineticRiesz.Frozen.LaneF.RestoreQ

/-!
# th:failure, node F15: restoration in the agreed shape (PRD-30; F's staged helpers)

Consumer: F20 (via F16d `exists_smoothed_law`). With `P = (1-γ) P°`, `P° = f^{⊗N}.withDensity g°`,
`0 ≤ g° ≤ C°`, F's `restoreQ` is `f^{⊗N}.withDensity g` with
`g = (1-γ) g° + γ ∏_i ρ(Z_i)`, `0 ≤ ρ ≤ γ⁻¹` (proof of th:failure: "the relative density is bounded
for each fixed `N` since the original one is bounded and `r ≤ f°/γ`"), symmetric, with every
one-particle marginal equal to `f`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set KineticRiesz.LaneG KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open scoped ENNReal

variable {d N : ℕ}

theorem pi_withDensity_ofReal {α : Type*} [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν]
    {ρ : α → ℝ} (hρm : Measurable ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (N : ℕ) :
    Measure.pi (fun _ : Fin N => ν.withDensity fun x => ENNReal.ofReal (ρ x)) =
      (Measure.pi fun _ : Fin N => ν).withDensity fun Z => ENNReal.ofReal (∏ i, ρ (Z i)) := by
  have : SigmaFinite (ν.withDensity fun x => ENNReal.ofReal (ρ x)) := inferInstance
  refine Measure.pi_eq (μ := fun _ : Fin N => ν.withDensity fun x => ENNReal.ofReal (ρ x))
    fun S hS => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), Measure.restrict_pi_pi]
  simp_rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hρ0 _)]
  rw [lintegral_pi_prod N _ (fun _ x => ENNReal.ofReal (ρ x)) fun _ => hρm.ennreal_ofReal]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hS i)).symm

theorem isSymmetric_pi_const (r : Measure (Phase d)) [SigmaFinite r] :
    IsSymmetric (Measure.pi fun _ : Fin N => r) := by
  intro σ
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hm : Measurable fun Z : Config d N => Z ∘ σ := by fun_prop
  have hpre : (fun Z : Config d N => Z ∘ σ) ⁻¹' univ.pi s = univ.pi fun j => s (σ.symm j) := by
    ext Z
    simp only [mem_preimage, mem_univ_pi, Function.comp_apply]
    constructor
    · intro h j; simpa using h (σ.symm j)
    · intro h i; simpa using h (σ i)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  exact Equiv.prod_comp σ.symm (fun i => r (s i))

theorem isSymmetric_add {μ ν : Measure (Config d N)} (hμ : IsSymmetric μ) (hν : IsSymmetric ν) :
    IsSymmetric (μ + ν) := fun σ => by
  rw [Measure.map_add _ _ (by fun_prop), hμ σ, hν σ]

theorem isSymmetric_smul {μ : Measure (Config d N)} (hμ : IsSymmetric μ) (c : ℝ≥0∞) :
    IsSymmetric (c • μ) := fun σ => by
  have hm : Measurable fun Z : Config d N => Z ∘ σ := by fun_prop
  rw [Measure.map_smul, hμ σ]
  all_goals exact hm.aemeasurable

theorem map_eval_of_isSymmetric {μ : Measure (Config d N)} (hμ : IsSymmetric μ) (i j : Fin N) :
    μ.map (fun Z => Z i) = μ.map (fun Z => Z j) := by
  have h := hμ (Equiv.swap i j)
  conv_lhs => rw [← h]
  rw [Measure.map_map (measurable_pi_apply i) (by fun_prop)]
  congr 1
  funext Z
  simp

/-- **F15**: F's restoration of `(1-γ) P°` in the agreed shape. -/
theorem restoreQ_shape (h1 : 1 ≤ N) {f : Phase d → ℝ} (hf : IsProbDensity f)
    {g₀ : Config d N → ℝ} (hg₀m : Measurable g₀) {C₀ : ℝ} (hg₀ : ∀ Z, g₀ Z ∈ Icc 0 C₀)
    (hP₀ : IsProbabilityMeasure ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g₀ Z)))
    (hsym : IsSymmetric ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g₀ Z)))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdom : (ENNReal.ofReal (1 - γ) • (prodLaw f N).withDensity fun Z => ENNReal.ofReal (g₀ Z)).map
      (fun Z => Z ⟨0, h1⟩) ≤ densMeas f) :
    ∃ g : Config d N → ℝ, Measurable g ∧
      (∀ Z, g Z ∈ Icc 0 ((1 - γ) * C₀ + γ * γ⁻¹ ^ N)) ∧
      restoreQ h1 f (ENNReal.ofReal (1 - γ) •
          (prodLaw f N).withDensity fun Z => ENNReal.ofReal (g₀ Z)) γ =
        (prodLaw f N).withDensity (fun Z => ENNReal.ofReal (g Z)) ∧
      IsProbabilityMeasure ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)) ∧
      IsSymmetric ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)) ∧
      ∀ i, ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)).map (fun Z => Z i) =
        densMeas f := by
  have := restore_densMeas_isProb hf
  set P₀ := (prodLaw f N).withDensity fun Z => ENNReal.ofReal (g₀ Z) with hP₀def
  set P := ENNReal.ofReal (1 - γ) • P₀ with hPdef
  have hPu : P univ = ENNReal.ofReal (1 - γ) := by
    rw [hPdef, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  set r := restoreR h1 f P γ with hrdef
  have hr := restore_restoreR_isProb h1 hf hγ0 hγ1 hPu hdom
  have hrle := restore_restoreR_le h1 f P γ
  have hac : r ≪ densMeas f := restore_ac_of_le_smul hrle
  have hγinv : (ENNReal.ofReal γ)⁻¹ = ENNReal.ofReal γ⁻¹ := (ENNReal.ofReal_inv_of_pos hγ0).symm
  have hrn := restore_rnDeriv_le_of_le_smul r (densMeas f)
    (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hγ0).ne') hrle
  set ρ : Phase d → ℝ := fun z => min (r.rnDeriv (densMeas f) z).toReal γ⁻¹ with hρdef
  have hρm : Measurable ρ := (Measure.measurable_rnDeriv _ _).ennreal_toReal.min measurable_const
  have hρb : ∀ z, ρ z ∈ Icc 0 γ⁻¹ := fun z =>
    ⟨le_min ENNReal.toReal_nonneg (inv_nonneg.2 hγ0.le), min_le_right _ _⟩
  have hreq : r = (densMeas f).withDensity fun z => ENNReal.ofReal (ρ z) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq r (densMeas f) hac]
    refine withDensity_congr_ae ?_
    filter_upwards [hrn] with z hz
    rw [hγinv] at hz
    have hne : r.rnDeriv (densMeas f) z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz
    have hle : (r.rnDeriv (densMeas f) z).toReal ≤ γ⁻¹ :=
      ENNReal.toReal_le_of_le_ofReal (inv_nonneg.2 hγ0.le) hz
    simp only [ρ, min_eq_left hle, ENNReal.ofReal_toReal hne]
  set g : Config d N → ℝ := fun Z => (1 - γ) * g₀ Z + γ * ∏ i, ρ (Z i) with hgdef
  have hPim : Measurable fun Z : Config d N => ∏ i, ρ (Z i) :=
    Finset.measurable_prod _ fun i _ => hρm.comp (measurable_pi_apply i)
  have hgm : Measurable g := (measurable_const.mul hg₀m).add (measurable_const.mul hPim)
  have hPib : ∀ Z : Config d N, ∏ i, ρ (Z i) ∈ Icc 0 (γ⁻¹ ^ N) := fun Z =>
    ⟨Finset.prod_nonneg fun i _ => (hρb _).1, by
      rw [← Fin.prod_const]
      exact Finset.prod_le_prod₀ (fun i _ => (hρb _).1) fun i _ => (hρb _).2⟩
  have hgb : ∀ Z, g Z ∈ Icc 0 ((1 - γ) * C₀ + γ * γ⁻¹ ^ N) := fun Z => by
    obtain ⟨a0, a1⟩ := hg₀ Z
    obtain ⟨b0, b1⟩ := hPib Z
    have h1γ : 0 ≤ 1 - γ := by linarith
    exact ⟨add_nonneg (mul_nonneg h1γ a0) (mul_nonneg hγ0.le b0),
      add_le_add (mul_le_mul_of_nonneg_left a1 h1γ) (mul_le_mul_of_nonneg_left b1 hγ0.le)⟩
  have hQ : restoreQ h1 f P γ = (prodLaw f N).withDensity (fun Z => ENNReal.ofReal (g Z)) := by
    rw [restoreQ, ← hrdef, hreq, pi_withDensity_ofReal _ hρm (fun z => (hρb z).1),
      ← prodLaw, hPdef, hP₀def, ← withDensity_smul _ hg₀m.ennreal_ofReal,
      ← withDensity_smul _ (show Measurable fun Z : Config d N => ENNReal.ofReal (∏ i, ρ (Z i))
        from ENNReal.measurable_ofReal.comp hPim),
      ← withDensity_add_left ((hg₀m.ennreal_ofReal).const_smul _)]
    congr 1
    funext Z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g]
    rw [ENNReal.ofReal_add (mul_nonneg (by linarith) (hg₀ Z).1)
      (mul_nonneg hγ0.le (hPib Z).1), ENNReal.ofReal_mul (by linarith),
      ENNReal.ofReal_mul hγ0.le]
  have hQsym : IsSymmetric (restoreQ h1 f P γ) := by
    rw [restoreQ]
    exact isSymmetric_add (isSymmetric_smul hsym _) (isSymmetric_smul (isSymmetric_pi_const r) _)
  have hQ0 := restore_map_restoreQ h1 hf hγ0 hγ1 hPu hdom
  rw [hQ] at hQsym hQ0
  refine ⟨g, hgm, hgb, hQ, ?_, hQsym, fun i => ?_⟩
  · constructor
    have := congrArg (fun μ : Measure (Phase d) => μ univ) hQ0
    rw [Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ, preimage_univ] at this
    rw [this]
    exact measure_univ
  · rw [map_eval_of_isSymmetric hQsym i ⟨0, h1⟩, hQ0]

end KineticRiesz.Impl.LaneG.Failure
