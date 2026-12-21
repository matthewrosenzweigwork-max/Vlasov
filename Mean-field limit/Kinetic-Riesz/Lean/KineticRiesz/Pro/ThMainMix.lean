module

public import KineticRiesz.Pro.ThMainKL
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {a : ℝ} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem blend_map (P R : Measure α) {g : α → β} (hg : Measurable g) :
    (blend a P R).map g = blend a (P.map g) (R.map g) := by
  rw [blend, blend, Measure.map_add _ _ hg, Measure.map_smul _ hg.aemeasurable,
    Measure.map_smul _ hg.aemeasurable]

theorem blend_prob (P R : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (ha : 0 < a) (ha1 : a < 1) : IsProbabilityMeasure (blend a P R) := by
  constructor
  rw [blend, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add ha.le (sub_nonneg.2 ha1.le),
    add_sub_cancel, ENNReal.ofReal_one]

theorem blend_dens {X : Type*} [MeasureSpace X] {f g h : X → ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hg0 : ∀ z, 0 ≤ g z)
    (hh : (fun z => a * f z + (1-a)*g z) =ᵐ[volume] h) :
    (volume.withDensity fun z => ENNReal.ofReal (h z)) =
      blend a (volume.withDensity fun z => ENNReal.ofReal (f z))
        (volume.withDensity fun z => ENNReal.ofReal (g z)) := by
  have hb := sub_nonneg.2 ha1.le
  let F := fun z => ENNReal.ofReal (f z)
  let G := fun z => ENNReal.ofReal (g z)
  have hF : Measurable (ENNReal.ofReal a • F) := measurable_const.mul hf.ennreal_ofReal
  rw [blend, ← withDensity_smul' _ F ENNReal.ofReal_ne_top,
    ← withDensity_smul' _ G ENNReal.ofReal_ne_top, ← withDensity_add_left hF]
  refine withDensity_congr_ae ?_
  filter_upwards [hh] with z hz
  rw [← hz, ENNReal.ofReal_add (mul_nonneg ha.le (hf0 z)) (mul_nonneg hb (hg0 z)),
      ENNReal.ofReal_mul ha.le, ENNReal.ofReal_mul hb]
  rfl


theorem prod_symm (N : ℕ) {r : Phase d → ℝ} (hr : IsProbDensity r) :
    IsSymmetric (prodLaw r N) := by
  have := restore_densMeas_isProb hr
  intro σ
  unfold prodLaw
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hm : Measurable fun Z : Config d N => Z ∘ σ := by fun_prop
  have hpre : (fun Z : Config d N => Z ∘ σ) ⁻¹' univ.pi s = univ.pi fun j => s (σ.symm j) := by
    ext Z
    simp only [mem_preimage, mem_univ_pi, Function.comp_apply]
    constructor
    · intro h j; simpa using h (σ.symm j)
    · intro h i; simpa using h (σ i)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  exact Equiv.prod_comp σ.symm (fun i => densMeas r (s i))

def mix (a : ℝ) (P : Config d N → ℝ) (r : Phase d → ℝ) (Z : Config d N) :=
  a * P Z + (1-a) * ∏ i, r (Z i)

theorem mix_eq {P : Config d N → ℝ} {r : Phase d → ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hp : Measurable P) (hp0 : ∀ Z, 0 ≤ P Z)
    (hr : IsProbDensity r) :
    configMeas (mix a P r) = blend a (configMeas P) (prodLaw r N) := by
  rw [Impl.LaneE.Criterion.prodLaw_eq_withDensity hr]
  exact blend_dens ha ha1 hp hp0
    (g := prodDensity r) (fun Z => Finset.prod_nonneg fun _ _ => hr.1 _) (ae_of_all _ fun _ => rfl)

theorem mix_props {P : Config d N → ℝ} {r : Phase d → ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hp : Measurable P) (hp0 : ∀ Z, 0 ≤ P Z)
    [IsProbabilityMeasure (configMeas P)] (hsym : IsSymmetric (configMeas P))
    (hr : IsProbDensity r) (hrm : Measurable r) :
    Measurable (mix a P r) ∧ (∀ Z, 0 ≤ mix a P r Z) ∧
    IsProbabilityMeasure (configMeas (mix a P r)) ∧ IsSymmetric (configMeas (mix a P r)) := by

  have := restore_densMeas_isProb hr
  have : IsProbabilityMeasure (prodLaw r N) := by unfold prodLaw; infer_instance
  rw [mix_eq ha ha1 hp hp0 hr]
  refine ⟨?_, ?_, blend_prob _ _ ha ha1, ?_⟩
  · unfold mix
    exact (measurable_const.mul hp).add (measurable_const.mul
      (Finset.measurable_fun_prod _ fun i _ => hrm.comp (measurable_pi_apply i)))
  · intro Z
    exact add_nonneg (mul_nonneg ha.le (hp0 _)) (mul_nonneg (sub_nonneg.2 ha1.le)
      (Finset.prod_nonneg fun _ _ => hr.1 _))
  · intro σ
    have hm : Measurable (fun Z : Config d N => Z ∘ σ) := by fun_prop
    rw [blend_map _ _ hm, hsym σ, prod_symm _ hr σ]

theorem blend_marg (P : Measure (Config d N)) {r : Phase d → ℝ} (hr : IsProbDensity r)
    (hk : k ≤ N) :
    margLE k hk (blend a P (prodLaw r N)) = blend a (margLE k hk P) (prodLaw r k) := by
  have := restore_densMeas_isProb hr
  have hm : Measurable (fun Z : Config d N => fun i : Fin k => Z (Fin.castLE hk i)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  rw [margLE, blend_map _ _ hm]
  exact congrArg (blend a (margLE k hk P)) (restore_margLE_pi (densMeas r) hk)


variable {μ r f : Phase d → ℝ}
theorem prod_one_blend (hμ : IsProbDensity μ) (hr : IsProbDensity r) (hf : IsProbDensity f)
    (hm : blend a (densMeas μ) (densMeas r) = densMeas f) :
    blend a (prodLaw μ 1) (prodLaw r 1) = prodLaw f 1 := by
  have := restore_densMeas_isProb hμ
  have := restore_densMeas_isProb hr
  have := restore_densMeas_isProb hf
  unfold prodLaw
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [blend, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.pi_pi,
    Measure.pi_pi, Fintype.prod_unique, Fintype.prod_unique, Fintype.prod_unique, ← hm]
  rfl

theorem init_blend {Q : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (Q N)]
    {u w : ℕ → Phase d → ℝ} {b : ℕ → ℝ}
    (hu : ∀ n, IsProbDensity (u n)) (hw : ∀ n, IsProbDensity (w n)) (hf : IsProbDensity f)
    (hb : ∀ n, 0 < b n) (hb1 : ∀ n, b n < 1)
    (hm : ∀ n, blend (b n) (densMeas (u n)) (densMeas (w n)) = densMeas f)
    (ht : Tendsto b atTop (𝓝 1))
    (h1 : ∀ n, marg 1 n (Q (1+n)) = prodLaw (u (1+n)) 1)
    (hi : ∀ k, 1 ≤ k → Tendsto (fun n => klDiv (marg k n (Q (k+n)))
      (prodLaw (u (k+n)) k)) atTop (𝓝 0)) :
    InitCond f (fun n => blend (b n) (Q n) (prodLaw (w n) n)) := by
  have hμ (n) := restore_densMeas_isProb (hu n)
  have hr (n) := restore_densMeas_isProb (hw n)
  have hν := restore_densMeas_isProb hf

  have he (k n : ℕ) :
      marg k n (blend (b (k+n)) (Q (k+n)) (prodLaw (w (k+n)) (k+n))) =
        blend (b (k+n)) (marg k n (Q (k+n))) (prodLaw (w (k+n)) k) :=
    blend_marg _ (hw _) (Nat.le_add_right k n)
  constructor
  · intro n
    rw [he, h1]
    exact prod_one_blend (hu _) (hw _) hf (hm _)
  intro k hk
  have ht' : Tendsto (fun n => b (k+n)) atTop (𝓝 1) :=
    ht.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n k) tendsto_id)
  have hb' : Tendsto (fun n => ENNReal.ofReal (k * Real.binEntropy (b (k+n)))) atTop (𝓝 0) := by
    simp_rw [ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal k)
      (entropy_tendsto _ ht') (Or.inr ENNReal.ofReal_ne_top)
  have hsum := (hi k hk).add hb'
  rw [zero_add] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  dsimp
  rw [he]
  have : IsProbabilityMeasure (marg k n (Q (k+n))) := by
    unfold marg; infer_instance
  exact entropy_blend (P := marg k n (Q (k+n))) (hb _) (hb1 _) (hm _)

