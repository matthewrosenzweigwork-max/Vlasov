module

public import KineticRiesz.Frozen.LaneF.FixedLabelsLaw
public import KineticRiesz.Frozen.LaneF.EqPaths
public import KineticRiesz.Frozen.LaneF.CharPathOf
public import KineticRiesz.Frozen.Shared.InitCond
public import KineticRiesz.Impl.LaneE.CriterionSymm
public import KineticRiesz.Impl.LaneA.ThClassPathMeas
public import KineticRiesz.Impl.LaneH.Pinsker
public import KineticRiesz.Impl.LaneF.RestoreBasic
public import Mathlib.MeasureTheory.Measure.Portmanteau

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassPathMeas

variable {d N k : ℕ} {s T : ℝ}

abbrev Trace (d : ℕ) (T : ℝ) := C(Icc (0 : ℝ) T, Phase d)

theorem trace_meas (hs : 0 ≤ s) (T : ℝ) (i : Fin N) :
    Measurable (fun Z : Config d N => pathOf (odeField s 1) T Z i) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  exact (measurable_pi_apply i).comp
    (ContinuousMap.measurable_iff_eval.1 (measurable_particlePathC_ode hs T) t)

theorem trace_equiv (s T : ℝ) (Z : Config d N) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    pathOf (odeField s 1) T (Z ∘ σ) i = pathOf (odeField s 1) T Z (σ i) := by
  ext t : 1
  exact congrFun (particlePath_comp_perm (pairField_equivariant (1 / N) (rieszForce s)) T Z σ t) i

theorem char_meas {Φ : ℝ → Phase d → Phase d}
    (h : ContinuousOn (Function.uncurry Φ) (Icc 0 T ×ˢ univ)) :
    Measurable (charPathOf h) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  exact (h.comp_continuous (continuous_const.prodMk continuous_id)
    (fun z => ⟨t.property, mem_univ z⟩)).measurable

def loss (s : ℝ) (γ : Phase d → Trace d T) (Z : Config d N) (i : Fin N) : ℝ :=
  min 1 (dist (pathOf (odeField s 1) T Z i) (γ (Z i)))

def risk (s : ℝ) (γ : Phase d → Trace d T) (P : Measure (Config d N)) : ℝ :=
  ∫ Z, (N : ℝ)⁻¹ * ∑ i, loss s γ Z i ∂P

variable {γ : Phase d → Trace d T} {P : Measure (Config d N)}

theorem loss_nn (s : ℝ) (γ : Phase d → Trace d T) (Z : Config d N) (i : Fin N) :
    0 ≤ loss s γ Z i := le_min zero_le_one dist_nonneg

theorem loss_meas (hs : 0 ≤ s) (hγ : Measurable γ) (i : Fin N) :
    Measurable (fun Z : Config d N => loss s γ Z i) :=
  measurable_const.min ((trace_meas hs T i).dist (hγ.comp (measurable_pi_apply i)))

theorem loss_int [IsProbabilityMeasure P] (hs : 0 ≤ s) (hγ : Measurable γ) (i : Fin N) :
    Integrable (fun Z => loss s γ Z i) P :=
  (integrable_const (1 : ℝ)).mono' (loss_meas hs hγ i).aestronglyMeasurable
    (Eventually.of_forall fun Z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (loss_nn _ _ _ _)]
      exact min_le_left _ _)

theorem risk_nn (s : ℝ) (γ : Phase d → Trace d T) (P : Measure (Config d N)) :
    0 ≤ risk s γ P :=
  integral_nonneg fun Z => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => loss_nn _ _ _ _)


theorem loss_expect [IsProbabilityMeasure P] (hs : 0 ≤ s) (hγ : Measurable γ)
    (hsym : IsSymmetric P) (i : Fin N) :
    (∫ Z, loss s γ Z i ∂P) = risk s γ P := by
  have aux (j : Fin N) : (∫ Z, loss s γ Z j ∂P) = ∫ Z, loss s γ Z i ∂P := by
    let σ := Equiv.swap i j
    have hσ : Measurable (fun Z : Config d N => Z ∘ σ) := by fun_prop
    conv_rhs => rw [← hsym σ, integral_map hσ.aemeasurable (loss_meas hs hγ i).aestronglyMeasurable]
    simp [loss, trace_equiv, σ]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos i))
  rw [risk, integral_const_mul, integral_finsetSum _ (fun j _ => loss_int hs hγ j)]
  simp_rw [aux, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hN]

theorem risk_le_tail [IsProbabilityMeasure P] (hs : 0 ≤ s) (hγ : Measurable γ)
    (ε : ℝ) (hε : 0 < ε) (hN : 0 < N) :
    risk s γ P ≤ ε + P.real {Z | ENNReal.ofReal ε ≤ (N : ℝ≥0∞)⁻¹ * ∑ i,
          edist (pathOf (odeField s 1) T Z i) (γ (Z i))} := by
  let X := fun Z : Config d N => (N : ℝ)⁻¹ * ∑ i, loss s γ Z i
  have hX : Measurable X := measurable_const.mul
    (Finset.measurable_fun_sum _ (fun i _ => loss_meas hs hγ i))
  have hXi : Integrable X P :=
    (integrable_finsetSum _ (fun i _ => loss_int hs hγ i)).const_mul _
  let E := {Z | ε ≤ X Z}
  have hE : MeasurableSet E := measurableSet_le measurable_const hX
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hX1 (Z) : X Z ≤ 1 := by
    calc
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => min_le_left _ _) (by positivity)
      _ = 1 := by simp [inv_mul_cancel₀ hNp.ne']
  have hsub : E ⊆ {Z | ENNReal.ofReal ε ≤ (N : ℝ≥0∞)⁻¹ * ∑ i,
          edist (pathOf (odeField s 1) T Z i) (γ (Z i))} := by
    intro Z hZ
    refine (ENNReal.ofReal_le_ofReal (show ε ≤ X Z from hZ)).trans ?_
    dsimp [X]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hNp, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => loss_nn _ _ _ _)]
    refine mul_le_mul_right (Finset.sum_le_sum fun i _ => ?_) _
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  calc
    risk s γ P = ∫ Z, X Z ∂P := rfl
    _ = (∫ Z in E, X Z ∂P) + ∫ Z in Eᶜ, X Z ∂P := (integral_add_compl hE hXi).symm
    _ ≤ (∫ _Z in E, (1:ℝ) ∂P) + ∫ _Z in Eᶜ, ε ∂P :=
      add_le_add (setIntegral_mono hXi.integrableOn integrableOn_const hX1)
        (setIntegral_mono_on hXi.integrableOn integrableOn_const hE.compl
          fun z hz => (not_le.1 (show ¬ ε ≤ X z from hz)).le)
    _ ≤ _ := by
      simp only [setIntegral_const, smul_eq_mul, mul_one]
      rw [add_comm]
      exact add_le_add (mul_le_of_le_one_left hε.le measureReal_le_one) (measureReal_mono hsub)

theorem risk_of_tracking_prob (hs : 0 ≤ s) (hγ : Measurable γ)
    (Q : (n : ℕ) → Measure (Config d n)) [∀ n, IsProbabilityMeasure (Q n)]
    (h : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => Q n {Z | ε ≤ (n : ℝ≥0∞)⁻¹ * ∑ i,
          ⨆ t : Icc (0 : ℝ) T, edist (particlePath (odeField s 1) T Z t i) (γ (Z i) t)})
          atTop (𝓝 0)) :
    Tendsto (fun n => risk s γ (Q n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hε' := half_pos hε
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (h _ (ENNReal.ofReal_pos.2 hε'))
  rw [ENNReal.toReal_zero] at ht
  filter_upwards [ht.eventually_lt_const hε', eventually_gt_atTop 0] with n hn hn'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (risk_nn _ _ _)]
  refine (risk_le_tail (P := Q n) hs hγ _ hε' hn').trans_lt ?_
  simp_rw [ContinuousMap.edist_eq_iSup]
  exact (add_lt_add_right hn (ε/2)).trans_eq (add_halves ε)

