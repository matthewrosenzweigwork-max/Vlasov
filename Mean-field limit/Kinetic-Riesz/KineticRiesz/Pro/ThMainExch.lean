module

public import KineticRiesz.Pro.ThMainTrunc
public import KineticRiesz.Pro.ThMainCompare
public import KineticRiesz.Pro.ThMainTrack
public import KineticRiesz.LaneG.FailureInteractE5b
public import KineticRiesz.LaneG.FailureSmoothN
public import KineticRiesz.Frozen.Shared.ContiguousTo
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

open KineticRiesz.Impl.LaneG.Failure
variable {r L R ε : ℝ} {Φ : ℝ → Phase d → Phase d}

variable {P : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (P N)]

def eta (f : Phase d → ℝ) (P : Measure (Config d N)) :=
  (KLerr f P 2 + KLerr f P 4).toReal

def rate (N : ℕ) (η M : ℝ) :=
  Real.sqrt (6 * M ^ 2 * Real.sqrt (2 * η) + 9 * (2 * M + 1) ^ 2 / N)

omit [∀ N, IsProbabilityMeasure (P N)] in
theorem eta_props (hi : InitCond f P) :
    Tendsto (fun N => eta f (P N)) atTop (𝓝 0) ∧
    ∀ᶠ N in atTop, ∃ hN : 4 ≤ N,
      klDiv (margLE 2 (le_trans (by decide) hN) (P N)) (prodLaw f 2) ≤ ENNReal.ofReal (eta f (P N)) ∧
      klDiv (margLE 4 hN (P N)) (prodLaw f 4) ≤ ENNReal.ofReal (eta f (P N)) := by
  have h := (KLerr_limit hi (k:=2) (by decide)).add (KLerr_limit hi (k:=4) (by decide))
  rw [zero_add] at h
  refine ⟨by simpa [eta,Function.comp_def] using
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h), ?_⟩
  filter_upwards [eventually_ge_atTop 4, h.eventually_lt_const ENNReal.zero_lt_top] with N hn ht
  refine ⟨hn, ?_⟩
  rw [eta, ENNReal.ofReal_toReal ht.ne]
  exact ⟨(le_iSup (fun h => klDiv (margLE 2 h (P N)) (prodLaw f 2)) (by omega)).trans
    le_self_add, (le_iSup (fun h => klDiv (margLE 4 h (P N)) (prodLaw f 4)) hn).trans le_add_self⟩

theorem rate_limit {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (M : ℝ) :
    Tendsto (fun N => rate N (η N) M) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => 9 * (2*M+1)^2 / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa [rate] using ((((hη.const_mul 2).sqrt.const_mul (6*M^2)).add h).sqrt)

def stat (φ : Phase d → ℝ) (g : Phase d × Phase d → ℝ) (Z : Config d N) :=
  (2 * (N:ℝ))⁻¹ * ∑ i, φ (Z i) +
  ((N:ℝ)^2)⁻¹ * ∑ p ∈ pairs N, g (Z p.1, Z p.2)

def expectation (f φ : Phase d → ℝ) (g : Phase d × Phase d → ℝ) :=
  (∫ z, φ z ∂(densMeas f))/2 + (∫ p, g p ∂((densMeas f).prod (densMeas f)))/2

theorem stat_limit (hf : IsProbDensity f) (hi : InitCond f P) (hsym : ∀ n, IsSymmetric (P n))
    {φ : Phase d → ℝ} {g : Phase d × Phase d → ℝ}
    (hφ : Measurable φ) (hg : Measurable g) {A B : ℝ}
    (ha : ∀ z, |φ z| ≤ A) (hb : ∀ p, |g p| ≤ B) :
    Tendsto (fun N => ∫⁻ Z, ENNReal.ofReal |stat φ g Z - expectation f φ g| ∂P N)
      atTop (𝓝 0) := by
  have := restore_densMeas_isProb hf
  obtain ⟨hη,ht⟩ := eta_props hi
  have hA : Tendsto (fun N : ℕ => A / (2 * N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hh := ENNReal.tendsto_ofReal (((rate_limit hη A).add hA).add (rate_limit hη B))
  simp only [zero_add,ENNReal.ofReal_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [ht] with N hN
  obtain ⟨hn,h2,h4⟩ := hN
  have h1 := integral_abs_mean_exch_le_of_klDiv hn (hsym N) f hφ ha
    (show 0 ≤ eta f (P N) from ENNReal.toReal_nonneg) h2 h4
  have h2 := integral_abs_pairSum_exch_le_of_klDiv hn (hsym N) f hg hb
    (show 0 ≤ eta f (P N) from ENNReal.toReal_nonneg) h2 h4
  let U := fun Z : Config d N => (2 * (N:ℝ))⁻¹ * ∑ i, φ (Z i) - (∫ z, φ z ∂(densMeas f))/2
  let V := fun Z : Config d N => ((N:ℝ)^2)⁻¹ * ∑ p ∈ pairs N, g (Z p.1, Z p.2) -
    (∫ p, g p ∂((densMeas f).prod (densMeas f)))/2
  have hU : Integrable U (P N) := ((integrable_finsetSum _ fun i _ =>
    Integrable.of_bound (hφ.comp (measurable_pi_apply i)).aestronglyMeasurable A
      (ae_of_all _ fun Z => by rw [Real.norm_eq_abs]; exact ha _)).const_mul _).sub (integrable_const _)
  have hV : Integrable V (P N) := ((integrable_finsetSum _ fun p _ =>
    Integrable.of_bound (hg.comp ((measurable_pi_apply p.1).prodMk
      (measurable_pi_apply p.2))).aestronglyMeasurable B
      (ae_of_all _ fun Z => by rw [Real.norm_eq_abs]; exact hb _)).const_mul _).sub (integrable_const _)
  have he (Z : Config d N) : stat φ g Z - expectation f φ g = U Z + V Z := by
    simp only [U,V,stat,expectation]; ring
  simp_rw [he]
  erw [← ofReal_integral_eq_lintegral_ofReal (hU.add hV).abs
    (ae_of_all _ fun _ => abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (integral_mono (hU.add hV).abs (hU.abs.add hV.abs) (fun Z => abs_add_le _ _)).trans ?_
  erw [integral_add hU.abs hV.abs]
  exact add_le_add h1 h2

#print axioms stat_limit

