module

public import KineticRiesz.Pro.ThMainZeroGrid
public import KineticRiesz.Pro.ThMainReduction
public import KineticRiesz.Impl.LaneA.LemEstCloseQ0
public import KineticRiesz.Pro.ClassSurvivalClose
public import KineticRiesz.Impl.LaneE.CriterionC4
public import KineticRiesz.Pro.ClassSurvival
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

open KineticRiesz.Impl.LaneA KineticRiesz.Pro.Class
open KineticRiesz.Impl.LaneA.ThClassPathMeas KineticRiesz.Impl.LaneE.Criterion
variable {β η lam A A' A'' R θ : ℝ} {nG m : ℕ → ℕ}
    {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
    {Ξ : (N : ℕ) → Measure (DataSp d q (nG N) (side N))}
    {Φ : ℝ → Phase d → Phase d}

open KineticRiesz.Impl.LaneA.ThClass
variable {c Tst : ℝ} {h : Phase d → ℝ} {ζ : Pos d → ℝ}

theorem block_rate {p : ℝ} (hp : 0 ≤ p) (hp1 : p < 1) (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun N : ℕ => (N:ℝ≥0∞)^p * ENNReal.ofReal (((N/k:ℕ):ℝ)⁻¹/r^2)) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hp1)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (2*k/r^2:ℝ)
  rw [mul_zero] at h
  have ht := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop k] with N hN
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast hk.trans hN
  have hL' : 0 < N/k := Nat.div_pos hN hk
  have hL : 0 < ((N/k:ℕ):ℝ) := by exact_mod_cast hL'
  have he : N ≤ 2*k*(N/k) := by
    have hmod := Nat.mod_lt N hk
    have hmul := Nat.le_mul_of_pos_right k hL'
    have := Nat.mod_add_div N k
    nlinarith
  have h' : (N:ℝ) ≤ 2*k*((N/k:ℕ):ℝ) := by exact_mod_cast he

  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hp,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  change (N:ℝ)^p * (((N/k:ℕ):ℝ)⁻¹/r^2) ≤ (2*k/r^2:ℝ) * (N:ℝ)^(-(1-p))
  rw [neg_sub,Real.rpow_sub hN0,Real.rpow_one]
  field_simp
  nlinarith

theorem tv_of_law (hs : 0 ≤ s) (hf : IsProbDensity f) (hΦ : IsRieszCharSol s f T Φ)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p < 1) {r : ℕ → ℝ≥0∞} (hr : Tendsto r atTop (𝓝 0))
    (hdom : ∀ᶠ N in atTop, ∀ t : Icc (0:ℝ) T, ∀ U, MeasurableSet U →
      lawAt (odeField s 1) T (prodLaw f N) t U ≤ r N + (N:ℝ≥0∞)^p *
        (Measure.pi (fun _ : Fin N => pushDensity f Φ t)) U) :
    TVFixed (fun N => N) (fun _ => odeField s 1) T (prodLaw f) (fun t => pushDensity f Φ t) := by
  intro k hk ε hε
  obtain ⟨ε₀, hε₀, hε₀ε⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ENNReal.ofReal (4 * ε₀) < ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1, one_pos, htop ▸ ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      refine ⟨ε.toReal / 8, by positivity, ?_⟩
      rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) htop]
      linarith
  have h' := hr.add (block_rate hp hp1 hk hε₀)
  rw [zero_add] at h'
  have := restore_densMeas_isProb hf
  filter_upwards [hdom,h'.eventually_lt_const (ENNReal.ofReal_pos.mpr hε₀)] with N hn he hkN t
  have hm : Measurable (fun Z : Config d N => particlePath (odeField s 1) T Z t) :=
    ContinuousMap.measurable_iff_eval.1 (measurable_particlePathC_ode hs T) t
  have : IsProbabilityMeasure (prodLaw f N) := by unfold prodLaw; infer_instance
  have : IsProbabilityMeasure (lawAt (odeField s 1) T (prodLaw f N) t) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have := push_prob hf hΦ.flow_continuous t
  have hs' : IsSymmetric (lawAt (odeField s 1) T (prodLaw f N) t) :=
    lawAt_isSymmetric (pairField_equivariant (1/N) (rieszForce s)) T (prod_symm _ hf) t hm.aemeasurable
  obtain ⟨U,hU,h1,h2⟩ := etvDist_margLE_le_of_block hkN (Nat.div_pos hkN hk) hs'
    (pushDensity f Φ t) hε₀
  have hu : lawAt (odeField s 1) T (prodLaw f N) t U ≤ ENNReal.ofReal ε₀ :=
    (hn t U hU).trans ((add_le_add le_rfl (mul_le_mul_right h2 _)).trans he.le)
  refine h1.trans ((mul_le_mul_right (add_le_add le_rfl hu) _).trans ?_)
  refine le_trans (le_of_eq ?_) hε₀ε.le
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num
  ring

#print axioms tv_of_law
