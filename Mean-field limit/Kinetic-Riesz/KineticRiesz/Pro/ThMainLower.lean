module

public import KineticRiesz.Pro.ThMainExch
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

omit [∀ N, IsProbabilityMeasure (P N)] in
theorem small_measure {F : (N : ℕ) → Config d N → ℝ}
    (hm : ∀ N, Measurable (F N))
    (h : Tendsto (fun N => ∫⁻ Z, ENNReal.ofReal |F N Z| ∂P N) atTop (𝓝 0))
    (hε : 0 < ε) :
    Tendsto (fun N => P N {Z | ε ≤ |F N Z|}) atTop (𝓝 0) := by
  have hε' := (ENNReal.ofReal_pos.mpr hε).ne'
  have ht := ENNReal.Tendsto.div_const h (Or.inr hε')
  rw [ENNReal.zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) fun N => ?_
  refine le_trans (measure_mono ?_) (meas_ge_le_lintegral_div (μ := P N)
    ((hm N).abs.ennreal_ofReal).aemeasurable hε' ENNReal.ofReal_ne_top)
  exact fun Z hZ => ENNReal.ofReal_le_ofReal hZ

theorem stat_meas {φ : Phase d → ℝ} {g : Phase d × Phase d → ℝ}
    (hφ : Measurable φ) (hg : Measurable g) :
    Measurable (stat (N:=N) φ g) :=
  (measurable_const.mul (Finset.measurable_sum _ fun i _ => hφ.comp (measurable_pi_apply i))).add
    (measurable_const.mul (Finset.measurable_sum _ fun p _ =>
      hg.comp ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2))))

theorem low_stat {φ : Phase d → ℝ} {g : Phase d × Phase d → ℝ}
    (hf : IsProbDensity f) (hi : InitCond f P) (hsym : ∀ n, IsSymmetric (P n))
    (hφ : Measurable φ) (hg : Measurable g) {A B : ℝ}
    (ha : ∀ z, |φ z| ≤ A) (hb : ∀ p, |g p| ≤ B) {E : ℝ}
    (hE : E < expectation f φ g) :
    Tendsto (fun N => P N {Z | stat φ g Z < E}) atTop (𝓝 0) := by
  have ht := small_measure (F := fun _ Z => stat φ g Z - expectation f φ g)
    (fun N => (stat_meas hφ hg).sub_const _) (stat_limit hf hi hsym hφ hg ha hb)
    (sub_pos.2 hE)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) fun N => measure_mono fun Z hZ => ?_
  exact (sub_le_sub_left (le_of_lt (show stat φ g Z < E from hZ)) _).trans
    (by rw [← neg_sub]; exact neg_le_abs _)


theorem kinetic_cap {u : Phase d → ℝ} (hu : IsProbDensity u)
    (hR : ∀ z, R < ‖z‖ → u z = 0) (hum : Measurable u) :
    ∫ z, min (‖z.2‖ ^ 2) (R ^ 2) ∂densMeas u = (kineticPart u).toReal := by
  have he : ∀ᵐ z ∂densMeas u, min (‖z.2‖ ^ 2) (R ^ 2) = ‖z.2‖ ^ 2 := by
    rw [densMeas, ae_withDensity_iff hum.ennreal_ofReal]
    refine ae_of_all _ fun z hz => min_eq_left (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_snd_le _).trans (le_of_not_gt fun h => hz ?_)) _)
    rw [hR z h]; simp
  rw [integral_congr_ae he, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => sq_nonneg _) (by fun_prop), restore_kinetic_eq hu]

theorem tr_low (hd : 2 ≤ d) (hs : 0 ≤ s)
    (hf : IsProbDensity f) (hi : InitCond f P) (hsym : ∀ n, IsSymmetric (P n))
    {ψ : Phase d → Phase d} (hψ : Measurable ψ) {u : Phase d → ℝ}
    (hu : IsProbDensity u) (hum : Measurable u) (hmap : (densMeas f).map ψ = densMeas u)
    (hfin : VlasovEnergyFinite s u)
    (hR : ∀ z, R < ‖z‖ → u z = 0) (hRL : 2*R ≤ L) (hL : 0 < L) (hε : 0 < ε) :
    ∃ r, 0 < r ∧ r ≤ L ∧
      Tendsto (fun N => P N {Z | trEnergy s r L (ψ ∘ Z) < vlasovEnergy s u - ε})
        atTop (𝓝 0) := by
  have := restore_densMeas_isProb hf
  have := restore_densMeas_isProb hu
  obtain ⟨r₀,hr₀,hpot⟩ := exists_potTr_close (by omega : 1 ≤ d) u hum hs
    (fun z hz => hR z (hz.trans_le (norm_fst_le z))) hRL hL hfin.2.1.ne hfin.2.2.ne hε
  let r := min r₀ L
  have hr : 0 < r := lt_min hr₀ hL
  have hrL : r ≤ L := min_le_right _ _
  let φ : Phase d → ℝ := fun z => min (‖z.2‖ ^ 2) (R ^ 2)
  let g := potTr (d:=d) s r L
  have hm : Measurable φ := by unfold φ; fun_prop
  have hg : Measurable g := measurable_potTr _ _ _
  have hmean : vlasovEnergy s u - ε < expectation f (φ ∘ ψ) (g ∘ Prod.map ψ ψ) := by
    simp only [expectation, Function.comp_apply]
    rw [← integral_map hψ.aemeasurable hm.aestronglyMeasurable,
      ← integral_map (hψ.prodMap hψ).aemeasurable hg.aestronglyMeasurable,
      ← Measure.map_prod_map _ _ hψ hψ, hmap]
    unfold φ g
    rw [kinetic_cap hu hR hum, vlasovEnergy]
    linarith [(abs_le.1 (hpot r hr (min_le_left _ _))).2]
  have ht := low_stat hf hi hsym (hm.comp hψ) (hg.comp (hψ.prodMap hψ))
    (A := R^2) (fun z => by
      rw [abs_of_nonneg (show 0 ≤ (φ ∘ ψ) z from le_min (sq_nonneg _) (sq_nonneg _))]
      exact min_le_right _ _)
    (fun p => abs_potTr_le hs hr hrL _) hmean
  refine ⟨r,hr,hrL,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) (fun N => measure_mono fun Z hZ => ?_)⟩
  refine lt_of_le_of_lt ?_ (show trEnergy s r L (ψ ∘ Z) < _ from hZ)
  exact add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => min_le_left _ _)
    (by positivity)) le_rfl

#print axioms tr_low

