module
public import KineticRiesz.Impl.LaneH.SlowUltra.GavgStage
public import KineticRiesz.Impl.LaneD.X7gLag
public import KineticRiesz.Impl.LaneH.GavgMeanFin
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneH KineticRiesz.Impl.LaneH
open scoped ENNReal ContDiff
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem energy_eq_phase_integrals {s : ℝ} (hs : 0 < s) {g : Phase d → ℝ}
    (hg : Measurable g) (hn : ∀ z, 0 ≤ g z) :
    2 * vlasovEnergy s g = (∫ z, ‖z.2‖^2 * g z) +
      ∫ q : Phase d × Phase d, rieszPotential s (q.1.1-q.2.1) * (g q.1*g q.2) := by
  have hk : (kineticPart g).toReal = ∫ z, ‖z.2‖^2 * g z := by
    unfold kineticPart
    symm
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => mul_nonneg (sq_nonneg _) (hn z))
      (((measurable_snd.norm.pow_const _).mul hg).aestronglyMeasurable)
  have hi : (interactionPos s g).toReal = ∫ q : Phase d × Phase d,
      rieszPotential s (q.1.1-q.2.1) * (g q.1*g q.2) := by
    rw [KineticRiesz.Impl.LaneD.X7g.interactionPos_eq_phase s hg]
    have hF (q : Phase d × Phase d) := rieszPotential_nonneg_of_pos hs (q.1.1 - q.2.1)
    have hm : Measurable (fun q : Phase d × Phase d => rieszPotential s (q.1.1-q.2.1) * (g q.1*g q.2)) :=
      ((KineticRiesz.Impl.LaneD.X7g.measurable_rieszPotential s).comp
        ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))).mul
            ((hg.comp measurable_fst).mul (hg.comp measurable_snd))
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q =>
      mul_nonneg (hF q) (mul_nonneg (hn q.1) (hn q.2))) hm.aestronglyMeasurable]
    congr 1
    apply lintegral_congr
    intro q
    rw [ENNReal.ofReal_mul (hF q), ENNReal.ofReal_mul (hn q.1),mul_assoc]
  rw [vlasovEnergy,interactionNeg_eq_zero hs,ENNReal.toReal_zero,sub_zero,hk,hi]
  ring

theorem positive_vlasovEnergy_nonneg {s : ℝ} (hs : 0 < s) (g : Phase d → ℝ) :
    0 ≤ vlasovEnergy s g := by
  rw [vlasovEnergy,interactionNeg_eq_zero hs,ENNReal.toReal_zero,sub_zero]
  positivity

abbrev fairBool := ProbabilityTheory.uniformOn (univ : Set Bool)

theorem integral_fairBool_pair (π : Measure Ω) [SFinite π] {F : Ω × Bool → ℝ}
    (hF : Integrable F (π.prod fairBool)) :
    (∫ w, F w ∂(π.prod fairBool)) = ∫ w, (F (w,false) + F (w,true))/2 ∂π := by
  have hb (b : Bool) : fairBool {b} = 2⁻¹ := by
    rw [fairBool,ProbabilityTheory.uniformOn_univ,Measure.count_singleton,Fintype.card_bool]
    norm_num
  rw [integral_prod _ hF]
  apply integral_congr_ae
  filter_upwards [hF.prod_right_ae] with w hw
  rw [integral_fintype hw]
  simp only [measureReal_def,hb,ENNReal.toReal_inv,ENNReal.toReal_ofNat, smul_eq_mul,
    Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  ring

theorem CompactStage.averaged_leftEnergy {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (t : CompactStage hd s f G₀ k ε) (hε : 0 ≤ ε) :
    Integrable (fun w => vlasovEnergy s (t.sol w (-t.h))) t.π ∧
    (∫ w, vlasovEnergy s (t.sol w (-t.h)) ∂t.π) ≤ vlasovEnergy s f + 2*ε := by
  have := t.hπ
  let A : PacketParams d t.L × Bool → ℝ := fun w => vlasovEnergy s (gBr hd t.sol t.h w) - vlasovEnergy s f
  have hA : Measurable A := t.hEM.sub measurable_const
  have hm : Measurable (fun w => ENNReal.ofReal |A w|) := hA.abs.ennreal_ofReal
  have h := t.hE
  change (∫⁻ w, ‖A w‖ₑ ∂(t.π.prod fairBool)) ≤ _ at h
  simp_rw [Real.enorm_eq_ofReal_abs, lintegral_prod_uniformBool t.π hm] at h
  let e : PacketParams d t.L → ℝ := fun w => A (w,false)
  have hopen : (∫⁻ w, ENNReal.ofReal |e w| ∂t.π) ≤ ENNReal.ofReal (2*ε) := by
    calc
      _ ≤ (2 : ℝ≥0∞) * (2⁻¹ * ((∫⁻ w, ENNReal.ofReal |A (w,true)| ∂t.π) +
          ∫⁻ w, ENNReal.ofReal |A (w,false)| ∂t.π)) := by
        rw [← mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
        exact le_add_left (by rfl : (∫⁻ w, ENNReal.ofReal |e w| ∂t.π) ≤
          ∫⁻ w, ENNReal.ofReal |e w| ∂t.π)
      _ ≤ (2 : ℝ≥0∞) * ENNReal.ofReal ε := by gcongr
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  have hem : Measurable e := hA.comp (measurable_id.prodMk measurable_const)
  have hei : Integrable e t.π := by
    refine ⟨hem.aestronglyMeasurable,?_⟩
    simpa only [hasFiniteIntegral_iff_enorm,Real.enorm_eq_ofReal_abs] using hopen.trans_lt ENNReal.ofReal_lt_top
  have heq : (fun w => vlasovEnergy s (t.sol w (-t.h))) = fun w => e w + vlasovEnergy s f := by
    funext w
    simp [e,A,gBr]
  refine ⟨heq ▸ hei.add (integrable_const _),?_⟩
  have he' : ∫ w, e w ∂t.π ≤ 2*ε := by
    calc
      _ ≤ ∫ w, |e w| ∂t.π :=
        integral_mono hei hei.abs (fun w => le_abs_self _)
      _ = (∫⁻ w, ENNReal.ofReal |e w| ∂t.π).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) hei.abs.aestronglyMeasurable
      _ ≤ 2*ε := by
        rw [← ENNReal.toReal_ofReal (show 0 ≤ 2*ε by positivity)]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hopen
  rw [heq,integral_add hei (integrable_const _),integral_const,probReal_univ,one_smul]
  linarith
end KineticRiesz.Impl.LaneH.SlowUltra
