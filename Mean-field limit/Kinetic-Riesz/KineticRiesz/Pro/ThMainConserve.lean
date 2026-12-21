module

public import KineticRiesz.Pro.ThMainUpgrade
public import KineticRiesz.Impl.LaneD.X7gLag
public import KineticRiesz.Impl.LaneD.X7gEnergy
public import KineticRiesz.Pro.ThMainUpper
public import KineticRiesz.Pro.ThMainWeighted
public import KineticRiesz.Pro.ThMainPush
public import KineticRiesz.Pro.ThMainPosition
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

open KineticRiesz.Impl.LaneD.X7g KineticRiesz.LaneG
open KineticRiesz.Impl.LaneE.X5b
variable {u : ℝ → Phase d → ℝ}

theorem lag_energy (hs : 0 < s) (hsd : s+1 < d)
    (hfc : Continuous f) (hf0 : ∀ z, 0 ≤ f z)
    (hT : 0 < T) (hu : IsSmoothRieszSol s 1 f 0 T u) (hΦ : IsSmoothCharFlow s 1 u 0 T Φ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    2 * vlasovEnergy s (u t) =
      (∫ z, ‖(Φ t z).2‖ ^ 2 * f z) +
        ∫ p : Phase d × Phase d, rieszPotential s ((Φ t p.1).1 - (Φ t p.2).1) * (f p.1 * f p.2) := by
  have hr : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := .inl ⟨hs, by linarith⟩
  obtain ⟨Y, -, -, -, -, -, hΦY, hmp⟩ := Impl.LaneH.charFlow_eq_flow_mp hr hT le_rfl hT.le hu hΦ
  have hm : Measurable (Φ t) := by rw [funext (hΦY t ht)]; exact (hmp t).measurable
  have hm' : Measurable (rieszPotential (d:=d) s) := Impl.LaneD.X7g.measurable_rieszPotential s
  have hneg : interactionNeg s (u t) = 0 := by
    unfold interactionNeg
    simp only [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (rieszPotential_nonneg_of_pos hs _)),
      zero_mul,lintegral_zero]
  have hkin : (kineticPart (u t)).toReal = ∫ z, ‖(Φ t z).2‖ ^ 2 * f z := by
    rw [kineticPart_eq_lagrange hr hT hu hΦ ht, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (fun z => mul_nonneg (sq_nonneg _) (hf0 z)))
      (((hm.snd.norm.pow_const _).mul hfc.measurable).aestronglyMeasurable)]
  have hpot : (interactionPos s (u t)).toReal =
      ∫ p : Phase d × Phase d, rieszPotential s ((Φ t p.1).1 - (Φ t p.2).1) * (f p.1 * f p.2) := by
    have hpm : Measurable fun p : Phase d × Phase d =>
        rieszPotential s ((Φ t p.1).1 - (Φ t p.2).1) * (f p.1 * f p.2) :=
      (hm'.comp ((hm.comp measurable_fst).fst.sub (hm.comp measurable_snd).fst)).mul
        ((hfc.measurable.comp measurable_fst).mul (hfc.measurable.comp measurable_snd))
    rw [interactionPos_eq_lagrange hr hT hu hΦ ht, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (fun p : Phase d × Phase d => mul_nonneg (rieszPotential_nonneg_of_pos hs ((Φ t p.1).1 - (Φ t p.2).1)) (mul_nonneg (hf0 p.1) (hf0 p.2))))
      hpm.aestronglyMeasurable]
    exact congrArg ENNReal.toReal (lintegral_congr (fun p => by
      rw [ENNReal.ofReal_mul (rieszPotential_nonneg_of_pos hs _), ENNReal.ofReal_mul (hf0 p.1),mul_assoc]))
  rw [vlasovEnergy,hneg,ENNReal.toReal_zero,hkin,hpot]
  ring

#print axioms lag_energy


theorem smooth_energy (hs : 0 < s) (hsd : s+1 < d)
    (hfc : Continuous f) (hfs : HasCompactSupport f) (hf0 : ∀ z, 0 ≤ f z)
    (hT : 0 < T) (hu : IsSmoothRieszSol s 1 f 0 T u) (hΦ : IsSmoothCharFlow s 1 u 0 T Φ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    vlasovEnergy s f = vlasovEnergy s (u t) := by
  have h0 := lag_energy hs hsd hfc hf0 hT hu hΦ (show 0 ∈ Icc (0:ℝ) T from ⟨le_rfl,hT.le⟩)
  have hu' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f 0 T u := hu
  have hΦ' : IsSmoothCharFlowExt s 1 (fun _ _ => 0) u 0 T Φ := hΦ
  simp only [hu'.initial,hΦ'.1] at h0
  have he := energy_conservation hs hsd hT hu hΦ hfs ht
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (h0.trans
    (he.symm.trans (lag_energy hs hsd hfc hf0 hT hu hΦ ht).symm))

theorem bump_energy (hd : 2 ≤ d) (hs0 : 0 < s) (hs : s < (d:ℝ) - 1)
    (hb : BumpForm q hq f) (hT : 0 < T) (hΦ : IsRieszCharSol s f T Φ)
    (t : Icc (0:ℝ) T) :
    ∃ u, Continuous u ∧ (∀ z, 0 ≤ u z) ∧
      pushDensity f Φ t = densMeas u ∧ vlasovEnergy s f = vlasovEnergy s u := by
  obtain ⟨hf,hfc,hfs⟩ := bump_props hb
  obtain ⟨c,h,hb⟩ := hb
  have hb' : BumpWith q hq c h f := hb
  have hL := Impl.LaneA.LemEst.ofReal_lt_smoothLifespanFwd hd hs0.le hs hb' hΦ
  obtain ⟨b, hb⟩ := lt_iSup_iff.1 hL
  obtain ⟨⟨u,hu⟩,hb'₀⟩ := lt_iSup_iff.1 hb
  have hTb : T < (b : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal] at hb'₀
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hT.le).1 hb'₀
  have hb0 := hT.trans hTb
  have hs1 : s+1 < d := by linarith
  obtain ⟨Ψ,hΨ⟩ := exists_charFlow (lemRange_of hs0.le hs1) hb0 hu
  have hΨr := isRieszCharSol_of_smooth hs0.le hs1 hf.1 hfs hb0 hu hΨ
  have he := LaneA.rieszCharSol_eqOn_of_bump hd hs0.le hs hb' hΦ
    (LaneA.rieszCharSol_mono hΨr hTb.le)
  obtain ⟨w,hw,-⟩ := exists_wt d
  have hsol := weighted_of_smooth hd hs0.le hs1 hw hf.1 hfs hb0 hu hΨ
  have ht : (t:ℝ) ∈ Icc 0 (b:ℝ) := ⟨t.2.1,t.2.2.trans hTb.le⟩
  refine ⟨u t,(hsol.regular t ht).1.continuous,hsol.nonneg t ht,?_,
    smooth_energy hs0 hs1 hfc.continuous hfs hf.1 hb0 hu hΨ ht⟩
  rw [pushDensity,he t t.2]
  exact hsol.pushforward t ht

#print axioms bump_energy

