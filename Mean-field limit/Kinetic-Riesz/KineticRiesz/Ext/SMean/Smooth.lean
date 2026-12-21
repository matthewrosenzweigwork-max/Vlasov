module
public import KineticRiesz.Ext.SMean.TagPair
public import KineticRiesz.Frozen.LaneE.IsSmoothTruncation
public import KineticRiesz.Ext.KRTight.OnePair
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.SF
open KineticRiesz.Impl.LaneC.LemPairAux

variable {d : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {ρ : Phase d → ℝ}
  {Kl : ℕ → Pos d → Pos d}

def truncated (K : Pos d → Pos d) (χ : Pos d → ℝ) (n : ℕ) (y : Pos d) :=
  (1 - χ ((2:ℝ)^n • y)) • K y

theorem smooth_pair (hρ : IsProbDensity ρ) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hχ : IsRadialCutoff χ) (hKl : IsSmoothTruncation K χ Kl) (n N : ℕ)
    (hN : 2 ≤ N) (i : Fin N) :
    eLpNorm (fun Z : Config d N => (Real.sqrt N / (N-1:ℝ)) •
      ∑ j ∈ Finset.univ.erase i, (drift (truncated K χ n) ρ (Z i) (Z j) -
        drift (Kl n) ρ (Z i) (Z j))) 2 (prodLaw ρ N) ≤ ENNReal.ofReal (4 * (1/2:ℝ)^n) := by
  let μ := densMeas ρ
  have : IsProbabilityMeasure μ := Fluct.CenterVel.prob hρ
  let ε := (1/2:ℝ)^n
  have hε : 0 ≤ ε := by unfold ε; positivity
  let L := truncated K χ n
  let B (x y : Phase d) := L (x.1-y.1) - Kl n (x.1-y.1)
  have hkm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hLm : Measurable L := by
    have hcm := hχ.1.continuous.measurable
    unfold L truncated
    fun_prop
  have hnm := (hKl n).1.continuous.measurable
  have hbm : Measurable (Function.uncurry B) :=
    (hLm.sub hnm).comp ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
  have hbb (x y : Phase d) : ‖B x y‖ ≤ ε := by
    unfold B
    rw [norm_sub_rev]
    exact (hKl n).2.2 _
  have hi (x : Phase d) : Integrable (fun y => ρ y • B x y) :=
    hρ.2.1.smul_bdd ε (hbm.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ (hbb x))
  have hcent (x y : Phase d) : drift (truncated K χ n) ρ x y - drift (Kl n) ρ x y =
      centerSecond ρ B x y := by
    obtain ⟨M,hM⟩ := (hKl n).2.1 0
    simp only [norm_iteratedFDeriv_zero] at hM
    have hn : Integrable (fun p : Phase d => ρ p • Kl n (x.1 - p.1)) :=
      hρ.2.1.smul_bdd M (hnm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
        (ae_of_all _ fun p => hM _)
    have hl : Integrable (fun p : Phase d => ρ p • L (x.1 - p.1)) := by
      convert (hi x).add hn using 1
      ext p
      simp [B,smul_sub]
    unfold drift vlasovForce centerSecond B
    simp only [smul_sub,integral_sub hl hn]
    unfold L
    abel
  let b := centerSecond ρ B
  have he : b = fun x y => B x y - ∫ z, B x z ∂μ := by
    funext x y
    rw [integral_dens hρ]
    rfl
  have hm : Measurable (Function.uncurry b) := by
    rw [he]
    exact hbm.sub (hbm.stronglyMeasurable.integral_prod_right.measurable.comp measurable_fst)
  have hbd : eLpNorm (Function.uncurry b) 2 (μ.prod μ) ≤ ENNReal.ofReal (ε + ε) := by
    have h : ∀ᵐ p : Phase d × Phase d ∂μ.prod μ, ‖Function.uncurry b p‖ ≤ ε + ε := by
      rw [he]
      exact ae_of_all _ fun p => (norm_sub_le _ _).trans (add_le_add (hbb _ _)
        (by simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ (hbb p.1))))
    simpa using eLpNorm_le_of_ae_bound (p := 2) hm.aestronglyMeasurable h
  simp_rw [hcent]
  refine (onePair_l2 hρ N hN i b hm.aestronglyMeasurable
    (ae_of_all _ (center_zero hρ B hi))).trans ((mul_le_mul_right hbd _).trans (le_of_eq ?_))
  rw [show 4 * (1/2:ℝ)^n = 2 * (ε + ε) by unfold ε; ring,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

theorem smooth_pair_l1 (hρ : IsProbDensity ρ) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hχ : IsRadialCutoff χ) (hKl : IsSmoothTruncation K χ Kl) (n N : ℕ)
    (hN : 2 ≤ N) (i : Fin N) :
    eLpNorm (fun Z : Config d N => (Real.sqrt N / (N-1:ℝ)) •
      ∑ j ∈ Finset.univ.erase i, (drift (truncated K χ n) ρ (Z i) (Z j) -
        drift (Kl n) ρ (Z i) (Z j))) 1 (prodLaw ρ N) ≤ ENNReal.ofReal (4 * (1/2:ℝ)^n) := by
  have : IsProbabilityMeasure (densMeas ρ) := Fluct.CenterVel.prob hρ
  have : IsProbabilityMeasure (prodLaw ρ N) := by unfold prodLaw; infer_instance
  exact (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans (smooth_pair hρ hK2 hχ hKl n N hN i)
#print axioms smooth_pair_l1
end KineticRiesz.Pro.Tagged
