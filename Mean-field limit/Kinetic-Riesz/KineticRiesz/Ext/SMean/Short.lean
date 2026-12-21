module
public import KineticRiesz.Ext.SMean.ShortBound
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.SF
open KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz.Impl.LaneB.LemStats

theorem drift_l1 {d : ℕ} {ρ : Phase d → ℝ} (hρ : IsProbDensity ρ)
    {L : Pos d → Pos d} (hL : Measurable L)
    {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ x : Pos d, ∫⁻ y, ‖L (x-y.1)‖ₑ ∂densMeas ρ ≤ ENNReal.ofReal R)
    (N : ℕ) (hN : 2 ≤ N) (i : Fin N) :
    eLpNorm (fun Z : Config d N => (Real.sqrt N / (N-1:ℝ)) •
      ∑ j ∈ Finset.univ.erase i, drift L ρ (Z i) (Z j)) 1 (prodLaw ρ N) ≤
      ENNReal.ofReal (Real.sqrt N * (R + R)) := by
  let μ := densMeas ρ
  have : IsProbabilityMeasure μ := Fluct.CenterVel.prob hρ
  let B (x y : Phase d) := L (x.1-y.1)
  let m (x : Phase d) := ∫ y, B x y ∂μ
  have hm : Measurable (Function.uncurry B) :=
    hL.comp ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
  have he : drift L ρ = fun x y => B x y - m x := by
    funext x y
    unfold m
    rw [integral_dens hρ]
    rfl
  have hd : Measurable (Function.uncurry (drift L ρ)) := by
    rw [he]
    exact hm.sub (hm.stronglyMeasurable.integral_prod_right.measurable.comp measurable_fst)
  have hd' : eLpNorm (Function.uncurry (drift L ρ)) 1 (μ.prod μ) ≤ ENNReal.ofReal (R+R) := by
    rw [eLpNorm_one_eq_lintegral_enorm hd.aestronglyMeasurable,
      lintegral_prod _ hd.enorm.aemeasurable,he]
    refine le_trans (b := ∫⁻ _x, ENNReal.ofReal (R+R) ∂μ) (lintegral_mono fun x => ?_)
      (by simp)
    refine (lintegral_mono fun y => show ‖B x y - m x‖ₑ ≤ ‖B x y‖ₑ + ‖m x‖ₑ from enorm_sub_le).trans ?_
    rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one,
        ENNReal.ofReal_add hR hR]
    exact add_le_add (hb x.1) ((enorm_integral_le_lintegral_enorm (B x)).trans (hb x.1))
  let Y (j : Fin N) (Z : Config d N) := drift L ρ (Z i) (Z j)
  let c : ℝ := Real.sqrt N / (N-1:ℝ)
  have hc : 0 < (N:ℝ)-1 := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hY (j : Fin N) (hj : j ∈ Finset.univ.erase i) :
      eLpNorm (Y j) 1 (prodLaw ρ N) ≤ ENNReal.ofReal (R+R) := by
    have hp := measurePreserving_pair μ (Finset.mem_erase.mp hj).1.symm
    exact (eLpNorm_comp_measurePreserving hd.aestronglyMeasurable hp).trans_le hd'
  have heq : (fun Z : Config d N => (Real.sqrt N / (N-1:ℝ)) •
      ∑ j ∈ Finset.univ.erase i, drift L ρ (Z i) (Z j)) =
      c • ∑ j ∈ Finset.univ.erase i, Y j := by
    funext Z
    simp only [Y,c,Finset.sum_apply,Pi.smul_apply]
  rw [heq,eLpNorm_const_smul]
  refine (mul_le_mul_right ((eLpNorm_sum_le le_rfl).trans (Finset.sum_le_sum hY)) _).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin,Real.enorm_eq_ofReal (show 0 ≤ c by unfold c; positivity),
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul
      (show 0 ≤ c by unfold c; positivity),Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]
  unfold c
  rw [← mul_assoc,div_mul_cancel₀ _ hc.ne']
theorem short_pair {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {α : ℝ}
    (hα : 1+s ≤ α) (hαx : α < ((d:ℝ)+1)/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ t : Icc (0:ℝ) T, ∀ N : ℕ, 2 ≤ N → ∀ i : Fin N,
      eLpNorm (fun Z : Config d N => (Real.sqrt N / (N-1:ℝ)) •
        ∑ j ∈ Finset.univ.erase i, drift (short K χ n) (f t) (Z i) (Z j)) 1 (prodLaw (f t) N)
        ≤ ENNReal.ofReal (C * Real.sqrt N * ((1/2:ℝ)^n)^((d:ℝ)-α)) := by
  obtain ⟨C,hC,hb⟩ := short_bound hd hs hKb hw hsol hχ hα hαx
  refine ⟨2*C,by positivity,fun n t N hN i => ?_⟩
  have hpr := Impl.LaneC.ShiftsAux.isProbabilityMeasure_densAt hf hsol t.2
  have hρ := Impl.LaneE.Criterion.isProbDensity_of_continuous
    (hsol.regular _ t.2).1.continuous (hsol.nonneg _ t.2) hpr
  have hkm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hm : Measurable (short K χ n) := by
    have hcm := hχ.1.continuous.measurable
    unfold short
    fun_prop
  refine (drift_l1 hρ hm (R := C*((1/2:ℝ)^n)^((d:ℝ)-α)) (by positivity)
    (hb n t t.2) N hN i).trans_eq ?_
  congr 1
  ring
#print axioms short_pair
end KineticRiesz.Pro.Tagged
