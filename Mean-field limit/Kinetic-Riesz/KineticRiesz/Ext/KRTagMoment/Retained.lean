module
public import KineticRiesz.Ext.KRTagMoment.Cost
public import KineticRiesz.Ext.KRTag.ImpulseCont
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct
open KineticRiesz.Impl.LaneE.Criterion

lemma norm_one {D X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [NormedAddCommGroup D] (F : X → D) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (fun x => ‖F x‖) 1 μ ≤ eLpNorm F q μ := by
  refine le_trans ?_ (eLpNorm_le_eLpNorm_of_exponent_le hq)
  by_cases h : eLpNorm F 1 μ = ⊤
  · rw [h]; exact le_top
  have hi : MemLp F 1 μ := lt_top_iff_ne_top.mpr h
  exact (eLpNorm_norm F hi.aestronglyMeasurable).le

lemma fee_rate {d N : ℕ} {K : Pos d → Pos d} {ρ : Phase d → ℝ}
    {a b : Phase d → Phase d → Pos d}
    (hρ : IsProbDensity ρ) (i : Fin N) {L : ℝ} {h r x : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) (hr : 0 ≤ r) (hx : r ≤ x)
    (hAB : eLpNorm (averaged i b) 2 (prodLaw ρ N) +
      ENNReal.ofReal h * eLpNorm (averaged i a) 2 (prodLaw ρ N) ≤ ENNReal.ofReal (L*(h*r)))
    {C : ℝ≥0∞} (hE : eLpNorm (tagDerivative K ρ b i) 1 (prodLaw ρ N) ≤ C * ENNReal.ofReal x) :
    eLpNorm (fee K ρ b a i) 1 (prodLaw ρ N) ≤ (2 * ENNReal.ofReal L + C) * ENNReal.ofReal x := by
  have : IsProbabilityMeasure (densMeas ρ) := Pro.Fluct.CenterVel.prob hρ
  have : IsProbabilityMeasure (prodLaw ρ N) := by unfold prodLaw; infer_instance
  rw [add_mul,two_mul,add_mul]
  change eLpNorm (((fun Z => ‖averaged i b Z‖) + (fun Z => ‖averaged i a Z‖)) +
    (fun Z => ‖tagDerivative K ρ b i Z‖)) 1 _ ≤ _
  refine (eLpNorm_add_le le_rfl).trans (add_le_add ((eLpNorm_add_le le_rfl).trans
    (add_le_add ((norm_one _ one_le_two).trans ?_) ((norm_one _ one_le_two).trans ?_)))
    ((norm_one _ le_rfl).trans hE))
  · exact (le_self_add.trans hAB).trans (ofReal_rate L (by positivity)
      ((mul_le_of_le_one_left hr hh1).trans hx))
  · apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hh).ne' ENNReal.ofReal_ne_top).mp
    refine (le_add_self.trans hAB).trans ?_
    rw [mul_left_comm L h r, ENNReal.ofReal_mul hh.le]
    exact mul_le_mul_right (ofReal_rate L hr hx) _

theorem retained_cost {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ)
    {α β ε p γ : ℝ} (hp : TaggedPowers d s α β ε p γ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ lo hi : ℕ, (1/2:ℝ)^lo ≤ r₀ → ∀ t : Icc (0:ℝ) T, ∀ N : ℕ, 2 ≤ N →
        (∀ j ∈ Finset.Ico lo hi, (N:ℝ)^(-((1+ε)/(2*(d-α)))) ≤ (1/2:ℝ)^j) →
        ∀ i : Fin N, eLpNorm (cost K χ f Zf β lo hi i t) 1 (prodLaw (f t) N) ≤
          C * ENNReal.ofReal (∑ j ∈ Finset.Ico lo hi,
            (((1/2:ℝ)^j)^(((d:ℝ)+1)/2-α-β/2) + (N:ℝ)^(-γ))) := by
  obtain ⟨r₁,hr₁,C,hC,hE⟩ := tag_error hd hK2 hs hKb hr hw hf hT hsol hZ hχ hp
  obtain ⟨r₂,hr₂,L,hP⟩ := tag_pair hd hK2 hs hKb hr hw hf hT hsol hZ hχ
    hp.hs hp.hα hp.hβ hp.hβ' one_pos
  simp only [one_mul] at hP
  refine ⟨min r₁ r₂,lt_min hr₁ hr₂,2 * ENNReal.ofReal L+C,by finiteness,?_⟩
  intro lo hi hlo t N hN hsc i
  let G (j : ℕ) := fee K (f t) (Bpair K χ f Zf β j t) (Apair K χ f Zf β j t) i
  have he : cost K χ f Zf β lo hi i t = ∑ j ∈ Finset.Ico lo hi, G j := by
    funext Z; simp only [cost,G,Finset.sum_apply]
  rw [he,ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.mul_sum]
  refine (eLpNorm_sum_le le_rfl).trans (Finset.sum_le_sum fun j hj => ?_)
  have hρ := isProbDensity_of_continuous (hsol.regular _ t.2).1.continuous
    (hsol.nonneg _ t.2) (isProbabilityMeasure_densMeas_sol hf hsol t.2)
  have hjlo := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (Finset.mem_Ico.mp hj).1).trans hlo
  obtain ⟨hj1,hj2⟩ := le_min_iff.mp hjlo
  obtain ⟨_,_,_,heq⟩ := hp.rates hd hN (hsc j hj)
    (pow_le_one₀ (by norm_num) (by norm_num))
  have hpair := hP j hj2 t N hN i
  rw [heq] at hpair
  exact fee_rate hρ i (by positivity)
    (Real.rpow_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hp.hβ.le)
    (by positivity) (le_add_of_nonneg_right (by positivity)) hpair (hE j hj1 t N hN (hsc j hj) i)

#print axioms retained_cost
end KineticRiesz.Pro.Tagged
