module
public import KineticRiesz.Ext.SMean.Reg
public import KineticRiesz.Ext.KRTight.OnePair
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.SF
open KineticRiesz.Impl.LaneC.LemPairAux

theorem center_zero {d : ℕ} {ρ : Phase d → ℝ} (hρ : IsProbDensity ρ)
    (B : Phase d → Phase d → Pos d)
    (hi : ∀ x, Integrable (fun y => ρ y • B x y)) (x : Phase d) :
    ∫ y, centerSecond ρ B x y ∂densMeas ρ = 0 := by
  rw [integral_dens hρ]
  simp only [centerSecond,smul_sub]
  rw [integral_sub (hi _) (hρ.2.1.smul_const _),integral_smul_const,hρ.2.2,one_smul,sub_self]

theorem tag_pair {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ)
    {α : ℝ} (hα : 1 + s ≤ α) (hαx : α < ((d : ℝ) + 1) / 2)
    {β h₀ : ℝ} (hβ0 : 0 < β) (hβ : β < (d : ℝ) + 1 - 2 * α) (hh₀ : 0 < h₀) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, ∀ n : ℕ, (1 / 2 : ℝ) ^ n ≤ r₀ → ∀ t : Icc (0 : ℝ) T,
        let r : ℝ := (1 / 2 : ℝ) ^ n
        let h : ℝ := h₀ * r ^ β
        let mr : ℝ := r ^ (((d : ℝ) + 1) / 2 - α) * Real.sqrt h
        let b := centerSecond (f t) (scoreFreeB K χ Zf r h t)
        let a := centerSecond (f t) (scoreFreeA K χ Zf r h t)
        ∀ N : ℕ, 2 ≤ N → ∀ i : Fin N,
          eLpNorm (fun Z : Config d N => (Real.sqrt N / (N-1:ℝ)) •
            ∑ j ∈ Finset.univ.erase i, b (Z i) (Z j)) 2 (prodLaw (f t) N) +
          ENNReal.ofReal h * eLpNorm (fun Z : Config d N => (Real.sqrt N / (N-1:ℝ)) •
            ∑ j ∈ Finset.univ.erase i, a (Z i) (Z j)) 2 (prodLaw (f t) N) ≤
              ENNReal.ofReal (C * mr) := by
  obtain ⟨r₁,hr₁,C,hpair⟩ := sf14_scoreFreePair hd hK2 hs hKb hr hw hf hT hsol hZ hχ hα hαx hβ0 hβ hh₀
  obtain ⟨Cp,hp⟩ := hpair (3/2) (by constructor <;> norm_num)
  refine ⟨r₁,hr₁,2*C,?_⟩
  intro n hn t r h mr b a N hN i
  have hpr : IsProbabilityMeasure (densMeas (f t)) :=
    Impl.LaneC.ShiftsAux.isProbabilityMeasure_densAt hf hsol t.2
  have hρ := Impl.LaneE.Criterion.isProbDensity_of_continuous
    (hsol.regular _ t.2).1.continuous (hsol.nonneg _ t.2) hpr
  obtain ⟨_,hi,hb,ha,hba,_⟩ := hp n hn t
  have h1 := onePair_l2 hρ N hN i b hb
    (ae_of_all _ (center_zero hρ _ (fun x => (hi x).1)))
  have h2 := onePair_l2 hρ N hN i a ha
    (ae_of_all _ (center_zero hρ _ (fun x => (hi x).2)))
  refine (add_le_add h1 (mul_le_mul_right h2 _)).trans ?_
  rw [mul_left_comm (ENNReal.ofReal h),← mul_add,mul_assoc (2:ℝ),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  exact mul_le_mul_right hba _
#print axioms tag_pair
end KineticRiesz.Pro.Tagged
