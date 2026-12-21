module
public import KineticRiesz.Pro.MainCMoment
public import KineticRiesz.Impl.LaneC.LemPairL2

/-! The centered pair is integrable throughout EqRange, and uniformly
square integrable when the force exponent is strictly below d/2. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneC.LemPairAux
variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

theorem pair_centered (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) {T : ℝ≥0}
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    ∀ t ∈ Icc (0 : ℝ) T, IsCentered (densMeas (f t)) (densMeas (f t)) (fluct K (f t)) := by
  obtain ⟨R,hR,h⟩ := fluct_moment hd hK2 hs hKb hr hw hf₀ hT hsol (p := 1)
    le_rfl (by norm_num) (by rw [mul_one]; exact KineticRiesz.Impl.LaneA.ForceC1.one_add_lt_of_eqRange hr)
  intro t ht
  refine fluct_centered hf₀ hsol ht ⟨(h t ht).1.aestronglyMeasurable, ?_⟩
  have hb := (h t ht).2
  simp only [ENNReal.rpow_one] at hb
  exact hb.trans_lt hR.lt_top

theorem pair_square (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) {T : ℝ≥0}
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hpd : (1 + s) * 2 < d) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc (0 : ℝ) T,
      IsCentered (densMeas (f t)) (densMeas (f t)) (fluct K (f t)) ∧
      eLpNorm (Function.uncurry (fluct K (f t))) 2
        ((densMeas (f t)).prod (densMeas (f t))) ≤ ENNReal.ofReal L := by
  obtain ⟨R,hR,h⟩ := fluct_moment hd hK2 hs hKb hr hw hf₀ hT hsol (p := 2)
    (by norm_num) le_rfl hpd
  refine ⟨(R ^ (1 / 2 : ℝ)).toReal, ENNReal.toReal_nonneg, fun t ht =>
    ⟨pair_centered hd hK2 hs hKb hr hw hf₀ hT hsol t ht, ?_⟩⟩
  rw [eLpNorm_two_eq (h t ht).1, ENNReal.ofReal_toReal
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hR).ne]
  exact ENNReal.rpow_le_rpow (h t ht).2 (by norm_num)

#print axioms pair_centered
#print axioms pair_square
end KineticRiesz.Pro.MainC
