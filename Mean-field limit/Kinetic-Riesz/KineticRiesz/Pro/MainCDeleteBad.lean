module
public import KineticRiesz.Pro.MainCDeleteEdges
public import KineticRiesz.Impl.LaneC.ShiftsGood
public import KineticRiesz.Impl.LaneC.PropGradientTAsmParams

/-! The exceptional probability in the marked two-edge estimates is absorbed
into the one-shared volume factor at every scale r ≥ N^{-c₂}. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneM.Grad KineticRiesz.Impl.LaneB.Vacuum

open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u s CK Ca e : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Impl.LaneC.ShiftsAux

theorem markBad_bound (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hr₀ : 0 < r₀)
    (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {κ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (c₂ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ,
    ShiftRegime d e κ 1 r₀ δ N H M → ∀ t ∈ Icc (0:ℝ) T,
    ∀ r b : ℝ, (N:ℝ)^(-c₂) ≤ r → (N:ℝ)^(-(c₂ * beta e)) ≤ b →
    markBad e r₀ δ H M f Zf t b N ≤ ENNReal.ofReal (C * r^(2*d)) := by
  obtain ⟨C, N₀, hg⟩ := shift_good hd35 K s hs hK2 CK hKb hr w f₀ hw hf₀ T hT f Φ hsol Zf hZ
    _ hr₀ hr₀d e κ 1 hκ hαs δ hδ0 hδ1 (2 * c₂ * beta e + c₂ * (2*d))
  refine ⟨|C|,abs_nonneg _,N₀,?_⟩
  intro N hN H M hR t ht r b hrb hbb
  have hN0 : (0:ℝ) < N := by linarith [hR.1]
  have hb : 0 < (N:ℝ)^(-(c₂ * beta e)) := by positivity
  have hr0 : 0 < (N:ℝ)^(-c₂) := by positivity
  refine le_trans (mul_le_mul_right (hg N hN H M hR t ht Finset.univ) _) ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((N:ℝ)^(-(c₂ * beta e)))⁻¹ ^ 2 *
        (|C| * (N:ℝ)^(-(2 * c₂ * beta e + c₂ * (2*d)))) := by
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _)
        (by positivity)) (sq_nonneg _)) ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (inv_nonneg.mpr (hb.le.trans hbb)) (by simpa only [one_div] using one_div_le_one_div_of_le hb hbb) _) (by positivity)
    _ = |C| * ((N:ℝ)^(-c₂))^(2*d) := by
      rw [← Real.rpow_neg hN0.le,← Real.rpow_mul_natCast hN0.le,
        ← Real.rpow_mul_natCast hN0.le]
      rw [mul_left_comm,← Real.rpow_add hN0]
      push_cast
      congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hrb _) (abs_nonneg _)

#print axioms markBad_bound

end KineticRiesz.Pro.MainC
