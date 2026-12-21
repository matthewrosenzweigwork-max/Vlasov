module
public import KineticRiesz.Pro.MainCDeleteFineCost
public import KineticRiesz.Pro.MainCDeletePower

/-! Uniform one-scale decay once the gradient estimates have been specialized. -/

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

variable {γ c₁ c₂ ξ L A B C₀ C₁ C₂ C₃ CG G : ℝ} {D : ℝ≥0∞}

def weightCoef (C₂ C₃ CK s : ℝ) := 2 * markC C₂ CK s * markC C₃ CK s

def fineClipConst (A B C₀ C₁ C₂ C₃ CK s CG G : ℝ) :=
  markPowConst C₀ C₁ CG (singleCoef A G (weightCoef C₂ C₃ CK s))
    (doubleCoef B G (weightCoef C₂ C₃ CK s))

theorem fineClipRate_bound (hd : 2 ≤ d) (hα : 1 + s ≤ alpha d e)
    (hN : 2 ≤ N) (hr : r ∈ Ioc (0:ℝ) 1)
    (hrb : (N:ℝ)^(-c₂) ≤ r) (hrt : r < (N:ℝ)^(-c₁))
    (hξ : 0 < ξ) (hξ' : ξ < xStar e) (hγ : 0 < γ)
    (hL : r^ξ ≤ L) (hh : h ∈ Ioc (0:ℝ) 1) (hb : 0 < b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hCG : 0 ≤ CG) (hG : 0 ≤ G) (hD : D ≤ ENNReal.ofReal (G * r^(2*d)))
    (he : Acal d e N r * ((1 / (N*r^(((d:ℝ)-1)/2)*Real.sqrt h) + 1 / Real.sqrt N +
      Real.sqrt (h*h/(N*r))) + h^2 + b^(3/2:ℝ)) ≤ (N:ℝ)^(-γ)) :
    fineClipRate N d A B C₀ C₁ L r b h e (ENNReal.ofReal CG) D (markCoef N C₂ C₃ CK s r) ≤
    ENNReal.ofReal (fineClipConst A B C₀ C₁ C₂ C₃ CK s CG G * (N:ℝ)^(-markGamma e γ c₁ c₂ ξ)) := by
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := hr.1
  have hp' := hh.1
  have hL' : 0 < L := lt_of_lt_of_le (by positivity : 0 < r^ξ) hL
  let C := weightCoef C₂ C₃ CK s
  have hC : 0 ≤ C := by unfold C weightCoef markC; positivity
  have hS : 0 ≤ singleCoef A G C := by unfold singleCoef; positivity
  have hT : 0 ≤ doubleCoef B G C := by unfold doubleCoef; positivity
  have hc := hitCost_le hd hA hB hC hG hr hh hD (markCoef_le hN C₂ C₃ CK hα hr)
  obtain ⟨h₁,h₂,h₃⟩ := mark_rate_split hN1 hp hp' hb he
  have hm := mark_power hN1 hr hrb hrt hξ hξ' hγ hL hh hC₀ hC₁ hCG hS hT h₁ h₂ h₃
  unfold fineClipRate
  rw [mul_add (N:ℝ≥0∞),mul_left_comm (N:ℝ≥0∞) (ENNReal.ofReal (2/L))]
  refine (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_right hc _))).trans ?_
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hm)
  have ha : 0 ≤ Acal d e N r := by unfold Acal; positivity
  rw [Real.enorm_of_nonneg hh.1.le,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2/L),← ENNReal.ofReal_mul hp'.le,
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ h*CG)]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2/L)^2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ C₁ * r^rho d e),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (N:ℝ)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2/L)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

#print axioms fineClipRate_bound

end KineticRiesz.Pro.MainC
