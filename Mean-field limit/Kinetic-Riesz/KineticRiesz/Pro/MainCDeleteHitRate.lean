module
public import KineticRiesz.Pro.MainCDeleteMark

/-! Algebra of the two contact contributions, lines 3050–3057. -/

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


def markCoef (N : ℕ) (C₁ C₂ CK s r : ℝ) :=
  ENNReal.ofReal (markScale C₁ CK s r) * ENNReal.ofReal (((N:ℝ)-1)⁻¹ * markScale C₂ CK s r)


def markC (C CK s : ℝ) := |C * CK * 2 ^ (1+s)|

lemma markScale_le (C CK : ℝ) (hα : 1 + s ≤ alpha d e) (hr : r ∈ Ioc (0:ℝ) 1) :
    markScale C CK s r ≤ markC C CK s * r^(-alpha d e) := by
  rw [markScale,← mul_assoc,← mul_assoc,markC]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hr.1.le _)).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (neg_le_neg hα)) (abs_nonneg _))

lemma markCoef_le (hN : 2 ≤ N) (C₁ C₂ CK : ℝ)
    (hα : 1 + s ≤ alpha d e) (hr : r ∈ Ioc (0:ℝ) 1) :
    (N:ℝ≥0∞) * markCoef N C₁ C₂ CK s r ≤
    ENNReal.ofReal (2 * markC C₁ CK s * markC C₂ CK s * (r^(-alpha d e))^2) := by
  have hN' : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  have hr' := hr.1
  have h₁ : 0 ≤ markC C₁ CK s := abs_nonneg _
  have h₂ : 0 ≤ markC C₂ CK s := abs_nonneg _
  have hni : 0 ≤ ((N:ℝ)-1)⁻¹ := inv_nonneg.mpr (by linarith)
  unfold markCoef
  refine (mul_le_mul_right (mul_le_mul' (ENNReal.ofReal_le_ofReal (markScale_le C₁ CK hα hr))
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (markScale_le C₂ CK hα hr) hni))) _).trans ?_
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h : (N:ℝ) * ((N:ℝ)-1)⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by linarith : 0 < (N:ℝ)-1)]
    linarith
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h h₁) h₂) (sq_nonneg _))

variable {A B G : ℝ} {D : ℝ≥0∞}

lemma singleCost_le (hA : 0 ≤ A) (hG : 0 ≤ G) (hr : 0 < r)
    (hD : D ≤ ENNReal.ofReal (G * r^(2*d))) :
    singleCost d A r h D ≤ ENNReal.ofReal (2 * (A + G) * r^(2*d) * h) := by
  unfold singleCost
  refine (mul_le_mul_right (mul_le_mul_left (add_le_add le_rfl hD) _) _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (by congr 1; ring)

lemma doubleCost_le (hd : 2 ≤ d) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hr : r ∈ Ioc (0:ℝ) 1) (hh : h ∈ Ioc (0:ℝ) 1)
    (hD : D ≤ ENNReal.ofReal (G * r^(2*d))) :
    doubleCost d B r h D ≤ ENNReal.ofReal (2 * (2*Real.pi*B + G) * r^d * r) := by
  have hr' := hr.1
  have hh' := hh.1
  have h₁ : r^(2*d) ≤ r^d*r := by
    rw [← pow_succ]
    exact pow_le_pow_of_le_one hr.1.le hr.2 (by omega)
  have h₂ : G * r^(2*d) * h ≤ G * (r^d*r) := by
    simpa only [mul_one] using mul_le_mul (mul_le_mul_of_nonneg_left h₁ hG)
      hh.2 hh.1.le (show 0 ≤ G * (r^d*r) by positivity)
  unfold doubleCost
  refine (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_left hD _)) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith

def singleCoef (A G C : ℝ) := 4 * C * (2 * (A+G))
def doubleCoef (B G C : ℝ) := 2 * C * (2 * (2*Real.pi*B + G))

lemma mark_powers (d : ℕ) (e : ℝ) (hr : 0 < r) :
    (r^(-alpha d e))^2 * r^(2*d) = (r^rho d e)^2 ∧
    (r^(-alpha d e))^2 * r^d * r = r^(2*xStar e) := by
  constructor
  · rw [← Real.rpow_mul_natCast hr.le,← Real.rpow_natCast r (2*d),
      ← Real.rpow_add hr,← Real.rpow_mul_natCast hr.le]
    unfold rho
    push_cast
    congr 1; ring
  · rw [← Real.rpow_mul_natCast hr.le,← Real.rpow_natCast r d,
      ← Real.rpow_add hr,← Real.rpow_add_one hr.ne']
    unfold xStar alpha
    push_cast
    congr 1; ring

theorem hitCost_le {W : ℝ≥0∞} {C : ℝ} (hd : 2 ≤ d) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hr : r ∈ Ioc (0:ℝ) 1) (hh : h ∈ Ioc (0:ℝ) 1)
    (hD : D ≤ ENNReal.ofReal (G * r^(2*d)))
    (hW : (N:ℝ≥0∞)*W ≤ ENNReal.ofReal (C * (r^(-alpha d e))^2)) :
    (N:ℝ≥0∞) * hitCost N d A B r h D W ≤
    ENNReal.ofReal (singleCoef A G C * N * (r^rho d e)^2 * h + doubleCoef B G C * r^(2*xStar e)) := by
  have hr' := hr.1
  have hh' := hh.1
  rw [hitCost,mul_add,mul_left_comm (N:ℝ≥0∞) (4*N),mul_left_comm (N:ℝ≥0∞) 2,
    ← mul_assoc (N:ℝ≥0∞) W,← mul_assoc (N:ℝ≥0∞) W]
  refine (add_le_add (mul_le_mul_right (mul_le_mul' hW (singleCost_le hA hG hr' hD)) _)
    (mul_le_mul_right (mul_le_mul' hW (doubleCost_le hd hB hG hr hh hD)) _)).trans ?_
  have hm := mark_powers d e hr'
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_ofNat 4,← ENNReal.ofReal_ofNat 2]
  simp only [← ENNReal.ofReal_mul (show (0:ℝ) ≤ 4 by norm_num),
    ← ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 by norm_num),
    ← ENNReal.ofReal_mul (show (0:ℝ) ≤ C * (r^(-alpha d e))^2 by positivity),
    ← ENNReal.ofReal_mul (show (0:ℝ) ≤ 4 * (N:ℝ) by positivity)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [← hm.1,← hm.2,singleCoef,doubleCoef]
  exact le_of_eq (by congr 1; ring)

#print axioms hitCost_le

end KineticRiesz.Pro.MainC
