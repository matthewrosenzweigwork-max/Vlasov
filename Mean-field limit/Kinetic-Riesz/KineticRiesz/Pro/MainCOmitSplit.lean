module
public import KineticRiesz.Pro.MainCOmitCore
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents KineticRiesz.Impl.LaneC.ShiftsAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ H α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

theorem omit_split
    (μ : Measure (Phase d)) [IsProbabilityMeasure μ] {i j : Fin N} (hij : i ≠ j)
    {S R : Phase d → ℝ} (hS : Measurable S) (hR : Measurable R)
    (hS0 : ∀ x, 0 ≤ S x) (hR0 : ∀ x, 0 ≤ R x)
    {hit : Config d N → ℝ} (hhit : ∀ Z, 0 ≤ hit Z) (hhit1 : ∀ Z, hit Z ≤ 1)
    (B : Set (Config d N))
    (I : Config d N → ℝ≥0∞)
    (hIm : Measurable I) (hI : ∀ Z, I Z = ENNReal.ofReal (hit Z) * Bᶜ.indicator 1 Z)
    (L : Phase d → Phase d → Pos d) (hL : Measurable (Function.uncurry L))
    (D : Phase d → Config d N → Pos d)
    (hDm : Measurable (Function.uncurry D))
    (hi : ∀ x Z y, D x (Function.update Z i y) = D x Z)
    (hj : ∀ x Z y, D x (Function.update Z j y) = D x Z)
    (X : Config d N → Pos d) (hN : 2 ≤ N)
    (he : ∀ Z, X Z = ((N:ℝ)-1)⁻¹ • (L (Z i) (Z j) + D (Z i) Z))
    {A₀ A₁ A₂ A₃ A₄ : ℝ≥0∞}
    (h₀ : ∫⁻ Z, B.indicator 1 Z * ENNReal.ofReal (S (Z i)) *
      ENNReal.ofReal (R (Z j)) * ‖X Z‖ₑ ∂Measure.pi (fun _ => μ) ≤ A₀)
    (h₁ : ∀ Z, ∫⁻ y, I (Function.update Z j y) * ENNReal.ofReal (R y) ∂μ ≤ A₁)
    (h₂ : ∀ Z, ∫⁻ y, I (Function.update Z j y) * ENNReal.ofReal (R y) * ‖L (Z i) y‖ₑ ∂μ ≤ A₂)
    (h₃ : ∀ x, ∫⁻ Z, ‖D x Z‖ₑ ∂Measure.pi (fun _ => μ) ≤ A₃)
    (h₄ : ∫⁻ x, ENNReal.ofReal (S x) ∂μ ≤ A₄) :
    ∫⁻ Z, ENNReal.ofReal (hit Z * S (Z i) * R (Z j) * ‖X Z‖) ∂Measure.pi (fun _ => μ) ≤
      A₀ + ENNReal.ofReal ((N:ℝ)-1)⁻¹ * (A₂ * A₄ + A₁ * A₄ * A₃) := by
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 0 < (N:ℝ)-1 := by linarith
  have hP := partner_good μ hij hS.ennreal_ofReal hR.ennreal_ofReal hIm
    (L := fun x y => ‖L x y‖ₑ) hL.enorm h₂
  have hD := offpair_good μ hij hS.ennreal_ofReal hR.ennreal_ofReal hIm
    (fun x Z => ‖D x Z‖ₑ) hDm.enorm (fun x Z y => congrArg _ (hi x Z y))
    (fun x Z y => congrArg _ (hj x Z y)) h₁ h₃
  refine le_trans ?_ (add_le_add h₀ (mul_le_mul_right
    (add_le_add (hP.trans (mul_le_mul_right h₄ _))
      (hD.trans (mul_le_mul_left (mul_le_mul_right h₄ _) _))) _))
  have hw : Measurable fun Z => I Z * ENNReal.ofReal (S (Z i)) * ENNReal.ofReal (R (Z j)) :=
    (hIm.mul (hS.ennreal_ofReal.comp (measurable_pi_apply i))).mul
      (hR.ennreal_ofReal.comp (measurable_pi_apply j))
  have hm : Measurable fun Z : Config d N => ‖D (Z i) Z‖ₑ :=
    (hDm.comp (show Measurable (fun Z : Config d N => (Z i,Z)) by fun_prop)).enorm
  have hl : Measurable fun Z : Config d N => ‖L (Z i) (Z j)‖ₑ :=
    (hL.comp (show Measurable (fun Z : Config d N => (Z i,Z j)) by fun_prop)).enorm
  erw [←lintegral_add_left (hw.mul hl),←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ←lintegral_add_right _ (measurable_const.mul ((hw.mul hl).add (hw.mul hm)))]
  refine lintegral_mono fun Z => ?_
  simp only [Pi.mul_apply,Pi.add_apply]
  have hz := hhit Z
  have hs := hS0 (Z i)
  have hr := hR0 (Z j)
  simp only [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hz hs) hr),
    ENNReal.ofReal_mul (mul_nonneg hz hs), ENNReal.ofReal_mul hz, ofReal_norm]
  by_cases hb : Z ∈ B
  · simp only [Set.indicator_of_mem hb,Pi.one_apply]
    exact le_add_right ((mul_le_mul_left (mul_le_mul_left (mul_le_mul_left
      (ENNReal.ofReal_le_one.mpr (hhit1 Z)) _) _) _))
  simp only [hI, Set.indicator_of_notMem hb, zero_mul, zero_add, Set.indicator_of_mem
    (show Z ∈ Bᶜ from hb), Pi.one_apply, mul_one]
  rw [he,enorm_smul,Real.enorm_of_nonneg (inv_nonneg.mpr h1.le),mul_left_comm,←mul_add]
  exact mul_le_mul_right (mul_le_mul_right (enorm_add_le _ _) _) _

#print axioms omit_split
end KineticRiesz.Pro.MainC
