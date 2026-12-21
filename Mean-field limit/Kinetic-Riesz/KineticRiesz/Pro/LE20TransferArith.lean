module

public import KineticRiesz.Pro.LE20Kernel

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneP.LemEst

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

noncomputable section

@[expose] def le20Cg (c M Ck Cg : ℝ) := (M * M + 6*c*M + M*(6*c)) * Ck * Cg

theorem le20_absorb {x y f g c M : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hf : f = c * Real.exp (-1/x)) (hg : g = c * Real.exp (-1/y))
    (hx : 0 < x) (hy : 0 < y) (hfM : f ≤ M) (hgM : g ≤ M) :
    f * g * (1 + x⁻¹ ^ 3 + y⁻¹ ^ 3) ≤ M * M + 6*c*M + M*(6*c) := by
  have hf0 : 0 ≤ f := by rw [hf]; positivity
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  have hfx : f * x⁻¹ ^ 3 ≤ 6*c := hf.symm ▸ exp_weight_le hc hx
  have hgy : g * y⁻¹ ^ 3 ≤ 6*c := hg.symm ▸ exp_weight_le hc hy
  calc _ = f*g + (f*x⁻¹ ^ 3)*g + f*(g*y⁻¹ ^ 3) := by ring
       _ ≤ _ := add_le_add (add_le_add (mul_le_mul hfM hgM hg0 hM)
          (mul_le_mul hfx hgM hg0 (by positivity))) (mul_le_mul hfM hgy (by positivity) hM)

theorem le20_transfer_arith {f g x y c M Ck Cg a b D K u I p : ℝ}
    (hf : 0 < f) (hg : 0 < g) (hK0 : 0 ≤ K) (hD : 0 < D) (hb : 0 < b) (hu : 0 < u)
    (hI : 0 ≤ I) (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hCk : 0 ≤ Ck) (hCg : 0 ≤ Cg)
    (hw : f * g * (1 + x⁻¹ ^ 3 + y⁻¹ ^ 3) ≤ M * M + 6*c*M + M*(6*c))
    (hK : K ≤ Ck * (1 + D ^ (-a))) :
    ENNReal.ofReal f * ENNReal.ofReal g * ENNReal.ofReal K *
        ENNReal.ofReal (Cg * b ^ (-a) * (1 + x⁻¹ ^ 3 + y⁻¹ ^ 3) * ((1 + u / b) * (I + b ^ p))) ≤
      ENNReal.ofReal (1 + D ^ (-a)) * (ENNReal.ofReal (le20Cg c M Ck Cg * b ^ (-a) * (1 + u / b)) *
        (ENNReal.ofReal I + ENNReal.ofReal (b ^ p))) := by
  have hC : 0 ≤ le20Cg c M Ck Cg := by unfold le20Cg; positivity
  rw [← ENNReal.ofReal_mul hf.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hI (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc _ = f * g * (1 + x⁻¹ ^ 3 + y⁻¹ ^ 3) * K *
        (Cg * b ^ (-a) * (1 + u / b) * (I + b ^ p)) := by ring
       _ ≤ (M * M + 6*c*M + M*(6*c)) * (Ck * (1 + D ^ (-a))) *
          (Cg * b ^ (-a) * (1 + u / b) * (I + b ^ p)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hw hK hK0 (by positivity)) (by positivity)
       _ = _ := by unfold le20Cg; ring

end

end KineticRiesz.Impl.LaneP.LemEst
