module
public import KineticRiesz.Pro.MainCMid
public import KineticRiesz.Impl.LaneC.LemFieldderEshiftI
public import Mathlib.Analysis.InnerProductSpace.Calculus
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ H α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}


noncomputable def shifted (z : Phase d) (U : Pos d) (a : ℝ) : Phase d :=
  (z.1,z.2 - a • U)

noncomputable def shiftedX (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (t u : ℝ) (z : Phase d) (U : Pos d) (a : ℝ) : Pos d :=
  (flowAt Zf u t (shifted z U a)).1

noncomputable def shiftedV (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (t u : ℝ) (z : Phase d) (U : Pos d) (a : ℝ) : Pos d :=
  velJacAt Zf u t (shifted z U a) U

theorem shifted_deriv {u : ℝ}
    (hD : ∀ z, HasFDerivAt (flowAt Zf u t) (fderiv ℝ (flowAt Zf u t) z) z)
    (z : Phase d) (U : Pos d) (a : ℝ) :
    HasDerivAt (shiftedX Zf t u z U) (-shiftedV Zf t u z U a) a := by
  have h : HasDerivAt (fun x : ℝ => z.2 - x • U) (-U) a := by
    simpa using ((hasDerivAt_id' a).smul_const U).const_sub z.2
  simpa only [map_neg] using!
    (velJac_hasFDerivAt (hD (z.1,z.2 - a • U))).comp_hasDerivAt a h

noncomputable def midIntegrand (g : Pos d → Pos d) (c : ℝ) (l : Pos d)
    (x y v : Pos d) : ℝ := c * inner ℝ l (fderiv ℝ g (x - y) v)

theorem force_deriv {g : Pos d → Pos d} (hg : Differentiable ℝ g)
    {X Y : ℝ → Pos d} {U V : Pos d} {a : ℝ}
    (hX : HasDerivAt X (-U) a) (hY : HasDerivAt Y (-V) a)
    (c : ℝ) (l : Pos d) :
    HasDerivAt (fun x => c * inner ℝ l (g (X x - Y x)))
      (midIntegrand g c l (X a) (Y a) V - midIntegrand g c l (X a) (Y a) U) a := by
  have h := ((hg _).hasFDerivAt.comp_hasDerivAt a (hX.sub hY))
  have hh := ((hasDerivAt_const a l).inner ℝ h).const_mul c
  rw [show -U - -V = V - U by abel] at hh
  simpa [midIntegrand, map_sub, inner_sub_right, mul_sub, Function.comp_def] using hh

#print axioms force_deriv
end KineticRiesz.Pro.MainC
