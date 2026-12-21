module
public import KineticRiesz.Frozen.LaneC.Sec2.Tfine
public import KineticRiesz.Impl.LaneC.LemFieldderEshiftI
public import KineticRiesz.Pro.MainCWindow

/-! The triangular position-shifted primitive in the last range, manuscript line 2879. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

def fine (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ α r b h : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ}
    (p : ℝ × Config d N) : ℝ :=
  h * Tfine K χ ψ r₀ M δ h α r b h (max (p.1-h) 0) p.1 f a₀ Zf Finset.univ Finset.univ
    (fun u => 1-(p.1-u)/h) p.2

def fineG (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ α r b h : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ}
    (i j : Fin N) (t u : ℝ) (z : Config d N) : ℝ :=
  inner ℝ (ψ (aAt a₀ Zf u (flowAt Zf u t (z i)) / b) • velScore (f u) (flowAt Zf u t (z i)))
    (Kr K χ r (Xhat K χ r₀ M δ h α f Zf Finset.univ z i j t u -
      Xhat K χ r₀ M δ h α f Zf Finset.univ z j i t u))

def fineC (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r b : ℝ) (f a : ℝ → Phase d → ℝ) (t : ℝ) (z : Config d N) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
    inner ℝ (ψ (a t (z i) / b) • velScore (f t) (z i))
      (Kr K χ r ((z i).1 - (z j).1))

def fineB (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ α r b h : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ}
    (i j : Fin N) (p : ℝ × Config d N) : ℝ :=
  window (fun u => fineG K χ ψ r₀ M δ α r b h f a₀ Zf i j p.1 u p.2) h p.1

theorem fine_eq (hh : 0 < h) (p : ℝ × Config d N) :
    fine K χ ψ r₀ M δ α r b h f a₀ Zf p =
      ((N:ℝ)-1)⁻¹ * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        fineB K χ ψ r₀ M δ α r b h f a₀ Zf i j p := by
  unfold fine Tfine fineB fineG window
  rw [mul_left_comm]
  simp only [Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hh.ne',one_mul]

#print axioms fine_eq
end KineticRiesz.Pro.MainC
