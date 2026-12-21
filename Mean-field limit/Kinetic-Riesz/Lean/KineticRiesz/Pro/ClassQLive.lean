module

public import KineticRiesz.Pro.ClassQContinuous
public import KineticRiesz.Pro.ClassSurvivalData

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst

variable {d n q : ℕ} {hq : 2*q ≤ d} {Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}


open KineticRiesz.Impl.LaneA.LemEstPicClass

def repCorrection (s : ℝ) (hq : 2*q ≤ d) (f₀ h : Phase d → ℝ) (χ : ℝ → ℝ)
    (H : ℝ) (φ : ℝ → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (bst : ℝ) (S : Finset ℕ)
    (t : ℝ) (x : Config d n) : ℝ :=
  statSum S (fun k i j => avgU s hq f₀ h χ H φ N side Ψ (bst/2^k) i j t) x

def repAvgV (s : ℝ) (hq : 2*q ≤ d) (f₀ h : Phase d → ℝ) (χ : ℝ → ℝ)
    (H : ℝ) (φ : ℝ → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (bst : ℝ) (t : ℝ)
    (k : ℕ) (i j : Fin n) :=
  avgV s hq f₀ h χ H φ N side Ψ (bst/2^k) i j t

theorem continuous_repCorrection (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
    (hb : BumpWith q hq c₀ h f₀) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    {K : Set (Pos d)} {δ R M H T bst : ℝ} {χ φ φfar : ℝ → ℝ}
    (hdata : SurvivalData hq f₀ h Ψ T Tst K δ R M)
    (hχ : Continuous χ) (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0) (hH : 0 ≤ H)
    (hbst : 0 < bst) (hφ : IsDyadicPartition bst φ φfar) (hT : 0 ≤ T)
    (hwin : T + Real.sqrt bst ≤ Tst) (S : Finset ℕ) :
    ContinuousOn (Function.uncurry (repCorrection s hq f₀ h χ H φ N side Ψ bst S)) (Icc 0 T ×ˢ univ) := by
  unfold repCorrection Function.uncurry statSum ustatNonident
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun p _ => continuousOn_finsetSum _
    fun k hk => ?_)
  have h₁ := Real.sqrt_le_sqrt (show bst/2^k ≤ bst from div_le_self hbst.le (one_le_pow₀ (by norm_num)))
  have hU := continuous_avgU hd hs hsd hb hζ hΨ p.1 p.2 hdata.joint hχ hχ0 hH
    (by positivity : 0 < bst/2^k) hφ.1.continuous hφ.2.1 hT (by linarith)
  exact hU.comp (f := fun x : ℝ × Config d n => (x.1,x.2 p.1,x.2 p.2))
    (by fun_prop) (fun x hx => ⟨hx.1,mem_univ _⟩)

end KineticRiesz.Pro.Class
