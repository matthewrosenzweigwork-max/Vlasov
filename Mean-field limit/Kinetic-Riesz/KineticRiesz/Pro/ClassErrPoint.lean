module
public import KineticRiesz.Pro.ClassErrPair
public import KineticRiesz.Pro.ClassOmitNear

/-! The pointwise residual after projecting the distinct-label term. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst
open KineticRiesz.Impl.LaneA.LemEstPicClass
variable {d n q : ℕ} {hq : 2*q ≤ d} {T Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
  {χ φ : ℝ → ℝ} {H b : ℝ}
open KineticRiesz.Impl.LaneA.ThClassStab KineticRiesz.Impl.LaneA.ThClass KineticRiesz.Impl.LaneT.LemEst
variable {A A' A'' t bst : ℝ} {spec exc : Finset (Fin n)} {S : Finset ℕ} {ψ : ℝ → ℝ}

theorem residual_expanded (x : Config d n)
    (hx : ∀ i, 0 < compDens f₀ Ψ i t (x i)) :
    residualMagnitude s hq f₀ h χ H φ N side Ψ bst ζ exc S t x =
    |repRate s hq f₀ h χ H φ ζ N side Ψ bst S (dyadicPiece s q hq ψ 1) t
      (accR s hq N side exc (fun j => (x j).1)) x| := by
  have he (i j : Fin n) (l : ℕ) :
      Triple.mask (compDens f₀ Ψ i t) (compDens f₀ Ψ j t)
        (gradL s hq f₀ h χ H φ N side Ψ (bst/2^l) i j t) (x i) (x j) =
      gradL s hq f₀ h χ H φ N side Ψ (bst/2^l) i j t (x i) (x j) :=
    Triple.mask_eq (hx i) (hx j)
  unfold repRate expanded
  rw [←eq_expand]
  simp only [he]
  rfl

theorem residual_scalar {w v b c r d e f g p E F G D C : ℝ}
    (hr : |r-p| ≤ F) (hd : |d| ≤ D+G) (he : |e| ≤ E) (hf : |f| ≤ 1)
    (hg : |g| ≤ 1) (hD : D+2 ≤ C) :
    |w+v+b+c+r+d+(e+f+g)| ≤ C + |w+p| + |v| + ((E+F)+(G+(|b|+|c|))) := by
  rw [show w+v+b+c+r+d+(e+f+g) = w+p+v+b+c+(r-p)+d+e+f+g by ring]
  refine (abs_add_le _ _).trans ?_
  have h1 := abs_add_le (w+p) v
  have h2 := abs_add_le (w+p+v) b
  have h3 := abs_add_le (w+p+v+b) c
  have h4 := abs_add_le (w+p+v+b+c) (r-p)
  have h5 := abs_add_le (w+p+v+b+c+(r-p)) d
  have h6 := abs_add_le (w+p+v+b+c+(r-p)+d) e
  have h7 := abs_add_le (w+p+v+b+c+(r-p)+d+e) f
  linarith
theorem residual_point (x : Config d n) (hx : ∀ i, 0 < compDens f₀ Ψ i t (x i))
    (P : Fin n → Fin n → Phase d → Phase d → ℝ) {E F G D C : ℝ} (hD : D+2 ≤ C) :
  let As := fun i => scoreCLM f₀ h χ H Ψ i t (x i)
  let Ls := fun i j => ∑ k ∈ S, gradL s hq f₀ h χ H φ N side Ψ (bst/2^k) i j t (x i) (x j)
  let L := fun i j => ∑ k ∈ S, Triple.mask (compDens f₀ Ψ i t) (compDens f₀ Ψ j t)
      (gradL s hq f₀ h χ H φ N side Ψ (bst/2^k) i j t) (x i) (x j)
  let Dv := fun i => accR s hq N side exc (fun j => (x j).1) i -
    refAcc s hq f₀ ζ N side Ψ i t (x i).1
  let b := fun i => bias s f₀ N side Ψ t i (x i).1
  let K := fun i j => centeredKernel f₀ N side Ψ (angAvgForce s q hq) j t (x i) (x j)
  let W := fun i j => pairKernel s hq f₀ h χ H ψ N side Ψ 1 i j t
  |triple (fun i j l => L i l (K i j)) - ustatNonident P (fun i x => x i) x| ≤ F →
  |diagonal (fun i j => L i j (K i j))| ≤ D+G →
  |ordered (fun i j => As i (omittedK s hq f₀ N side Ψ t bst φ ψ S j (x i) (x j)))| ≤ E →
  |∑ i, As i (quadErr Dv b K i)| ≤ 1 →
  |ordered (fun i j => Ls i j (quadErr Dv b K i))| ≤ 1 →
  residualMagnitude s hq f₀ h χ H φ N side Ψ bst ζ exc S t x ≤
    C + |ustatNonident (fun i j z y => W i j z y + P i j z y) (fun i x => x i) x| +
    |statSum S (repAvgV s hq f₀ h χ H φ N side Ψ bst t) x| +
    ((E+F)+(G+biasCost s hq f₀ h χ H φ N side Ψ bst S t x)) := by
  intro As Ls L Dv b K W hF hG hE h1 h2
  have hL : Ls = L := by
    funext i j
    exact Finset.sum_congr rfl fun k _ => (Triple.mask_eq (hx i) (hx j)).symm
  rw [hL] at h2
  have hw : ustatNonident (fun i j z y => W i j z y + P i j z y) (fun i x => x i) x =
      unordered (pairAct As (fun i j => centeredKernel f₀ N side Ψ (dyadicPiece s q hq ψ 1)
        j t (x i) (x j))) + ustatNonident P (fun i x => x i) x := by
    simp only [ustatNonident, Finset.sum_add_distrib,mul_add,W,pairKernel,cutScore_apply,
      scoreCLM,unordered,pairAct,As]
  rw [residual_expanded (ψ := ψ) _ hx,hw]
  exact residual_scalar hF hG hE h1 h2 hD

#print axioms residual_point
