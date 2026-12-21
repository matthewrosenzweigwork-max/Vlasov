module
public import KineticRiesz.Pro.ClassChainLog
public import KineticRiesz.Pro.ClassChainPair
public import KineticRiesz.Pro.ClassQJoint
public import KineticRiesz.Pro.ClassExpand

/-! TC-4. The derivative of Q and of log G + Q on the comparison region. -/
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
open KineticRiesz.Impl.LaneT.LemEst

theorem unordered_deriv {t : ℝ} {U : ℝ → Fin n → Fin n → ℝ}
    {V H : Fin n → Fin n → ℝ} {L : Fin n → Fin n → Pos d →L[ℝ] ℝ}
    {D : Fin n → Pos d}
    (hU : ∀ i j, HasDerivWithinAt (fun r => U r i j)
      (V i j - H i j + (L i j (D i) + L j i (D j))) (Icc (0:ℝ) T) t) :
    HasDerivWithinAt (fun r => unordered (U r)) (qRate V H L D) (Icc (0:ℝ) T) t := by
  rw [qRate,both_orders,←unordered_sub,←unordered_add]
  unfold unordered
  exact (HasDerivWithinAt.fun_sum (u := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => p.1 < p.2)) fun p _ => hU p.1 p.2).const_mul _

theorem q_deriv (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
    (hb : BumpWith q hq c₀ h f₀) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (hJ : JointData s hq f₀ h χ N side Ψ Tst)
    (hχ : Continuous χ) (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0) (hH : 0 ≤ H)
    (hφ : ContDiff ℝ 1 φ) (hsupp : ∀ r, φ r ≠ 0 → r ∈ Icc (1/2 : ℝ) 2)
    (S : Finset ℕ) (B : ℕ → ℝ) (hS : ∀ k ∈ S, 0 < B k ∧ B k ≤ 1/2 ∧ T + Real.sqrt (B k) ≤ Tst)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T)
    {Y : ℝ → Config d n} {a : Fin n → Pos d}
    (hY : ∀ i, HasDerivWithinAt (fun u => Y u i) ((Y t i).2, a i) (Icc (0:ℝ) T) t)
    (hpos : ∀ i, 0 < compDens f₀ Ψ i t (Y t i)) :
    HasDerivWithinAt (fun r => statSum S (fun k i j => avgU s hq f₀ h χ H φ N side Ψ (B k) i j r) (Y r))
      (qRate
        (fun i j => ∑ k ∈ S, avgV s hq f₀ h χ H φ N side Ψ (B k) i j t (Y t i) (Y t j))
        (pairAct (fun i => scoreCLM f₀ h χ H Ψ i t (Y t i))
          (fun i j => ∑ k ∈ S, centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ (B k)) j t (Y t i) (Y t j)))
        (fun i j => ∑ k ∈ S, gradL s hq f₀ h χ H φ N side Ψ (B k) i j t (Y t i) (Y t j))
        (fun i => a i - refAcc s hq f₀ ζ N side Ψ i t (Y t i).1)) (Icc (0:ℝ) T) t := by
  refine unordered_deriv (U := fun r i j => ∑ k ∈ S,
    avgU s hq f₀ h χ H φ N side Ψ (B k) i j r (Y r i) (Y r j)) (fun i j => ?_)
  have hD (k) (hk : k ∈ S) := chain_avgU hd hs hsd hb hζ hΨ i j hJ.1 hχ hχ0 hH
    (hS k hk).1 hφ.continuous hsupp (hS k hk).2.2 ht hY
    (hJ.2 hH (hS k hk).1 (hS k hk).2.1 hφ hsupp ht.1
      ((add_le_add ht.2 le_rfl).trans (hS k hk).2.2) i j (hpos i) (hpos j))
  refine (HasDerivWithinAt.fun_sum hD).congr_deriv ?_
  simp only [pairAct, map_sum, ContinuousLinearMap.sum_apply, pairKernel,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, cutScore_apply,scoreCLM]

theorem log_q_deriv (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
    (hb : BumpWith q hq c₀ h f₀) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (hJ : JointData s hq f₀ h χ N side Ψ Tst)
    (hχ : Continuous χ) (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0) (hH : 0 ≤ H)
    (hφ : ContDiff ℝ 1 φ) (hsupp : ∀ r, φ r ≠ 0 → r ∈ Icc (1/2 : ℝ) 2)
    (S : Finset ℕ) (B : ℕ → ℝ) (hS : ∀ k ∈ S, 0 < B k ∧ B k ≤ 1/2 ∧ T + Real.sqrt (B k) ≤ Tst)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T)
    {Y : ℝ → Config d n} {a : Fin n → Pos d}
    (hY : ∀ i, HasDerivWithinAt (fun u => Y u i) ((Y t i).2, a i) (Icc (0:ℝ) T) t)
    (hpos : ∀ i, 0 < compDens f₀ Ψ i t (Y t i))
    (hTT : T ≤ Tst) (hcut : ∀ i, χ (H*Real.log n*h (Ψ i t 0 (Y t i)))=1) :
    HasDerivWithinAt (fun r => Real.log (repDensity f₀ Ψ r (Y r)) +
      statSum S (fun k i j => avgU s hq f₀ h χ H φ N side Ψ (B k) i j r) (Y r))
      ((∑ i, scoreCLM f₀ h χ H Ψ i t (Y t i) (a i - refAcc s hq f₀ ζ N side Ψ i t (Y t i).1)) +
      qRate
        (fun i j => ∑ k ∈ S, avgV s hq f₀ h χ H φ N side Ψ (B k) i j t (Y t i) (Y t j))
        (pairAct (fun i => scoreCLM f₀ h χ H Ψ i t (Y t i))
          (fun i j => ∑ k ∈ S, centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ (B k)) j t (Y t i) (Y t j)))
        (fun i j => ∑ k ∈ S, gradL s hq f₀ h χ H φ N side Ψ (B k) i j t (Y t i) (Y t j))
        (fun i => a i - refAcc s hq f₀ ζ N side Ψ i t (Y t i).1)) (Icc (0:ℝ) T) t := by
  have hD := log_rep_deriv hd hs hsd hb hζ hΨ hTT ht hY hpos hcut
  simp only [cutScore_apply] at hD
  exact hD.add (q_deriv hd hs hsd hb hζ hΨ hJ hχ hχ0 hH hφ hsupp S B hS ht hY hpos)

#print axioms q_deriv
#print axioms log_q_deriv
