module
public import KineticRiesz.Pro.ClassChainTri
/-! TC-4 material derivative of one summand along arbitrary perturbed paths. -/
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

theorem chain_avgU (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
    (hb : BumpWith q hq c₀ h f₀) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i j : Fin n)
    (hg : ∀ l, Continuous (fun p : ℝ × Phase d => h (Ψ l (clampT Tst p.1) 0 p.2)))
    (hχ : Continuous χ) (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0)
    (hH : 0 ≤ H) (hb' : 0 < b)
    (hφ : Continuous φ) (hsupp : ∀ r, φ r ≠ 0 → r ∈ Icc (1/2 : ℝ) 2)
    (hTT : T + Real.sqrt b ≤ Tst) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T)
    {Y : ℝ → Config d n} {a : Fin n → Pos d}
    (hY : ∀ i, HasDerivWithinAt (fun u => Y u i) ((Y t i).2, a i) (Icc (0:ℝ) T) t)
    (hdiff : DifferentiableAt ℝ (fun p : Phase d × Phase d =>
      avgU s hq f₀ h χ H φ N side Ψ b i j t p.1 p.2) (Y t i,Y t j)) :
    HasDerivWithinAt (fun r => avgU s hq f₀ h χ H φ N side Ψ b i j r (Y r i) (Y r j))
      (avgV s hq f₀ h χ H φ N side Ψ b i j t (Y t i) (Y t j) -
       pairKernel s hq f₀ h χ H φ N side Ψ b i j t (Y t i) (Y t j) +
       (gradL s hq f₀ h χ H φ N side Ψ b i j t (Y t i) (Y t j)
          (a i - refAcc s hq f₀ ζ N side Ψ i t (Y t i).1) +
        gradL s hq f₀ h χ H φ N side Ψ b j i t (Y t j) (Y t i)
          (a j - refAcc s hq f₀ ζ N side Ψ j t (Y t j).1))) (Icc (0:ℝ) T) t := by
  letI : ContinuousSMul ℝ (Phase d × Phase d) := Prod.continuousSMul
  letI : NormedSpace ℝ (Phase d × Phase d) := Prod.normedSpace
  letI : NormedAddCommGroup ((Phase d × Phase d) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let τ := Real.sqrt b
  have hτ : 0 < τ := Real.sqrt_pos.mpr hb'
  have hT : T ≤ Tst := le_trans (le_add_of_nonneg_right hτ.le) hTT
  have hsub : Icc (0:ℝ) T ⊆ Icc 0 Tst := Icc_subset_Icc_right hT
  have ht' := hsub ht
  let F := fun p : ℝ × Phase d × Phase d =>
    pairKernel s hq f₀ h χ H φ N side Ψ b i j (clampT Tst p.1)
      (Ψ i t (clampT Tst p.1) p.2.1) (Ψ j t (clampT Tst p.1) p.2.2)
  have htr (k : Fin n) : Continuous (fun p : ℝ × Phase d =>
      Ψ k t (clampT Tst p.1) p.2) :=
    traj_clamp_joint hd hs hsd hb hζ hΨ k ht'
  have hp1 : Continuous (fun x : ℝ × Phase d × Phase d => Ψ i t (clampT Tst x.1) x.2.1) :=
    (htr i).comp (continuous_fst.prodMk continuous_snd.fst)
  have hp2 : Continuous (fun x : ℝ × Phase d × Phase d => Ψ j t (clampT Tst x.1) x.2.2) :=
    (htr j).comp (continuous_fst.prodMk continuous_snd.snd)
  have hpair : Continuous (fun p : ℝ × Phase d × Phase d =>
      pairKernel s hq f₀ h χ H φ N side Ψ b i j (clampT Tst p.1) p.2.1 p.2.2) :=
    pair_continuous hΨ hb (ht'.1.trans ht'.2) i j hg hχ hχ0 hH hb' hφ hsupp
  have hF : Continuous F := hpair.comp (continuous_fst.prodMk (hp1.prodMk hp2))
  let w := fun k => a k - refAcc s hq f₀ ζ N side Ψ k t (Y t k).1
  let X : ℝ → Phase d × Phase d := fun r => (Ψ i r t (Y r i),Ψ j r t (Y r j))
  have hXi : HasDerivWithinAt (fun r => Ψ i r t (Y r i)) ((0,w i) : Phase d) (Icc (0:ℝ) T) t :=
    pulled_deriv hd hs hsd hb hζ hΨ i hT ht (hY i)
  have hXj : HasDerivWithinAt (fun r => Ψ j r t (Y r j)) ((0,w j) : Phase d) (Icc (0:ℝ) T) t :=
    pulled_deriv hd hs hsd hb hζ hΨ j hT ht (hY j)
  have hX : HasDerivWithinAt X (((0,w i) : Phase d),((0,w j) : Phase d)) (Icc (0:ℝ) T) t :=
    hXi.prodMk hXj
  have hXt : X t = (Y t i,Y t j) := by unfold X; rw [hΨ.flow_id i _ ht',hΨ.flow_id j _ ht']; rfl
  have hsum (r) (hr : r ∈ Icc (0:ℝ) T) (v) (hv : v ∈ uIcc 0 τ) : r+v ∈ Icc (0:ℝ) Tst := by
    rw [uIcc_of_le hτ.le] at hv
    exact ⟨add_nonneg hr.1 hv.1, (add_le_add hr.2 hv.2).trans hTT⟩
  let U := fun p : Phase d × Phase d => avgU s hq f₀ h χ H φ N side Ψ b i j t p.1 p.2
  have hU : (fun p => ∫ v in (0:ℝ)..τ, (1-v/τ)*F (t+v,p)) = U := by
    funext p; unfold U avgU
    refine intervalIntegral.integral_congr fun v hv => ?_
    unfold F transKernel
    rw [clampT_of_mem (hsum t ht v hv)]
  have hL : HasFDerivAt (fun p => ∫ v in (0:ℝ)..τ, (1-v/τ)*F (t+v,p))
      (fderiv ℝ U (Y t i,Y t j)) (X t) := by rw [hU,hXt]; exact hdiff.hasFDerivAt
  have hA := moving_triangle (E := Phase d × Phase d) (T := T) (F := F) (τ := τ)
    (t := t) (X := X) (w := (((0,w i) : Phase d),((0,w j) : Phase d)))
    (L := fderiv ℝ U (Y t i,Y t j)) hF hτ ht hX hL
  have hV : τ⁻¹ * (∫ v in (0:ℝ)..τ, F (t+v,X t)) =
      avgV s hq f₀ h χ H φ N side Ψ b i j t (Y t i) (Y t j) := by
    unfold avgV; rw [hXt]; congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    unfold F transKernel
    rw [clampT_of_mem (hsum t ht v hv)]
  have hP : F (t,X t) = pairKernel s hq f₀ h χ H φ N side Ψ b i j t (Y t i) (Y t j) := by
    unfold F; rw [hXt,clampT_of_mem ht',hΨ.flow_id i _ ht',hΨ.flow_id j _ ht']; rfl
  have heq (r) (hr : r ∈ Icc (0:ℝ) T) :
      avgU s hq f₀ h χ H φ N side Ψ b i j r (Y r i) (Y r j) =
        ∫ v in (0:ℝ)..τ, (1-v/τ)*F (r+v,X r) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    have hv' := hsum r hr v hv
    have hc (k) : Ψ k t (r+v) (Ψ k r t (Y r k)) = Ψ k r (r+v) (Y r k) :=
      congrFun (hΨ.flow_comp k r (hsub hr) t ht' _ hv') _
    unfold F X transKernel
    rw [clampT_of_mem hv',hc,hc]
  have hS : (fun v => U (Y t i,((Y t j).1,v))) =
      fun v => avgU s hq f₀ h χ H φ N side Ψ b j i t ((Y t j).1,v) (Y t i) := by
    funext v
    simp only [U,avgU,transKernel,pairKernel,add_comm]
  rw [hV,hP,pair_gradient (U := U) hdiff,hS] at hA
  exact hA.congr heq (heq t ht)
#print axioms chain_avgU
