module
public import KineticRiesz.Pro.MainCMidFTC
public import KineticRiesz.Pro.MainCMidSwap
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


noncomputable def pairAggr (I : Finset (Fin N)) (F : Fin N → Fin N → ℝ) : ℝ :=
  ((N:ℝ)-1)⁻¹ * ∑ i ∈ I, ∑ j ∈ I.filter (fun j => j ≠ i), F i j

theorem pairAggr_swap (I : Finset (Fin N)) (F : Fin N → Fin N → ℝ) :
    pairAggr I (fun i j => F j i) = pairAggr I F := by
  simp only [pairAggr, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [ne_comm]

theorem pairAggr_sub (I : Finset (Fin N)) (F G : Fin N → Fin N → ℝ) :
    pairAggr I (fun i j => F i j - G i j) = pairAggr I F - pairAggr I G := by
  simp only [pairAggr, Finset.sum_sub_distrib, mul_sub]

theorem pairAggr_integral {l r : ℝ} (hlr : l ≤ r) (I : Finset (Fin N))
    {F : ℝ → Fin N → Fin N → ℝ} (hf : ∀ i j, ContinuousOn (fun u => F u i j) (Icc l r)) :
    (∫ u in l..r, pairAggr I (F u)) = pairAggr I (fun i j => ∫ u in l..r, F u i j) := by
  simp only [pairAggr,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_finsetSum fun j _ => (hf _ j).intervalIntegrable_of_Icc hlr]
  · intro i _
    exact (continuousOn_finsetSum _ (fun j _ => hf i j)).intervalIntegrable_of_Icc hlr

theorem pairAggr_FTC {l r : ℝ} (hlr : l ≤ r) (I : Finset (Fin N))
    {W G : ℝ → ℝ → Fin N → Fin N → ℝ}
    (hW : ∀ a i j, ContinuousOn (fun u => W a u i j) (Icc l r))
    (hG : ∀ i j, ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2 i j) (Icc (0:ℝ) 1 ×ˢ Icc l r))
    (hd : ∀ a, ∀ u ∈ Icc l r, ∀ i j, HasDerivAt (fun b => W b u i j) (G a u i j) a) :
    pairAggr I (fun i j => ∫ u in l..r, W 1 u i j) -
    pairAggr I (fun i j => ∫ u in l..r, W 0 u i j) =
    ∫ a in (0:ℝ)..1, pairAggr I (fun i j => ∫ u in l..r, G a u i j) := by
  rw [←pairAggr_integral hlr I (F := W 1) (hW 1), ←pairAggr_integral hlr I (F := W 0) (hW 0)]
  refine (integrated_FTC (W := fun a u => pairAggr I (W a u))
    (G := fun a u => pairAggr I (G a u)) hlr ?_ ?_ ?_).trans ?_
  · intro a
    exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => hW a i j)
  · exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => hG i j)
  · intro a u hu
    exact (HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum
      (fun j _ => hd a u hu i j))).const_mul _
  · refine intervalIntegral.integral_congr fun a ha =>
      pairAggr_integral hlr I (F := G a) fun i j => (hG i j).comp
        (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨?_,hu⟩)
    simpa [uIcc_of_le zero_le_one] using ha

#print axioms pairAggr_FTC
end KineticRiesz.Pro.MainC
