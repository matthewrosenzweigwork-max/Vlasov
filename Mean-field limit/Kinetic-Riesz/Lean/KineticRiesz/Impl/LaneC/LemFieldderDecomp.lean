module

public import KineticRiesz.Impl.LaneC.LemFieldderMeanZeroD
public import KineticRiesz.Frozen.LaneC.Sec2.Ushift

/-!
# lem:fieldder, decomposition `P_i = (N-1)⁻¹ Σ_{k≠i,j} P_{ik}` (l.2198-2199)

"Write `P_i = (N-1)^{-1} Σ_{k≠i,j} P_{ik}`, including the centering in each summand."
Second range: `U_i^{ij} = (N-1)⁻¹ Σ_k PikU(z_i, z_k)` (`Ushift_eq_sum`); third range:
`E_i^{ij}(u)/τ = (N-1)⁻¹ Σ_k PikE(z_i, z_k)` (`Eshift_div_eq_sum`). The time integral and the finite
sum commute because every summand is continuous in time on the window.
Consumers: steps A1-A3 of lem:fieldder (l.2253-2374).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Interval

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.ShiftsAux

variable {d : ℕ}

/-- `w ↦ L♮_w(z(w), z'(w))` along the flow is continuous on `[0,T]`. -/
theorem Lsharp_flow_continuousOn (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N δ H α t : ℝ) (z z' : Phase d) :
    ContinuousOn (fun w' => Lsharp K χ r₀ M N δ H α (f w') (flowAt Zf w' t z) (flowAt Zf w' t z'))
      (Icc 0 (T : ℝ)) := by
  obtain ⟨-, hfl, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hLc := Lsharp_joint_continuousOn hd hs hK2 hKb hχ hf₀ hsol hr₀ hM N δ H α
  have hg : Continuous fun w' : ℝ => (w', (flowAt Zf w' t z, flowAt Zf w' t z')) :=
    continuous_id.prodMk
      ((hfl.comp' (continuous_id.prodMk (continuous_const.prodMk continuous_const))).prodMk
        (hfl.comp' (continuous_id.prodMk (continuous_const.prodMk continuous_const))))
  exact (hLc.comp hg.continuousOn fun w' hw' => ⟨hw', mem_univ _⟩).congr fun w' _ => rfl

/-- Second range: `U_i^{ij} = (N-1)⁻¹ Σ_{k≠i,j} P_{ik}` with `P_{ik} = PikU(z_i, z_k)`. -/
theorem Ushift_eq_sum (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (δ : ℝ) {H : ℝ} (hH : 0 ≤ H) (α : ℝ) {N : ℕ}
    (Z : Config d N) (i j : Fin N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Ushift K χ r₀ M δ H α f Zf Finset.univ Z i j t =
      ((N : ℝ) - 1)⁻¹ • ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
        PikU K χ r₀ M N δ H α f Zf t (Z i) (Z k) := by
  have ht₀ : max (t - H) 0 ≤ t := max_le (by linarith) ht.1
  have hsub : [[max (t - H) 0, t]] ⊆ Icc 0 (T : ℝ) := by
    rw [uIcc_of_le ht₀]; exact Icc_subset_Icc (le_max_right _ _) ht.2
  have hint : ∀ k ∈ Finset.univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j),
      IntervalIntegrable (fun w' => (1 - (t - w') / H) •
        Lsharp K χ r₀ M N δ H α (f w') (flowAt Zf w' t (Z i)) (flowAt Zf w' t (Z k)))
        volume (max (t - H) 0) t := fun k _ =>
    (((continuous_const.sub ((continuous_const.sub continuous_id).div_const H)).continuousOn).smul
      ((Lsharp_flow_continuousOn hd hK2 hs hKb hr hχ hw hf₀ hsol hZ hr₀ hM (N : ℝ) δ H α t
        (Z i) (Z k)).mono hsub)).intervalIntegrable
  unfold Ushift Bfield PikU
  rw [← intervalIntegral.integral_finsetSum hint, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun w' _ => ?_
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm]

/-- Third range: `E_i^{ij}(u)/τ = (N-1)⁻¹ Σ_{k≠i,j} P_{ik}` with `P_{ik} = PikE(z_i, z_k)`. -/
theorem Eshift_div_eq_sum (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (δ H α : ℝ) {N : ℕ}
    (Z : Config d N) (i j : Fin N) {t u : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (htT : t ≤ T) :
    (t - u)⁻¹ • Eshift K χ r₀ M δ H α f Zf Finset.univ Z i j t u =
      ((N : ℝ) - 1)⁻¹ • ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
        PikE K χ r₀ M N δ H α f Zf t u (Z i) (Z k) := by
  obtain ⟨-, hfl, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨hJ, -⟩ := velJacAt_props hd hK2 hs hKb hr hw hsol hZ u
  have hsub : [[u, t]] ⊆ Icc 0 (T : ℝ) := by
    rw [uIcc_of_le hut]; exact Icc_subset_Icc hu htT
  have hJc : Continuous fun w' : ℝ => velJacAt Zf u w' (flowAt Zf w' t (Z i)) :=
    hJ.comp' (continuous_id.prodMk
      (hfl.comp' (continuous_id.prodMk (continuous_const.prodMk continuous_const))))
  have hint : ∀ k ∈ Finset.univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j),
      IntervalIntegrable (fun w' => velJacAt Zf u w' (flowAt Zf w' t (Z i))
        (Lsharp K χ r₀ M N δ H α (f w') (flowAt Zf w' t (Z i)) (flowAt Zf w' t (Z k))))
        volume u t := fun k _ =>
    (hJc.continuousOn.clm_apply
      ((Lsharp_flow_continuousOn hd hK2 hs hKb hr hχ hw hf₀ hsol hZ hr₀ hM (N : ℝ) δ H α t
        (Z i) (Z k)).mono hsub)).intervalIntegrable
  rw [Eshift_eq_velJac hd hK2 hs hKb hr hw hsol hZ]
  unfold Bfield PikE
  simp only [map_smul, map_sum, ContinuousLinearMap.smul_apply]
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_finsetSum hint, Finset.smul_sum,
    ← Finset.sum_neg_distrib, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_smul]
  module

end KineticRiesz.Impl.LaneC.LemFieldderAux
