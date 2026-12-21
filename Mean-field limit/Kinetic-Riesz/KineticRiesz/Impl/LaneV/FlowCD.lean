module

public import KineticRiesz.Impl.LaneV.FlowV8c
public import KineticRiesz.Impl.LaneV.FlowSepThickC
public import KineticRiesz.Impl.LaneV.FlowSepC
public import KineticRiesz.Impl.LaneG.FailFiv5LowerSplit

/-!
# [FLOW-CD] node V9: `FlowCDP` (CHARTPKG_SPLIT parts (c)+(d)) (lane V)

`flowCDP_holds d : FlowCDP d` for the staged `KineticRiesz.Impl.LaneG.FailEnt.ChartPkgSplit.FlowCDP` (frozen statement,
unchanged; PRD-82 FIT NOTE). `K'`, `ε₀`, `p₁` come from `exists_Kprime`; `U` is the `(2n)^-4` thickening of `fiv5S`
(open, contains `fiv5S`). `thick_sub_SEc` maps `U` into `fiv5SEc … K' (R + 1)` through `fiv5InE`; there the exact motion
exists (`chart_motion_E`) and `fiv5F` is `C²` (`contDiffAt_fiv5F_of_cf`), and V8-c bounds `D² fiv5Out` by `N^b`.
Since `fiv5F = OutE⁻¹ ∘ fiv5Out ∘ InE` with fixed linear maps, `‖D² fiv5F‖ ≤ ‖OutE⁻¹‖ ‖InE‖² N^b ≤ N^(b+1)` eventually.
UNCONDITIONAL. Author V.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneV.FlowCD

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG
open KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneV KineticRiesz.Impl.LaneV.FlowCDSplit
open KineticRiesz.Impl.LaneG.FailEnt.ChartPkgSplit

/-- **[FLOW-CD] (c)+(d)** (V9). -/
theorem flowCDP_holds (d : ℕ) : FlowCDP d := by
  intro hd lam hlam k hk K hK hKdom R δa _hδa
  obtain ⟨K', hK', hK'dom, hKK', ε₀, hε₀, p₁, hp₁, hp, hK'm⟩ := exists_Kprime hK hKdom
  obtain ⟨Cst, -, N₀, hM⟩ := chart_motion_E hd hlam hK' hK'dom (R + 1)
  obtain ⟨b, hb⟩ := v8c_holds d hd lam hlam k hk K' hK' hK'dom (R + 1)
  set Oi : Fiv5Out d k →L[ℝ] (Fin (2 * d * k) → ℝ) :=
    ((fiv5OutE d k hk).symm : Fiv5Out d k →L[ℝ] (Fin (2 * d * k) → ℝ)) with hOi
  set Ie : (Fin (2 * d * k) → ℝ) →L[ℝ] Fiv5In d k :=
    ((fiv5InE d k hk : (Fin (2 * d * k) → ℝ) ≃L[ℝ] Fiv5In d k) : (Fin (2 * d * k) → ℝ) →L[ℝ] Fiv5In d k) with hIe
  set Cn := ‖Oi‖ * ‖Ie‖ ^ 2 with hCn
  have hCn0 : 0 ≤ Cn := by positivity
  refine ⟨b + 1, ?_⟩
  filter_upwards [thick_sub_SEc hd hk hKdom hKK' hε₀ hp₁ hp hK'm R δa, hb, eventually_ge_atTop (N₀ + 1),
    eventually_ge_atTop ⌈Cn⌉₊] with n hthick hbn hn hnC
  intro hkn l hl σ hσ ρ pr pat
  have hn0 : 0 < n := by omega
  have hX0 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * n by omega)
  have hr : (0 : ℝ) < (((2 * n : ℕ) : ℝ)) ^ (-(4 : ℝ)) := by positivity
  have hCX : Cn ≤ ((2 * n : ℕ) : ℝ) := by
    have h1 : Cn ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnC)
    have h2 : (n : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  have hdata : ∀ x ∈ Metric.thickening ((((2 * n : ℕ) : ℝ)) ^ (-(4 : ℝ))) (fiv5S hk l σ ρ pr K R δa),
      fiv5InE d k hk x ∈ fiv5SEc l σ ρ pr K' (R + 1) ∧
      ContDiffAt ℝ 2 (fiv5Out lam 1000 hkn hk l σ ρ pr pat) (fiv5InE d k hk x) := fun x hx => by
    have hEc := hthick l σ hσ ρ pr x hx
    have hE := fiv5SEc_subset _ _ _ _ _ _ hEc
    obtain ⟨xs, hxs, -, -⟩ := hM n (by omega) hn0 k l σ ρ pr (fiv5InE d k hk x) hE
    exact ⟨hEc, contDiffAt_fiv5Out_of_end hkn hk l σ ρ pr pat
      (contDiffAt_chartEnd_of_cf hlam hn0 l hσ ρ pr hE.2.2.2.1 hE.2.2.2.2.1 hE.2.2.2.2.2.1 hxs)⟩
  have hF : fiv5F lam 1000 hkn hk l σ ρ pr pat = Oi ∘ (fiv5Out lam 1000 hkn hk l σ ρ pr pat ∘ fiv5InE d k hk) := rfl
  have hC2 : ∀ x ∈ Metric.thickening ((((2 * n : ℕ) : ℝ)) ^ (-(4 : ℝ))) (fiv5S hk l σ ρ pr K R δa),
      ContDiffAt ℝ 2 (fiv5F lam 1000 hkn hk l σ ρ pr pat) x := fun x hx => by
    rw [hF]
    exact Oi.contDiff.contDiffAt.comp x ((hdata x hx).2.comp x (fiv5InE d k hk).contDiff.contDiffAt)
  refine ⟨_, Metric.isOpen_thickening, Metric.self_subset_thickening hr _, subset_rfl,
    fun x hx => (hC2 x hx).contDiffWithinAt, fun x hx => ?_⟩
  obtain ⟨hEc, hO⟩ := hdata x hx
  have hOI : ContDiffAt ℝ 2 (fiv5Out lam 1000 hkn hk l σ ρ pr pat ∘ fiv5InE d k hk) x :=
    hO.comp x (fiv5InE d k hk).contDiff.contDiffAt
  rw [hF]
  refine (Oi.norm_iteratedFDeriv_comp_left hOI le_rfl).trans ?_
  haveI hBS : IsBoundedSMul ℝ (Fiv5In d k) := NormedSpace.toIsBoundedSMul
  haveI : ContinuousSMul ℝ (Fiv5In d k) := IsBoundedSMul.continuousSMul
  have e2 := (fiv5InE d k hk).iteratedFDerivWithin_comp_right (fiv5Out lam 1000 hkn hk l σ ρ pr pat)
    uniqueDiffOn_univ (mem_univ (fiv5InE d k hk x)) 2
  simp only [preimage_univ, iteratedFDerivWithin_univ] at e2
  rw [e2]
  have h3 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ 2 (fiv5Out lam 1000 hkn hk l σ ρ pr pat) (fiv5InE d k hk x)) (fun _ : Fin 2 => Ie)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h3
  have hD := hbn hkn l hl σ hσ ρ pr pat (fiv5InE d k hk x) hEc
  have hD0 : 0 ≤ ‖iteratedFDeriv ℝ 2 (fiv5Out lam 1000 hkn hk l σ ρ pr pat) (fiv5InE d k hk x)‖ := norm_nonneg _
  have hXb0 : 0 ≤ ((2 * n : ℕ) : ℝ) ^ b := by positivity
  calc ‖Oi‖ * ‖(iteratedFDeriv ℝ 2 (fiv5Out lam 1000 hkn hk l σ ρ pr pat) (fiv5InE d k hk x)).compContinuousLinearMap
        fun _ => Ie‖
      ≤ ‖Oi‖ * (‖iteratedFDeriv ℝ 2 (fiv5Out lam 1000 hkn hk l σ ρ pr pat) (fiv5InE d k hk x)‖ * ‖Ie‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    _ = Cn * ‖iteratedFDeriv ℝ 2 (fiv5Out lam 1000 hkn hk l σ ρ pr pat) (fiv5InE d k hk x)‖ := by rw [hCn]; ring
    _ ≤ Cn * ((2 * n : ℕ) : ℝ) ^ b := mul_le_mul_of_nonneg_left hD hCn0
    _ ≤ ((2 * n : ℕ) : ℝ) * ((2 * n : ℕ) : ℝ) ^ b := mul_le_mul_of_nonneg_right hCX hXb0
    _ = ((2 * n : ℕ) : ℝ) ^ (b + 1) := by rw [Real.rpow_add_one hX0.ne']; ring

end KineticRiesz.Impl.LaneV.FlowCD
