import Mathlib
import TerminalFieldCoulomb.Recovery.TransferPrep
import TerminalFieldCoulomb.Hierarchy.Acceptance
import TerminalFieldCoulomb.Frozen.ParticlePath
import TerminalFieldCoulomb.Frozen.IsGlobalCollisionFreeSolution
import TerminalFieldCoulomb.Glassey.Analytic.FieldC1

/-!
# `rec_transfer_generic`: the deterministic bound `D_N^* ≤ C_T N (1 + sup H_N)` (the corresponding source passage)

For every exact path (a.s.) and a continuous reference map `Φ'` (the deterministic characteristic
`Φ⁰` is one), the mean squared sup-distance between the particle paths and `Φ'(Z_i(0))` is at most
`N c₁ (1 + sup_{s ≤ T} H_N(s))`, with `c₁` depending only on `T` and the bounds on the
compact support / on `Φ'` over the support, using `|vᵢ|² ≤ 2 N H_N` and integration in time.
-/

namespace TerminalFieldCoulomb.Recovery

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Hierarchy
  TerminalFieldCoulomb.Existence

/-- Bounds on the compact support and on `Φ'` over it. -/
theorem exists_support_bounds {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {T : ℝ}
    {Φ' : Phase → PathSpace T} (hΦ : Continuous Φ') :
    ∃ BX B0 : ℝ, 0 ≤ BX ∧ 0 ≤ B0 ∧ (∀ z ∈ tsupport f₀, ‖z‖ ≤ BX) ∧
      ∀ z ∈ tsupport f₀, ∀ s, ‖Φ' z s‖ ≤ B0 := by
  have hK : IsCompact (tsupport f₀) := hf₀.2.2.1.isCompact
  obtain ⟨BX, hBX⟩ := hK.isBounded.subset_closedBall (0 : Phase)
  obtain ⟨B0, hB0⟩ := (hK.image hΦ).isBounded.subset_closedBall (0 : PathSpace T)
  refine ⟨max BX 0, max B0 0, le_max_right _ _, le_max_right _ _, fun z hz => ?_, fun z hz s => ?_⟩
  · have := hBX hz
    rw [mem_closedBall_zero_iff] at this
    exact this.trans (le_max_left _ _)
  · have := hB0 ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at this
    exact (ContinuousMap.norm_coe_le_norm (Φ' z) s).trans (this.trans (le_max_left _ _))

/-- The real-number core of the bound. -/
theorem phase_dist_sq_le {N : ℕ} (hN : 1 ≤ N) {T BX B0 S M : ℝ} (_hT : 0 ≤ T) (_hBX : 0 ≤ BX)
    (hB0 : 0 ≤ B0) (hS : 0 ≤ S) (hM0 : 0 ≤ M) (hM : M ^ 2 = 2 * N * S) {x v : Space} {z : Phase}
    (hx : ‖x‖ ≤ BX + T * M) (hv : ‖v‖ ≤ M) (hz : ‖z‖ ≤ B0) :
    dist (phase x v) z ^ 2 ≤ N * (4 * BX ^ 2 + 8 * T ^ 2 + 4 + 2 * B0 ^ 2) * (1 + S) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : ‖phase x v‖ ^ 2 = ‖x‖ ^ 2 + ‖v‖ ^ 2 := Glassey.Analytic.norm_phase_sq x v
  have h2 : ‖x‖ ^ 2 ≤ 2 * BX ^ 2 + 2 * T ^ 2 * M ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg x) hx 2
    nlinarith [sq_nonneg (BX - T * M)]
  have h3 : ‖v‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
  have h4 : dist (phase x v) z ≤ ‖phase x v‖ + B0 := by
    rw [dist_eq_norm]; exact (norm_sub_le _ _).trans (by linarith)
  have h5 : dist (phase x v) z ^ 2 ≤ 2 * ‖phase x v‖ ^ 2 + 2 * B0 ^ 2 := by
    have := pow_le_pow_left₀ dist_nonneg h4 2
    nlinarith [sq_nonneg (‖phase x v‖ - B0)]
  have h6 : 0 ≤ T ^ 2 := sq_nonneg T
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hN1) hS) (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sq_nonneg BX)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) h6)) (add_nonneg (by norm_num : (0:ℝ) ≤ 4) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg B0)))), mul_nonneg (sub_nonneg.2 hN1) (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sq_nonneg BX)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg B0))), mul_nonneg (mul_nonneg (sub_nonneg.2 hN1) hS) (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) h6) (by norm_num : (0:ℝ) ≤ 4)), sq_nonneg BX, sq_nonneg B0, mul_nonneg hS h6, mul_nonneg hS (sq_nonneg BX), mul_nonneg hS (sq_nonneg B0)]


section Path

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} {f₀ : Phase → ℝ}
  {X₀ V₀ : Ω → Fin N → Space} {W : Fin N → ℝ≥0 → Ω → Space}

/-- **`D_N^* ≤ C_T N (1 + sup_s H_N(s))`** (the corresponding source passage), almost surely, for every frozen solution. -/
theorem ae_D_le [IsProbabilityMeasure P] (hL : IsStandardLaunch P N f₀ X₀ V₀ W)
    (hf₀ : IsAdmissibleDatum f₀) (hN : 1 ≤ N) {ν : ℝ} {X V : ℝ≥0 → Ω → Fin N → Space}
    (hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V) {T : ℝ} (hT : 0 ≤ T)
    {Φ' : Phase → PathSpace T} {BX B0 : ℝ} (hBX0 : 0 ≤ BX) (hB00 : 0 ≤ B0)
    (hBX : ∀ z ∈ tsupport f₀, ‖z‖ ≤ BX) (hB0 : ∀ z ∈ tsupport f₀, ∀ s, ‖Φ' z s‖ ≤ B0) :
    ∀ᵐ ω ∂P, (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (particlePath T X V hS.2.1 ω i)
        (Φ' (phase (X₀ ω i) (V₀ ω i))) ^ 2 ≤
      ENNReal.ofReal (N * (4 * BX ^ 2 + 8 * T ^ 2 + 4 + 2 * B0 ^ 2)) *
        (1 + ⨆ t ∈ Icc (0 : ℝ) T, ENNReal.ofReal
          (pairEnergy coulombPotential N (X t.toNNReal ω, V t.toNNReal ω))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set c₁ : ℝ := 4 * BX ^ 2 + 8 * T ^ 2 + 4 + 2 * B0 ^ 2 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  filter_upwards [ae_mem_tsupport hL hf₀, hS.2.2.1, hS.2.2.2.2] with ω hsupp h0 hint
  set Hs := ⨆ t ∈ Icc (0 : ℝ) T, ENNReal.ofReal
    (pairEnergy coulombPotential N (X t.toNNReal ω, V t.toNNReal ω)) with hHs
  by_cases hTop : Hs = ⊤
  · rw [hTop, add_top, ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hHle : ∀ s ∈ Icc (0 : ℝ) T,
      pairEnergy coulombPotential N (X s.toNNReal ω, V s.toNNReal ω) ≤ Hs.toReal := by
    intro s hs
    rw [← ENNReal.ofReal_le_iff_le_toReal hTop]
    exact le_iSup₂ (f := fun t (_ : t ∈ Icc (0 : ℝ) T) => ENNReal.ofReal
      (pairEnergy coulombPotential N (X t.toNNReal ω, V t.toNNReal ω))) s hs
  set S := Hs.toReal with hSdef
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  set M := Real.sqrt (2 * N * S) with hMdef
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hM2 : M ^ 2 = 2 * N * S := Real.sq_sqrt (by positivity)
  have hv : ∀ s ∈ Icc (0 : ℝ) T, ∀ i, ‖V s.toNNReal ω i‖ ≤ M := by
    intro s hs i
    have h := norm_vel_sq_le_two_mul_pairEnergy hN (X s.toNNReal ω, V s.toNNReal ω) i
    have h2 : ‖V s.toNNReal ω i‖ ^ 2 ≤ 2 * N * S :=
      h.trans (by gcongr; exact hHle s hs)
    exact Real.le_sqrt_of_sq_le h2
  have hterm : ∀ i : Fin N, edist (particlePath T X V hS.2.1 ω i)
      (Φ' (phase (X₀ ω i) (V₀ ω i))) ^ 2 ≤ ENNReal.ofReal (N * c₁ * (1 + S)) := by
    intro i
    have hz := hsupp i
    have hx0 : ‖X₀ ω i‖ ≤ BX :=
      (Glassey.Analytic.norm_le_norm_phase_fst _ _).trans (hBX _ hz)
    have hdist : dist (particlePath T X V hS.2.1 ω i) (Φ' (phase (X₀ ω i) (V₀ ω i))) ≤
        Real.sqrt (N * c₁ * (1 + S)) := by
      rw [ContinuousMap.dist_le (Real.sqrt_nonneg _)]
      intro s
      have hs : (s : ℝ) ∈ Icc (0 : ℝ) T := s.2
      refine Real.le_sqrt_of_sq_le ?_
      have hxint := (hint (s : ℝ).toNNReal i).2.1
      rw [h0.1] at hxint
      have hint_le : ‖∫ u in Icc (0 : ℝ) ((s : ℝ).toNNReal : ℝ), V u.toNNReal ω i‖ ≤
          M * ((s : ℝ).toNNReal : ℝ) := by
        have := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun u : ℝ => V u.toNNReal ω i)
          (s := Icc (0 : ℝ) ((s : ℝ).toNNReal : ℝ)) (C := M) (by simp) (fun u hu => by
            refine hv u ⟨hu.1, hu.2.trans ?_⟩ i
            rw [Real.coe_toNNReal _ hs.1]; exact hs.2)
        simpa [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hs.1, max_eq_left hs.1] using this
      have hx : ‖X (s : ℝ).toNNReal ω i‖ ≤ BX + T * M := by
        rw [hxint]
        calc _ ≤ ‖X₀ ω i‖ + ‖∫ u in Icc (0 : ℝ) ((s : ℝ).toNNReal : ℝ), V u.toNNReal ω i‖ :=
              norm_add_le _ _
          _ ≤ BX + M * ((s : ℝ).toNNReal : ℝ) := add_le_add hx0 hint_le
          _ ≤ BX + T * M := by
              rw [Real.coe_toNNReal _ hs.1, mul_comm]
              gcongr; exact hs.2
      have key := phase_dist_sq_le hN hT hBX0 hB00 hS0 hM0 hM2 hx (hv s hs i)
        (hB0 _ hz s)
      exact key
    rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ Real.sqrt (N * c₁ * (1 + S)) ^ 2 := pow_le_pow_left₀ dist_nonneg hdist 2
      _ = _ := Real.sq_sqrt (by positivity)
  calc (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (particlePath T X V hS.2.1 ω i)
        (Φ' (phase (X₀ ω i) (V₀ ω i))) ^ 2
      ≤ (N : ℝ≥0∞)⁻¹ * ∑ _i : Fin N, ENNReal.ofReal (N * c₁ * (1 + S)) :=
        mul_le_mul_right (Finset.sum_le_sum fun i _ => hterm i) _
    _ = ENNReal.ofReal (N * c₁ * (1 + S)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (by exact_mod_cast hN0.ne') (ENNReal.natCast_ne_top N), one_mul]
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by norm_num) hS0,
          ENNReal.ofReal_one, hSdef, ENNReal.ofReal_toReal hTop]

end Path

end TerminalFieldCoulomb.Recovery
