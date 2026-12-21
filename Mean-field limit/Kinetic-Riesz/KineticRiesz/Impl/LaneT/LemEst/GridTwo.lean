module

public import KineticRiesz.Impl.LaneT.LemEst.VelGrid
public import KineticRiesz.Impl.LaneA.LemEstFlowMP
public import KineticRiesz.Impl.LaneA.LemEstTC2
public import KineticRiesz.Impl.LaneA.LemEstPair
public import KineticRiesz.Impl.LaneF.DyadicMeans
public import KineticRiesz.Impl.LaneF.DyadicBounds
public import KineticRiesz.Impl.LaneF.EstBasic
public import KineticRiesz.Impl.LaneF.TwoTime
public import KineticRiesz.Impl.LaneF.TimeAvg

/-!
# lem:est LE-14c (helper S2, author T; reviewer QB): eq:gridtwo for the transported flows (one trajectory fixed)

Source l.4135-4161.  `compFlow_gridtwo` is the statement `Workers/T/notes/LE14c_STATEMENT.lean.txt` (sha256
a64a650380b437acc6b522da0600e682b2337f7ba305dfccbd6114c36231b81b, fit confirmed by A).

Proof: `u ≤ u'` by symmetry.  Change variables to the time `t+u` (`LemEstFlowMP.compFlow_measurePreserving`,
`flow_comp`; the set is measurable since `compDens`, `Ψ`, `gridDist` are continuous), fibre over the position `x`:
for each `x` with `D(x, p_u) ≤ 2b` the velocity fibre has measure `≤ C kerMin_p ((u'-u)/b)` by
`VelGrid.compFlow_vel_grid` (for `u = u'`: the volume of the velocity ball), and the positions with `D(x,p_u) ≤ 2b` have
measure `≤ C b^p` by F's `volume_gridDist_le` (the positions of the positivity sets lie in the compact `K` of TC-2).
Provenance: A `LemEstTC2.compFlow_tc2`, `LemEstFlowMP.compFlow_measurePreserving`, `LemEst.gridDist_comm`; F `volume_gridDist_le`,
`planeRadius_sub_le`, `lipschitzWith_gridDist`, `kerMin`; T `compFlow_vel_grid`.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneT.LemEst

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA

variable {d : ℕ}

theorem planeRadius_le_norm' (q : ℕ) (hq : 2 * q ≤ d) (j : Fin q) (x : Pos d) :
    planeRadius q hq j x ≤ ‖x‖ := by
  have h := planeRadius_sub_le q hq j x 0
  have h0 : planeRadius q hq j (0 : Pos d) = 0 := by simp [planeRadius]
  rw [h0, sub_zero, sub_zero] at h
  exact (le_abs_self _).trans h

theorem continuous_gridDist_left (q : ℕ) (hq : 2 * q ≤ d) (p : Pos d) :
    Continuous (fun x : Pos d => gridDist q hq x p) := by
  have h1 : Continuous (fun y : Pos d × Pos d => gridDist q hq y.1 y.2) :=
    (lipschitzWith_gridDist q hq).continuous
  have hg : Continuous fun x : Pos d => ((x, p) : Pos d × Pos d) :=
    Continuous.prodMk continuous_id continuous_const
  have := h1.comp hg
  simpa only [Function.comp_def] using this

theorem kerMin_zero' (p : ℝ) : kerMin p 0 = 1 := by simp [kerMin]

theorem kerMin_sub_swap (p u u' b : ℝ) : kerMin p ((u - u') / b) = kerMin p ((u' - u) / b) := by
  unfold kerMin
  rw [show (u - u') / b = -((u' - u) / b) by ring, abs_neg]

theorem compFlow_gridtwo (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i j : Fin (nG N), ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u u' : ℝ, 0 ≤ u → 0 ≤ u' → t + u ≤ Tst → t + u' ≤ Tst →
      |u' - u| ≤ r₀ → ∀ b : ℝ, 0 < b → b ≤ 1 / 2 →
      ∀ z' : Phase d, compDens f₀ Ψ j t z' ≠ 0 →
        volume {z : Phase d | compDens f₀ Ψ i t z ≠ 0 ∧
            gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b ∧
            gridDist q hq (Ψ i t (t + u') z).1 (Ψ j t (t + u') z').1 ≤ 2 * b} ≤
          ENNReal.ofReal (C * b ^ (((d - q : ℕ) : ℝ)) * kerMin (((d - q : ℕ) : ℝ)) ((u' - u) / b)) := by

  intro Tst hTT hTst ζ hζ
  by_cases hT0 : 0 ≤ Tst
  swap
  · exact ⟨1, one_pos, 0, le_rfl, 0, fun N _ Ψ _ i j t ht => absurd (ht.1.trans ht.2) hT0⟩
  have hd1 : 1 ≤ d := by omega
  have hsd1 : s + 1 < (d : ℝ) := by linarith
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hT0⟩
  have hf₀ : Continuous f₀ := (bump_contDiff hbump (n := 0)).continuous
  obtain ⟨K, δ, Rb, M, B, e, N₁, hKc, hδ, hK, -, hTC⟩ := LemEstTC2.compFlow_tc2 d q s hd hs0 hs hq hp horb hextra β η lam
    A A' A'' R θ nG side hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨RK, hRK⟩ := hKc.isBounded.exists_norm_le
  obtain ⟨Rp, hRp⟩ : ∃ Rp : ℝ, Rp = max RK 0 := ⟨_, rfl⟩
  have hRp0 : 0 ≤ Rp := by rw [hRp]; exact le_max_right _ _
  obtain ⟨Rb', hRb'⟩ : ∃ Rb' : ℝ, Rb' = max Rb 0 := ⟨_, rfl⟩
  have hRb'0 : 0 ≤ Rb' := by rw [hRb']; exact le_max_right _ _
  obtain ⟨r₀, hr₀, C₁, hC₁, N₂, hvel⟩ := compFlow_vel_grid d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ
    nG side hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ δ Rb' Rp hδ hRb'0 hRp0
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = max C₁ (volume (Metric.closedBall (0 : Pos d) Rb')).toReal := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; exact le_max_of_le_left hC₁
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (4 * Real.pi * (Rp + 1)) ^ q * 2 ^ (d - 2 * q) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  obtain ⟨CY, hCY⟩ : ∃ CY : ℝ, CY = Y * 2 ^ (d - q) := ⟨_, rfl⟩
  have hCY0 : 0 ≤ CY := by rw [hCY]; positivity
  refine ⟨r₀, hr₀, C₂ * CY, by positivity, max N₁ N₂, fun N hN Ψ hΨ i j t ht u u' hu hu' htu htu' hr b hb hb2
    z' hz' => ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : N₂ ≤ N := (le_max_right _ _).trans hN
  have hmp := LemEstFlowMP.compFlow_measurePreserving hd1 hs0 hsd1 hbump hζ hΨ
  have hsup : ∀ l, ∀ τ ∈ Icc (0 : ℝ) Tst, ∀ y : Phase d, compDens f₀ Ψ l τ y ≠ 0 → y.1 ∈ K ∧ ‖y‖ ≤ Rb :=
    fun l τ hτ y hy => ((hTC N hN1 Ψ hΨ l).1 τ hτ).1 y hy
  have hcd : ∀ l, ∀ τ ∈ Icc (0 : ℝ) Tst, ∀ σ ∈ Icc (0 : ℝ) Tst, ∀ y : Phase d,
      compDens f₀ Ψ l σ (Ψ l τ σ y) = compDens f₀ Ψ l τ y := fun l τ hτ σ hσ y =>
    congrArg f₀ (congrFun (hΨ.flow_comp l τ hτ σ hσ 0 h0T) y)
  have hpos : ∀ τ ∈ Icc (0 : ℝ) Tst, ∀ k : Fin q, planeRadius q hq k (Ψ j t τ z').1 ≤ Rp := by
    intro τ hτ k
    have hz'τ : compDens f₀ Ψ j τ (Ψ j t τ z') ≠ 0 := by rw [hcd j t ht τ hτ]; exact hz'
    have := (hRK _ (hsup j τ hτ _ hz'τ).1)
    exact ((planeRadius_le_norm' q hq k _).trans this).trans (by rw [hRp]; exact le_max_left _ _)
  -- the estimate for `u ≤ u'`
  have key : ∀ u u' : ℝ, 0 ≤ u → u ≤ u' → t + u' ≤ Tst → u' - u ≤ r₀ →
      volume {z : Phase d | compDens f₀ Ψ i t z ≠ 0 ∧
        gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b ∧
        gridDist q hq (Ψ i t (t + u') z).1 (Ψ j t (t + u') z').1 ≤ 2 * b} ≤
      ENNReal.ofReal (C₂ * CY * b ^ (((d - q : ℕ) : ℝ)) * kerMin (((d - q : ℕ) : ℝ)) ((u' - u) / b)) := by
    intro u u' hu hle htu' hru'
    have htu : t + u ≤ Tst := by linarith
    have hu0t : t + u ∈ Icc (0 : ℝ) Tst := ⟨by linarith [ht.1], htu⟩
    have hu'0t : t + u' ∈ Icc (0 : ℝ) Tst := ⟨by linarith [ht.1], htu'⟩
    obtain ⟨pu, hpu⟩ : ∃ pu : Pos d, pu = (Ψ j t (t + u) z').1 := ⟨_, rfl⟩
    obtain ⟨p', hp'⟩ : ∃ p' : Pos d, p' = (Ψ j t (t + u') z').1 := ⟨_, rfl⟩
    have hpuR : ∀ k : Fin q, planeRadius q hq k pu ≤ Rp := fun k => by
      rw [hpu]; exact hpos (t + u) hu0t k
    have hp'R : ∀ k : Fin q, planeRadius q hq k p' ≤ Rp := fun k => by
      rw [hp']; exact hpos (t + u') hu'0t k
    have hMPg : MeasurePreserving (Ψ i t (t + u)) volume volume := by
      have := (hmp i (t + u) hu0t).1.comp (hmp i t ht).2.1
      rwa [hΨ.flow_comp i t ht 0 h0T (t + u) hu0t] at this
    set S' : Set (Phase d) := {w : Phase d | compDens f₀ Ψ i (t + u) w ≠ 0 ∧ gridDist q hq w.1 pu ≤ 2 * b ∧
      gridDist q hq (Ψ i (t + u) (t + u') w).1 p' ≤ 2 * b} with hS'
    have hcont_dens : Continuous (compDens f₀ Ψ i (t + u)) :=
      hf₀.comp (hΨ.flow_continuous i (t + u) hu0t 0 h0T)
    have hcont_flow : Continuous (Ψ i (t + u) (t + u')) := hΨ.flow_continuous i (t + u) hu0t (t + u') hu'0t
    have hS'm : MeasurableSet S' :=
      (isOpen_ne_fun hcont_dens continuous_const).measurableSet.inter
        (((isClosed_le ((continuous_gridDist_left q hq pu).comp continuous_fst) continuous_const)).measurableSet.inter
          (isClosed_le ((continuous_gridDist_left q hq p').comp (continuous_fst.comp hcont_flow))
            continuous_const).measurableSet)
    have hsub : {z : Phase d | compDens f₀ Ψ i t z ≠ 0 ∧
        gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b ∧
        gridDist q hq (Ψ i t (t + u') z).1 (Ψ j t (t + u') z').1 ≤ 2 * b} ⊆ Ψ i t (t + u) ⁻¹' S' := by
      intro z hz
      refine ⟨?_, ?_, ?_⟩
      · rw [hcd i t ht (t + u) hu0t]; exact hz.1
      · rw [hpu]; exact hz.2.1
      · have := congrFun (hΨ.flow_comp i t ht (t + u) hu0t (t + u') hu'0t) z
        simp only [Function.comp_apply] at this
        rw [this, hp']; exact hz.2.2
    obtain ⟨F, hF⟩ : ∃ F : ℝ≥0∞, F = ENNReal.ofReal (C₂ * kerMin (((d - q : ℕ) : ℝ)) ((u' - u) / b)) := ⟨_, rfl⟩
    set Aset : Set (Pos d) := {x : Pos d | gridDist q hq x pu ≤ 2 * b} with hAset
    have hAm : MeasurableSet Aset :=
      (isClosed_le (continuous_gridDist_left q hq pu) continuous_const).measurableSet
    have hfib : ∀ x : Pos d, volume (Prod.mk x ⁻¹' S') ≤ Aset.indicator (fun _ => F) x := by
      intro x
      by_cases hxA : x ∈ Aset
      · rw [Set.indicator_of_mem hxA]
        by_cases hne : ∃ v, (x, v) ∈ S'
        · obtain ⟨v₀, hv₀⟩ := hne
          obtain ⟨hxK, hR⟩ := hsup i (t + u) hu0t (x, v₀) hv₀.1
          have hδx : ∀ l, δ ≤ planeRadius q hq l x := (hK x hxK).2
          have hsubset : Prod.mk x ⁻¹' S' ⊆ {v : Pos d | v ∈ Metric.closedBall (0 : Pos d) Rb' ∧
              gridDist q hq (Ψ i (t + u) (t + u + (u' - u)) (x, v)).1 p' ≤ 2 * b} := by
            intro v hv
            have hvR := (hsup i (t + u) hu0t (x, v) hv.1).2
            refine ⟨?_, ?_⟩
            · rw [mem_closedBall_zero_iff, hRb']
              exact (norm_snd_le (x, v)).trans (hvR.trans (le_max_left _ _))
            · rw [show t + u + (u' - u) = t + u' by ring]; exact hv.2.2
          refine (measure_mono hsubset).trans ?_
          rcases eq_or_lt_of_le (sub_nonneg.2 hle) with h0r | hrpos
          · -- `u = u'`: use the volume of the velocity ball
            have hk : kerMin (((d - q : ℕ) : ℝ)) ((u' - u) / b) = 1 := by
              rw [← h0r, zero_div, kerMin_zero']
            refine (measure_mono (fun v hv => hv.1)).trans ?_
            rw [← ENNReal.ofReal_toReal (measure_closedBall_lt_top (x := (0 : Pos d)) (r := Rb')).ne, hF, hk,
              mul_one]
            exact ENNReal.ofReal_le_ofReal (by rw [hC₂]; exact le_max_right _ _)
          · have hv := hvel N hN2 Ψ hΨ i (t + u) hu0t (u' - u) hrpos hru' (by linarith) b hb hb2 x hδx p' hp'R
            refine hv.trans ?_
            rw [hF]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (kerMin_nonneg _ _))
            rw [hC₂]; exact le_max_left _ _
        · push_neg at hne
          have : Prod.mk x ⁻¹' S' = ∅ := Set.eq_empty_of_forall_notMem fun v hv => hne v hv
          rw [this]; simp
      · rw [Set.indicator_of_notMem hxA]
        have : Prod.mk x ⁻¹' S' = ∅ := Set.eq_empty_of_forall_notMem fun v hv => hxA hv.2.1
        rw [this]; simp
    have hvolA : volume Aset ≤ ENNReal.ofReal ((4 * Real.pi * (Rp + 1)) ^ q * 2 ^ (d - 2 * q) *
        (2 * b) ^ (d - q)) := by
      have hA' : Aset = {y : Pos d | gridDist q hq pu y ≤ 2 * b} := by
        ext y; simp only [hAset, mem_setOf_eq, KineticRiesz.Impl.LaneA.LemEst.gridDist_comm q hq y pu]
      rw [hA']
      exact volume_gridDist_le q hq pu hRp0 hpuR (by positivity) (by linarith)
    calc volume {z : Phase d | compDens f₀ Ψ i t z ≠ 0 ∧
          gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b ∧
          gridDist q hq (Ψ i t (t + u') z).1 (Ψ j t (t + u') z').1 ≤ 2 * b}
        ≤ volume (Ψ i t (t + u) ⁻¹' S') := measure_mono hsub
      _ = volume S' := hMPg.measure_preimage hS'm.nullMeasurableSet
      _ = ∫⁻ x, volume (Prod.mk x ⁻¹' S') := by rw [Measure.volume_eq_prod, Measure.prod_apply hS'm]
      _ ≤ ∫⁻ x, Aset.indicator (fun _ => F) x := lintegral_mono hfib
      _ = F * volume Aset := lintegral_indicator_const hAm F
      _ ≤ F * ENNReal.ofReal ((4 * Real.pi * (Rp + 1)) ^ q * 2 ^ (d - 2 * q) * (2 * b) ^ (d - q)) := by
          gcongr
      _ ≤ _ := by
          rw [hF, ← ENNReal.ofReal_mul (by rw [hC₂]; exact mul_nonneg (le_max_of_le_left hC₁) (kerMin_nonneg _ _))]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          rw [← hY, mul_pow, Real.rpow_natCast, hCY]
          ring
  rcases le_total u u' with hle | hle
  · exact key u u' hu hle htu' (by rwa [abs_of_nonneg (sub_nonneg.2 hle)] at hr)
  · have := key u' u hu' hle htu (by rwa [abs_of_nonpos (sub_nonpos.2 hle), neg_sub] at hr)
    rw [kerMin_sub_swap] at this
    refine le_trans (le_of_eq (congrArg volume ?_)) this
    ext z
    simp only [mem_setOf_eq]
    tauto

end KineticRiesz.Impl.LaneT.LemEst
