module
public import KineticRiesz.Pro.CorEqualDyadLocal
public import KineticRiesz.Pro.EstMoments
public import KineticRiesz.Pro.LE20

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA
open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneT.LemEst
open KineticRiesz.Impl.LaneP.LemEst KineticRiesz.Pro.Est
variable {β : ℝ}

open Classical in
theorem exact_vel_grid (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∀ δ Rb Rp : ℝ, 0 < δ → 0 ≤ Rb → 0 ≤ Rp →
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ i : Fin N, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ r : ℝ, 0 < r → r ≤ r₀ → t + r ≤ Tst →
      ∀ b : ℝ, 0 < b → b ≤ 1 / 2 →
      ∀ x : Pos d, (∀ l, δ ≤ planeRadius q hq l x) →
      ∀ p : Pos d, (∀ l, planeRadius q hq l p ≤ Rp) →
        volume {v : Pos d | v ∈ Metric.closedBall (0 : Pos d) Rb ∧
            gridDist q hq (Ψ i t (t + r) (x, v)).1 p ≤ 2 * b} ≤
          ENNReal.ofReal (C * kerMin (((d - q : ℕ) : ℝ)) (r / b)) := by

  intro Tst hTT hTst ζ hζ δ Rb Rp hδ hRb hRp
  by_cases hT0 : 0 ≤ Tst
  swap
  · exact ⟨1, one_pos, 0, le_rfl, 0, fun N _ Ψ _ i t ht => absurd (ht.1.trans ht.2) hT0⟩
  obtain ⟨L, Mf, N₀, hUF⟩ := exact_force_unif hd hs0 hs hbump hTst hT0 hζ hq0 hβ hrate
  set Mf' : ℝ := max Mf 0 with hMf'
  have hMf0 : 0 ≤ Mf' := le_max_right _ _
  set Kp : ℝ := ((max 1 L : NNReal) : ℝ) with hKp
  have hKp0 : 0 ≤ Kp := NNReal.coe_nonneg _
  have hL0 : (0 : ℝ) ≤ L := L.2
  obtain ⟨r₀, hr₀, hr₀'⟩ := choose_r0 L Mf' Rb δ hL0 hMf0 hRb hδ Kp hKp0
  have hCx0 : 0 ≤ Rb + Mf' := by positivity
  obtain ⟨Cd, hCd⟩ : ∃ Cd : ℝ, Cd = 2 ^ d * ((32 * (Rp + 1) / δ) ^ q * 2 ^ (d - 2 * q) * (Rb + Mf') ^ q) *
      2 ^ (d - q) := ⟨_, rfl⟩
  have hCd0 : 0 ≤ Cd := by rw [hCd]; positivity
  refine ⟨r₀, hr₀, max Cd (volume (Metric.closedBall (0 : Pos d) Rb)).toReal, le_max_of_le_left hCd0, N₀,
    fun N hN Ψ hΨ i t ht r hr hrr₀ htr b hb hb2 x hx p hp => ?_⟩
  obtain ⟨hr1, hsmall, hdispr⟩ := hr₀' r hr hrr₀
  have hL : ∀ i : Fin N, ∀ u ∈ Icc (0 : ℝ) Tst, LipschitzWith L (fun x => ζ x • selfForce s q hq (count β q N) (side β N q i) x +
      compField s f₀ (gridWeight (count β q N) (side β N q)) Ψ u x) := fun i u hu => (hUF N hN Ψ hΨ i u hu).1
  have hM : ∀ i : Fin N, ∀ u ∈ Icc (0 : ℝ) Tst, ∀ x, ‖ζ x • selfForce s q hq (count β q N) (side β N q i) x +
      compField s f₀ (gridWeight (count β q N) (side β N q)) Ψ u x‖ ≤ Mf' := fun i u hu x =>
    ((hUF N hN Ψ hΨ i u hu).2 x).trans (le_max_left _ _)
  have hexp : ∀ v ∈ Metric.closedBall (0 : Pos d) Rb, ∀ w ∈ Metric.closedBall (0 : Pos d) Rb,
      r / 2 * ‖v - w‖ ≤ ‖(Ψ i t (t + r) (x, v)).1 - (Ψ i t (t + r) (x, w)).1‖ := fun v _ w _ => by
    have := compFlow_sep_lower hΨ hT0 hL i ht (b := t + r) (by linarith) htr (x, v) (x, w) rfl
      (by simpa only [add_sub_cancel_left] using hsmall)
    simpa only [add_sub_cancel_left] using this
  have hdisp : ∀ v ∈ Metric.closedBall (0 : Pos d) Rb, ‖(Ψ i t (t + r) (x, v)).1 - x‖ ≤ (Rb + Mf') * r :=
    fun v hv => by
    have h := compFlow_pos_disp hΨ hT0 hM i ht (b := t + r) (by linarith) htr (x, v)
    simp only [add_sub_cancel_left] at h
    have hv' : ‖v‖ ≤ Rb := by simpa using hv
    refine h.trans ?_
    have : ‖((x, v) : Phase d).2‖ = ‖v‖ := rfl
    rw [this]
    nlinarith [mul_nonneg hMf0 hr.le, mul_nonneg hMf0 (sub_nonneg.2 hr1), norm_nonneg v]
  have hvol := volume_vel_gridDist_le q hq x p (R := Rp) (δ := δ) (RV := Rb) (Cx := Rb + Mf') (r := r) (ρ := 2 * b)
    hRp hδ hx hp (by positivity) (by linarith) hr hCx0 hdispr (fun v => (Ψ i t (t + r) (x, v)).1) hexp hdisp
  have hb1 : |r / b| = r / b := abs_of_pos (by positivity)
  by_cases hrb : r ≤ b
  · have h1 : |r / b| ≤ 1 := by rw [hb1, div_le_one hb]; exact hrb
    simp only [kerMin, h1, ↓reduceIte, mul_one]
    refine (measure_mono (fun v hv => hv.1)).trans ?_
    calc volume (Metric.closedBall (0 : Pos d) Rb)
        = ENNReal.ofReal (volume (Metric.closedBall (0 : Pos d) Rb)).toReal :=
          (ENNReal.ofReal_toReal (measure_closedBall_lt_top (x := (0 : Pos d)) (r := Rb)).ne).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  · have h1 : ¬ |r / b| ≤ 1 := by rw [hb1, not_le, one_lt_div hb]; exact lt_of_not_ge hrb
    simp only [kerMin, h1, ↓reduceIte]
    have hk : (r / b) ^ (-(((d - q : ℕ) : ℝ))) = (b / r) ^ (d - q) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow, inv_div]
    rw [hb1, hk]
    refine hvol.trans (ENNReal.ofReal_le_ofReal ?_)
    have e : (2 * b) ^ (d - q) * r⁻¹ ^ (d - q) = 2 ^ (d - q) * (b / r) ^ (d - q) := by
      rw [mul_pow, div_eq_mul_inv, mul_pow]; ring
    calc 2 ^ d * ((32 * (Rp + 1) / δ) ^ q * 2 ^ (d - 2 * q) * (Rb + Mf') ^ q) * (2 * b) ^ (d - q) *
          r⁻¹ ^ (d - q) = Cd * (b / r) ^ (d - q) := by rw [hCd, mul_assoc _ ((2 * b) ^ (d - q)), e]; ring
      _ ≤ _ := by gcongr; exact le_max_left _ _

open Classical in
theorem exact_gridtwo (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ i j : Fin N, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u u' : ℝ, 0 ≤ u → 0 ≤ u' → t + u ≤ Tst → t + u' ≤ Tst →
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
  obtain ⟨K, δ, Rb, M, B, e, N₁, hKc, hδ, hK, -, hTC⟩ := exact_tc2 d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨RK, hRK⟩ := hKc.isBounded.exists_norm_le
  obtain ⟨Rp, hRp⟩ : ∃ Rp : ℝ, Rp = max RK 0 := ⟨_, rfl⟩
  have hRp0 : 0 ≤ Rp := by rw [hRp]; exact le_max_right _ _
  obtain ⟨Rb', hRb'⟩ : ∃ Rb' : ℝ, Rb' = max Rb 0 := ⟨_, rfl⟩
  have hRb'0 : 0 ≤ Rb' := by rw [hRb']; exact le_max_right _ _
  obtain ⟨r₀, hr₀, C₁, hC₁, N₂, hvel⟩ := exact_vel_grid d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ δ Rb' Rp hδ hRb'0 hRp0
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

open Classical in
theorem exact_moment13 (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ M : ℝ, 0 ≤ M → ∃ K₁ K₃ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₃ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ i j : Fin N, ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → b ≤ b₁ →
      ∀ Λ : ℝ, 0 ≤ Λ → ∀ u ∈ Ioc (0 : ℝ) (Real.sqrt b), ∀ u' ∈ Ioc (0 : ℝ) (Real.sqrt b),
      (∀ z' : Phase d, 0 < compDens f₀ Ψ j t z' →
        ∫⁻ z, ENNReal.ofReal (Λ * ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then (1 : ℝ) else 0) + M * b ^ (((d - q : ℕ) : ℝ)))) * ENNReal.ofReal (Λ * ((if gridDist q hq (Ψ i t (t + u') z).1 (Ψ j t (t + u') z').1 ≤ 2 * b then (1 : ℝ) else 0) + M * b ^ (((d - q : ℕ) : ℝ))))
            ∂(densMeas (compDens f₀ Ψ i t)) ≤
          ENNReal.ofReal (K₁ * Λ ^ 2 * b ^ (((d - q : ℕ) : ℝ))) * ENNReal.ofReal (kerMin (((d - q : ℕ) : ℝ)) ((u' - u) / b))) ∧
      ∫⁻ p : Phase d × Phase d, ENNReal.ofReal (Λ * (((h (Ψ i t 0 p.1))⁻¹) ^ 2 + ((h (Ψ i t 0 p.1))⁻¹) ^ 4 + ((h (Ψ j t 0 p.2))⁻¹) ^ 2) * ((if gridDist q hq (Ψ i t (t + u) p.1).1 (Ψ j t (t + u) p.2).1 ≤ 2 * b then (1 : ℝ) else 0) + M * b ^ (((d - q : ℕ) : ℝ)))) *
          ENNReal.ofReal (Λ * (((h (Ψ i t 0 p.1))⁻¹) ^ 2 + ((h (Ψ i t 0 p.1))⁻¹) ^ 4 + ((h (Ψ j t 0 p.2))⁻¹) ^ 2) * ((if gridDist q hq (Ψ i t (t + u') p.1).1 (Ψ j t (t + u') p.2).1 ≤ 2 * b then (1 : ℝ) else 0) + M * b ^ (((d - q : ℕ) : ℝ))))
            ∂((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) ≤
          ENNReal.ofReal (K₃ * Λ ^ 2 * b ^ (((d - q : ℕ) : ℝ))) * ENNReal.ofReal (kerMin (((d - q : ℕ) : ℝ)) ((u' - u) / b)) := by
  intro Tst hTT hTst ζ hζ
  obtain ⟨K, δ, Rb, M₀, B, e, N₁, -, -, -, -, hTC⟩ :=
    exact_tc2 d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨r₀, hr₀, C, hC, N₂, hgridtwo⟩ :=
    exact_gridtwo d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ
  have hgap : 0 < Tst - T := sub_pos.mpr hTT
  refine ⟨min (1 / 2) (min (r₀ ^ 2) ((Tst - T) ^ 2)), by positivity, ?_⟩
  intro M hM
  let V := (volume (Metric.closedBall (0 : Phase d) Rb)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hc := (bump_c_pos hbump).le
  refine ⟨Moments.bound c C M V, Moments.bound (Moments.weightBound c) (V * C) M (V * V),
      Moments.bound_nonneg hc hC hM hV, Moments.bound_nonneg (Moments.weightBound_nonneg hc)
        (mul_nonneg hV hC) hM (mul_nonneg hV hV), max N₁ N₂, ?_⟩
  intro N hN Ψ hΨ i j t ht b hb hbb Λ hΛ u hu u' hu'
  have hN1 := (max_le_iff.mp hN).1
  have hN2 := (max_le_iff.mp hN).2
  have ht' : t ∈ Icc 0 Tst := ⟨ht.1, ht.2.trans hTT.le⟩
  have h0T : (0 : ℝ) ∈ Icc 0 Tst := ⟨le_rfl, ht'.1.trans ht'.2⟩
  have hb2 := (le_min_iff.mp hbb).1
  have hb1 : b ≤ 1 := by linarith
  have hbr : Real.sqrt b ≤ r₀ :=
    Real.sqrt_le_iff.mpr ⟨hr₀.le, (le_min_iff.mp (le_min_iff.mp hbb).2).1⟩
  have hbt : Real.sqrt b ≤ Tst - T :=
    Real.sqrt_le_iff.mpr ⟨hgap.le, (le_min_iff.mp (le_min_iff.mp hbb).2).2⟩
  have htime : ∀ v ∈ Ioc 0 (Real.sqrt b), t + v ∈ Icc 0 Tst := by
    intro v hv
    exact ⟨add_nonneg ht.1 hv.1.le, by linarith [hv.2, ht.2]⟩
  have hsep : ∀ v ∈ Ioc 0 (Real.sqrt b), ∀ w ∈ Ioc 0 (Real.sqrt b), |w - v| ≤ Real.sqrt b := by
    intro v hv w hw
    exact abs_le.mpr ⟨by linarith [hw.1, hv.2], by linarith [hv.1, hw.2]⟩
  let p : ℝ := ((d - q : ℕ) : ℝ)
  have hak : b ^ p ≤ kerMin p ((u' - u) / b) :=
    Moments.kerMin_lower (by unfold p; positivity) hb hb1
      ((hsep u hu u' hu').trans (Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hb1⟩))
  have hf₀ : Continuous f₀ := (bump_contDiff hbump (n := 0)).continuous
  have hρ : ∀ l, Measurable (compDens f₀ Ψ l t) :=
    fun l => (hf₀.comp (hΨ.flow_continuous l t ht' 0 h0T)).measurable
  have hvol : ∀ l, volume {z | compDens f₀ Ψ l t z ≠ 0} ≤ ENNReal.ofReal V := by
    intro l
    apply le_trans _ (le_of_eq (ENNReal.ofReal_toReal
      (show volume (Metric.closedBall (0 : Phase d) Rb) ≠ ⊤ from measure_closedBall_lt_top.ne)).symm)
    apply measure_mono
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (((hTC N hN1 Ψ hΨ l).1 t ht').1 z hz).2
  let P := fun (v : ℝ) (z : Phase d × Phase d) =>
    gridDist q hq (Ψ i t (t + v) z.1).1 (Ψ j t (t + v) z.2).1 ≤ 2 * b
  have hmeas : ∀ v ∈ Ioc 0 (Real.sqrt b), MeasurableSet {z | P v z} := by
    intro v hv
    have hg : Continuous (fun r : Pos d × Pos d => gridDist q hq r.1 r.2) :=
      (lipschitzWith_gridDist q hq).continuous
    have hi := hΨ.flow_continuous i t ht' (t + v) (htime v hv)
    have hj := hΨ.flow_continuous j t ht' (t + v) (htime v hv)
    have hcont : Continuous (fun z : Phase d × Phase d =>
        gridDist q hq (Ψ i t (t + v) z.1).1 (Ψ j t (t + v) z.2).1) :=
      hg.comp ((hi.fst.comp continuous_fst).prodMk (hj.fst.comp continuous_snd))
    exact (isClosed_le hcont continuous_const).measurableSet
  have htwo : ∀ v ∈ Ioc 0 (Real.sqrt b), ∀ w ∈ Ioc 0 (Real.sqrt b), ∀ y,
      compDens f₀ Ψ j t y ≠ 0 →
      volume {x | compDens f₀ Ψ i t x ≠ 0 ∧ P v (x,y) ∧ P w (x,y)} ≤
        ENNReal.ofReal (C * b ^ p * kerMin p ((w - v) / b)) :=
    fun v hv w hw => hgridtwo N hN2 Ψ hΨ i j t ht' v w hv.1.le hw.1.le
      (htime v hv).2 (htime w hw).2 ((hsep v hv w hw).trans hbr) b hb hb2
  have hone : ∀ v ∈ Ioc 0 (Real.sqrt b), ∀ y,
      compDens f₀ Ψ j t y ≠ 0 →
      volume {x | compDens f₀ Ψ i t x ≠ 0 ∧ P v (x,y)} ≤ ENNReal.ofReal (C * b ^ p) := by
    intro v hv y hy
    simpa only [and_self, sub_self, zero_div, kerMin_zero', mul_one] using htwo v hv v hv y hy
  exact Moments.two hbump (Ψ i t 0) (Ψ j t 0) (hρ i) (hρ j) hC hM hV hΛ
    (Real.rpow_nonneg hb.le p) hak (hvol i) (hvol j) (P u) (P u')
    (hmeas u hu) (hmeas u' hu') (htwo u hu u' hu') (hone u hu) (hone u' hu')

open Classical in
theorem exact_moment1 (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ M : ℝ, 0 ≤ M → ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ i j : Fin N, ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → b ≤ b₁ →
      ∀ Λ : ℝ, 0 ≤ Λ → ∀ u ∈ Ioc (0 : ℝ) (Real.sqrt b), ∀ u' ∈ Ioc (0 : ℝ) (Real.sqrt b),
      ∀ z' : Phase d, 0 < compDens f₀ Ψ j t z' →
        ∫⁻ z, ENNReal.ofReal (Λ * ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then (1 : ℝ) else 0) + M * b ^ (((d - q : ℕ) : ℝ)))) * ENNReal.ofReal (Λ * ((if gridDist q hq (Ψ i t (t + u') z).1 (Ψ j t (t + u') z').1 ≤ 2 * b then (1 : ℝ) else 0) + M * b ^ (((d - q : ℕ) : ℝ))))
            ∂(densMeas (compDens f₀ Ψ i t)) ≤
          ENNReal.ofReal (K₁ * Λ ^ 2 * b ^ (((d - q : ℕ) : ℝ))) * ENNReal.ofReal (kerMin (((d - q : ℕ) : ℝ)) ((u' - u) / b)) := by
  intro Tst hTT hTst ζ hζ
  obtain ⟨b₁, hb₁, hM⟩ := exact_moment13 d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ
  refine ⟨b₁, hb₁, ?_⟩
  intro M hM0
  obtain ⟨K₁, K₃, hK₁, hK₃, N₀, hN₀⟩ := hM M hM0
  exact ⟨K₁, hK₁, N₀, fun N hN Ψ hΨ i j t ht b hb hbb Λ hΛ u hu u' hu' =>
    (hN₀ N hN Ψ hΨ i j t ht b hb hbb Λ hΛ u hu u' hu').1⟩

open Classical in
theorem exact_moment2 (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ M : ℝ, 0 ≤ M → ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ i j : Fin N, ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → b ≤ b₁ →
      ∀ Λ : ℝ, 0 ≤ Λ → ∀ u ∈ Ioc (0 : ℝ) (Real.sqrt b), ∀ u' ∈ Ioc (0 : ℝ) (Real.sqrt b),
      ∀ z : Phase d, 0 < compDens f₀ Ψ i t z →
        ∫⁻ z', ENNReal.ofReal (Λ * ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then (1 : ℝ) else 0) + M * b ^ (((d - q : ℕ) : ℝ)))) * ENNReal.ofReal (Λ * ((if gridDist q hq (Ψ i t (t + u') z).1 (Ψ j t (t + u') z').1 ≤ 2 * b then (1 : ℝ) else 0) + M * b ^ (((d - q : ℕ) : ℝ))))
            ∂(densMeas (compDens f₀ Ψ j t)) ≤
          ENNReal.ofReal (K₁ * Λ ^ 2 * b ^ (((d - q : ℕ) : ℝ))) * ENNReal.ofReal (kerMin (((d - q : ℕ) : ℝ)) ((u' - u) / b)) := by
  intro Tst hTT hTst ζ hζ
  obtain ⟨b₁, hb₁, hM⟩ := exact_moment1 d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ
  refine ⟨b₁, hb₁, ?_⟩
  intro M hM0
  obtain ⟨K₁, hK₁, N₀, hN₀⟩ := hM M hM0
  refine ⟨K₁, hK₁, N₀, ?_⟩
  intro N hN Ψ hΨ i j t ht b hb hbb Λ hΛ u hu u' hu' z hz
  have hswap := hN₀ N hN Ψ hΨ j i t ht b hb hbb Λ hΛ u hu u' hu' z hz
  refine le_trans (le_of_eq ?_) hswap
  apply lintegral_congr
  intro z'
  rw [KineticRiesz.Impl.LaneA.LemEst.gridDist_comm q hq (Ψ i t (t + u) z).1,
      KineticRiesz.Impl.LaneA.LemEst.gridDist_comm q hq (Ψ i t (t + u') z).1]

open Classical in
theorem exact_moment3 (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ M : ℝ, 0 ≤ M → ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ i j : Fin N, ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → b ≤ b₁ →
      ∀ Λ : ℝ, 0 ≤ Λ → ∀ u ∈ Ioc (0 : ℝ) (Real.sqrt b), ∀ u' ∈ Ioc (0 : ℝ) (Real.sqrt b),
      ∫⁻ p : Phase d × Phase d, ENNReal.ofReal (Λ * (((h (Ψ i t 0 p.1))⁻¹) ^ 2 + ((h (Ψ i t 0 p.1))⁻¹) ^ 4 + ((h (Ψ j t 0 p.2))⁻¹) ^ 2) * ((if gridDist q hq (Ψ i t (t + u) p.1).1 (Ψ j t (t + u) p.2).1 ≤ 2 * b then (1 : ℝ) else 0) + M * b ^ (((d - q : ℕ) : ℝ)))) *
          ENNReal.ofReal (Λ * (((h (Ψ i t 0 p.1))⁻¹) ^ 2 + ((h (Ψ i t 0 p.1))⁻¹) ^ 4 + ((h (Ψ j t 0 p.2))⁻¹) ^ 2) * ((if gridDist q hq (Ψ i t (t + u') p.1).1 (Ψ j t (t + u') p.2).1 ≤ 2 * b then (1 : ℝ) else 0) + M * b ^ (((d - q : ℕ) : ℝ))))
            ∂((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) ≤
          ENNReal.ofReal (K₁ * Λ ^ 2 * b ^ (((d - q : ℕ) : ℝ))) * ENNReal.ofReal (kerMin (((d - q : ℕ) : ℝ)) ((u' - u) / b)) := by
  intro Tst hTT hTst ζ hζ
  obtain ⟨b₁, hb₁, hM⟩ := exact_moment13 d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ
  refine ⟨b₁, hb₁, ?_⟩
  intro M hM0
  obtain ⟨K₁, K₃, hK₁, hK₃, N₀, hN₀⟩ := hM M hM0
  exact ⟨K₃, hK₃, N₀, fun N hN Ψ hΨ i j t ht b hb hbb Λ hΛ u hu u' hu' =>
    (hN₀ N hN Ψ hΨ i j t ht b hb hbb Λ hΛ u hu u' hu').2⟩

open Classical in
theorem exact_le20_point (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∀ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → (∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) →
      (∀ r : ℝ, 1 ≤ r → χ r = 1) →
    ∃ H₀ b₀ : ℝ, 0 < b₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ i j : Fin N, i ≠ j → ∀ t ∈ Icc (0 : ℝ) T, ∀ k : ℕ,
        ∀ z z' : Phase d, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t z' →
          ENNReal.ofReal ‖gradL s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t z z'‖ ≤
            ∫⁻ u in Ioc 0 (Real.sqrt (bst / 2 ^ k)), ENNReal.ofReal
              (Cg * (bst / 2 ^ k) ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
                (1 + (h (Ψ i t 0 z))⁻¹ ^ 3 + (h (Ψ j t 0 z'))⁻¹ ^ 3) *
                ((1 + u / (bst / 2 ^ k)) *
                  ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * (bst / 2 ^ k) then 1 else 0) +
                    (bst / 2 ^ k) ^ (((d - q : ℕ) : ℝ))))) := by
  intro Tst hTT hTst ζ hζ χ hχs hχ0 hχ1
  obtain ⟨H₁, b₁, hb₁, h10f⟩ := exact_le10f d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχs hχ0 hχ1
  obtain ⟨K, δ, Rb, Mb, B, e, N₀, hK, hδ, hKζ, he, hN⟩ :=
    exact_tc2 d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨W, N₁, hW⟩ := exact_exists_gridW (β := β) (q := q)
  obtain ⟨Cx, Cv, hCx, hCv, N₂, hfl⟩ := exact_vel_bounds d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨cχ, cG, hcχ, hcG, N₃, hsc⟩ := exact_score_bounds d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχs hχ0 hχ1
  have hTT' : 0 < Tst - T := by linarith
  have hb0pos : 0 < min b₁ (min (1 / 2 : ℝ) ((Tst - T) ^ 2)) :=
    lt_min hb₁ (lt_min (by norm_num) (by positivity))
  refine ⟨max H₁ 0, min b₁ (min (1 / 2 : ℝ) ((Tst - T) ^ 2)), hb0pos,
    fun H hH bst hbst hbstle φ φfar hφ => ?_⟩
  have hH1 : H₁ ≤ H := (le_max_left _ _).trans hH
  have hH0 : 0 ≤ H := (le_max_right _ _).trans hH
  obtain ⟨N₄, h10fN⟩ := h10f H hH1 bst hbst (hbstle.trans (min_le_left _ _)) φ φfar hφ
  obtain ⟨C, hC0, hC⟩ := pairKernel_fderiv_bound d q s hs0 hq hp K hK δ hδ
    (hφ.1.of_le (by exact_mod_cast le_top)) hφ.2.1 Rb
  have hCmb : 0 ≤ max 1 Mb := le_trans zero_le_one (le_max_left _ _)
  refine ⟨C * |W| * max 1 Mb * (2 * (cχ * (1 + Cx) + cG * Cv)), by positivity,
    max (max (max N₀ N₁) (max N₂ N₃)) N₄, fun N hN0 Ψ hΨ i j hij t ht k z z' hz hz' => ?_⟩
  have hN0' : N₀ ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN0
  have hN1' : N₁ ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN0
  have hN2' : N₂ ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN0
  have hN3' : N₃ ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN0
  have hN4' : N₄ ≤ N := (le_max_right _ _).trans hN0
  have htT : t ∈ Icc (0 : ℝ) Tst := ⟨ht.1, ht.2.trans hTT.le⟩
  have hTst0 : 0 ≤ Tst := htT.1.trans htT.2
  set b : ℝ := bst / 2 ^ k with hbdef
  have hb0 : 0 < b := by positivity
  have hbbst : b ≤ bst := div_le_self hbst.le (one_le_pow₀ (by norm_num))
  have hbhalf : b ≤ 1 / 2 := hbbst.trans (hbstle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hbsq : b ≤ (Tst - T) ^ 2 := hbbst.trans (hbstle.trans ((min_le_right _ _).trans (min_le_right _ _)))
  set L : ℝ := Real.sqrt b with hLdef
  have hL0 : 0 < L := Real.sqrt_pos.2 hb0
  have hLle : L ≤ Tst - T := by
    calc Real.sqrt b ≤ Real.sqrt ((Tst - T) ^ 2) := Real.sqrt_le_sqrt hbsq
      _ = Tst - T := Real.sqrt_sq hTT'.le
  have tc2 := fun (l : Fin N) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) Tst) => (hN N hN0' Ψ hΨ l).1 τ hτ
  obtain ⟨_, _, hreg⟩ := hΨ.regular
  have hWN := hW N hN1'
  have hM0 : 0 ≤ Mb := (bump_nonneg hbump _).trans ((tc2 i t htT).2.1 0)
  have hWnn : 0 ≤ W := ((mul_nonneg (Nat.cast_nonneg _)
      (KineticRiesz.Impl.LaneA.LemEst.gridWeight_nonneg (count β q N) (side β N q) i))).trans (hWN i)
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hTst0⟩
  have hτ' : ∀ u ∈ Ioc 0 L, t + u ∈ Icc (0 : ℝ) Tst := fun u hu =>
    ⟨by linarith [ht.1, hu.1], by linarith [ht.2, hu.2, hLle]⟩
  have hpos_tr : ∀ (l : Fin N) (zz : Phase d) (u : ℝ), u ∈ Ioc 0 L → 0 < compDens f₀ Ψ l t zz →
      0 < compDens f₀ Ψ l (t + u) (Ψ l t (t + u) zz) := fun l zz u hu hzz =>
    (compDens_transport hΨ l htT (hτ' u hu) zz) ▸ hzz
  have hback : ∀ (l : Fin N) (zz : Phase d) (u : ℝ), u ∈ Ioc 0 L →
      Ψ l (t + u) 0 (Ψ l t (t + u) zz) = Ψ l t 0 zz := fun l zz u hu =>
    congrFun (hΨ.flow_comp l t htT (t + u) (hτ' u hu) 0 h0mem) zz
  -- positivity of the density at `(z.1, v)` for `v` near `z.2`
  have hopen : IsOpen {v : Pos d | 0 < compDens f₀ Ψ i t (z.1, v)} :=
    isOpen_lt continuous_const ((hreg i t htT).1.continuous.comp (Continuous.prodMk continuous_const continuous_id))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen z.2 (show 0 < compDens f₀ Ψ i t (z.1, z.2) from hz)
  have hlog0 : 0 ≤ Real.log N := Real.log_natCast_nonneg _
  -- the LE-17b v2 estimate at any positivity point `zz`, for any admissible cut-score bounds
  have h17at : ∀ (zz : Phase d), 0 < compDens f₀ Ψ i t zz → ∀ u ∈ Ioc 0 L, ∀ Gχ G1 : ℝ, 0 ≤ Gχ → 0 ≤ G1 →
      |χ (H * Real.log N * h (Ψ i (t + u) 0 (Ψ i t (t + u) zz)))| *
        ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i (t + u) ((Ψ i t (t + u) zz).1, v)))
          (Ψ i t (t + u) zz).2‖ ≤ Gχ →
      |χ (H * Real.log N * h (Ψ j (t + u) 0 (Ψ j t (t + u) z')))| *
        ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ j (t + u) ((Ψ j t (t + u) z').1, v)))
          (Ψ j t (t + u) z').2‖ ≤ Gχ →
      (∃ DA : Phase d →L[ℝ] (Pos d →L[ℝ] ℝ),
        HasFDerivAt (fun y : Phase d => χ (H * Real.log N * h (Ψ i (t + u) 0 y)) •
          (if 0 < compDens f₀ Ψ i (t + u) y then
            fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i (t + u) (y.1, v))) y.2
           else (0 : Pos d →L[ℝ] ℝ))) DA (Ψ i t (t + u) zz) ∧ ‖DA‖ ≤ G1) →
      DifferentiableAt ℝ (fun v' => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u (zz.1, v') z') zz.2 ∧
      ‖fderiv ℝ (fun v' => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u (zz.1, v') z') zz.2‖ ≤
        C * W * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) * (1 + u / b) *
          ((if gridDist q hq (Ψ i t (t + u) zz).1 (Ψ j t (t + u) z').1 ≤ 2 * b then 1 else 0) +
            Mb * b ^ (((d - q : ℕ) : ℝ))) * (Gχ * (1 + Cx) + G1 * Cv) := by
    intro zz hzz u hu Gχ G1 hGχ0 hG10 hGi hGj hDAex
    have hu0 : 0 ≤ u := hu.1.le
    have htu : t + u ≤ Tst := (hτ' u hu).2
    have hτ := hτ' u hu
    obtain ⟨DA, hDA, hDAn⟩ := hDAex
    obtain ⟨DY, hDY, hDYx, hDYv⟩ := hfl N hN2' Ψ hΨ i t htT u hu0 htu zz
    exact hC b hb0 hbhalf f₀ h χ H (count β q N) (side β N q) Ψ i j t u zz z' Mb W Gχ G1 Cx Cv hu0 hM0 hGχ0 hG10
      hCx hCv hWN (fun l => (hreg l (t + u) hτ).1.continuous.measurable) (fun l y => (tc2 l (t + u) hτ).2.1 y)
      (fun l y hy => ⟨((tc2 l (t + u) hτ).1 y hy).1, (hKζ y.1 ((tc2 l (t + u) hτ).1 y hy).1).2,
        (norm_snd_le y).trans ((tc2 l (t + u) hτ).1 y hy).2⟩)
      (hpos_tr i zz u hu hzz) (hpos_tr j z' u hu hz') hGi hGj DA hDA hDAn DY hDY hDYx hDYv
  -- (a) uniform bound near `z.2` with the `C_n` forms
  set Gχn : ℝ := cχ * (2 * (H * Real.log N)) ^ 2 with hGχn
  set G1n : ℝ := cG * ((2 * (H * Real.log N)) ^ 2 + (2 * (H * Real.log N)) ^ 3) with hG1n
  have hGχn0 : 0 ≤ Gχn := by positivity
  have hG1n0 : 0 ≤ G1n := by positivity
  set Cb : ℝ := C * W * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) * (1 + L / b) *
    (1 + Mb * b ^ (((d - q : ℕ) : ℝ))) * (Gχn * (1 + Cx) + G1n * Cv) with hCb
  have hkey : ∀ u ∈ Ioc 0 L, ∀ v ∈ ball z.2 ε,
      DifferentiableAt ℝ (fun v' => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u (z.1, v') z') v ∧
      ‖fderiv ℝ (fun v' => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u (z.1, v') z') v‖ ≤ Cb := by
    intro u hu v hv
    have hτ := hτ' u hu
    have hzv : 0 < compDens f₀ Ψ i t (z.1, v) := hball hv
    have hsi := hsc N hN3' Ψ hΨ i (t + u) hτ H hH0 _ (hpos_tr i (z.1, v) u hu hzv)
    have hsj := hsc N hN3' Ψ hΨ j (t + u) hτ H hH0 _ (hpos_tr j z' u hu hz')
    obtain ⟨DA, hDA, -, hDAn⟩ := hsi.2
    have h17 := h17at (z.1, v) hzv u hu Gχn G1n hGχn0 hG1n0 hsi.1.2 hsj.1.2 ⟨DA, hDA, hDAn⟩
    refine ⟨h17.1, h17.2.trans ?_⟩
    have hGnn : 0 ≤ Gχn * (1 + Cx) + G1n * Cv := by positivity
    have hInd1 : (if gridDist q hq (Ψ i t (t + u) (z.1, v)).1 (Ψ j t (t + u) z').1 ≤ 2 * b then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have hInd0 : 0 ≤ (if gridDist q hq (Ψ i t (t + u) (z.1, v)).1 (Ψ j t (t + u) z').1 ≤ 2 * b then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    exact (cb_arith hC0 hWnn hb0 hu.1.le hu.2 hInd0 hInd1 hM0 hGnn).trans_eq (by rw [hCb])
  have hmeas : ∀ v ∈ ball z.2 ε, AEStronglyMeasurable
      (fun u => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u (z.1, v) z')
      (volume.restrict (Ioc 0 (Real.sqrt b))) := fun v hv =>
    (h10fN N hN4' Ψ hΨ i j hij t ht k (z.1, v) z' (hball hv) hz').1.aestronglyMeasurable
  have hint := h10fN N hN4' Ψ hΨ i j hij t ht k z z' hz hz'
  obtain ⟨-, hgrad⟩ := hasFDerivAt_avgU_of_uniform s hq f₀ h χ H φ (count β q N) (side β N q) Ψ hb0 i j t z z' hε hmeas hint
    (fun u hu v hv => (hkey u hu v hv).1) (fun u hu v hv => (hkey u hu v hv).2)
  -- (b) the weight-form bound at the centre
  set x : ℝ := (h (Ψ i t 0 z))⁻¹ with hx
  set y : ℝ := (h (Ψ j t 0 z'))⁻¹ with hy
  have hhi : 0 < h (Ψ i t 0 z) := hpos_of_compDens_pos hbump hz
  have hhj : 0 < h (Ψ j t 0 z') := hpos_of_compDens_pos hbump hz'
  have hx0 : 0 ≤ x := (inv_pos.2 hhi).le
  have hy0 : 0 ≤ y := (inv_pos.2 hhj).le
  set Cg : ℝ := C * |W| * max 1 Mb * (2 * (cχ * (1 + Cx) + cG * Cv)) with hCg
  have hcenter : ∀ u ∈ Ioc 0 L,
      ‖fderiv ℝ (fun v' => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u (z.1, v') z') z.2‖ ≤
        Cg * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) * (1 + x ^ 3 + y ^ 3) *
          ((1 + u / b) * ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then 1 else 0) +
            b ^ (((d - q : ℕ) : ℝ)))) := by
    intro u hu
    have hτ := hτ' u hu
    have hsi := hsc N hN3' Ψ hΨ i (t + u) hτ H hH0 _ (hpos_tr i z u hu hz)
    have hsj := hsc N hN3' Ψ hΨ j (t + u) hτ H hH0 _ (hpos_tr j z' u hu hz')
    obtain ⟨DA, hDA, hDAw, -⟩ := hsi.2
    rw [hback i z u hu] at hDAw
    have hGi : |χ (H * Real.log N * h (Ψ i (t + u) 0 (Ψ i t (t + u) z)))| *
        ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i (t + u) ((Ψ i t (t + u) z).1, v)))
          (Ψ i t (t + u) z).2‖ ≤ cχ * (x ^ 2 + y ^ 2) := by
      refine hsi.1.1.trans ?_
      rw [hback i z u hu]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg y)) hcχ
    have hGj : |χ (H * Real.log N * h (Ψ j (t + u) 0 (Ψ j t (t + u) z')))| *
        ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ j (t + u) ((Ψ j t (t + u) z').1, v)))
          (Ψ j t (t + u) z').2‖ ≤ cχ * (x ^ 2 + y ^ 2) := by
      refine hsj.1.1.trans ?_
      rw [hback j z' u hu]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg x)) hcχ
    have h17 := h17at z hz u hu (cχ * (x ^ 2 + y ^ 2)) (cG * (x ^ 2 + x ^ 3)) (by positivity) (by positivity)
      hGi hGj ⟨DA, hDA, hDAw⟩
    refine h17.2.trans ?_
    have hInd0 : 0 ≤ (if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    exact center_arith hC0 hWnn hb0 hu.1.le hInd0 hx0 hy0 hcχ hcG hCx hCv
  -- integrate
  rw [hgrad]
  exact ofReal_norm_avg_le (fun u => fderiv ℝ (fun v' => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u
    (z.1, v') z') z.2) hL0 _ hcenter

open Classical in
theorem exact_le20 (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∀ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → (∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) →
      (∀ r : ℝ, 1 ≤ r → χ r = 1) →
    ∃ H₀ b₀ : ℝ, 0 < b₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ i j : Fin N, i ≠ j → ∀ t ∈ Icc (0 : ℝ) T, ∀ k : ℕ,
        ∫⁻ p : Phase d × Phase d,
            ENNReal.ofReal (‖centeredKernel f₀ (count β q N) (side β N q) Ψ (angAvgForce s q hq) j t p.1 p.2‖ *
              ‖gradL s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t p.1 p.2‖)
            ∂((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) ≤
          ENNReal.ofReal (C * (bst / 2 ^ k) ^ (1 / 2 - 2 * orbitExcess d q s)) := by
  intro Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  obtain ⟨H₀, b₁, hb₁, hpt⟩ := exact_le20_point d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT
    Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  obtain ⟨K, δ, Rb, Mb, B, e, N₁, hK, hδ, hKζ, _, hN⟩ :=
    exact_tc2 d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT
      Tst hTT hTst ζ hζ
  obtain ⟨W, N₂, hW⟩ := exact_exists_gridW (β := β) (q := q)
  obtain ⟨Rr, hRr, hr⟩ := exists_radius_bound q hq hK
  let R0 := max Rb 0
  let M := max Mb 0
  have hR0 : 0 ≤ R0 := le_max_right _ _
  have hM : 0 ≤ M := le_max_right _ _
  obtain ⟨r₀, hr₀, C14, hC14, N₃, hvel⟩ := exact_vel_grid d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT
    Tst hTT hTst ζ hζ δ R0 Rr hδ hR0 hRr
  let p : ℝ := ((d-q : ℕ) : ℝ)
  let a := p/2 + orbitExcess d q s
  have hp2 : 2 ≤ p := by unfold p; exact_mod_cast hp
  have he0 : 0 ≤ orbitExcess d q s := le_max_right _ _
  have ha1 : 1 ≤ a := by unfold a; linarith
  have ha0 := zero_le_one.trans ha1
  have hap : a < p := by unfold a; linarith
  obtain ⟨Ck, hCk, hck⟩ := le20_kernel q hq hp hs0 hK hδ (R := R0) (W := W)
    (fun x hx => (hKζ _ hx).2) hap hM
  obtain ⟨b₀, hb₀, hb₀₁, hbudget⟩ := le20_budget hR0 hTT hr₀ hb₁
  refine ⟨H₀, b₀, hb₀, ?_⟩
  intro H hH bst hbst hbst₀ φ φfar hφ
  obtain ⟨Cg, hCg, N₄, hgrad⟩ := hpt H hH bst hbst (hbst₀.trans hb₀₁) φ φfar hφ
  have hA : 0 ≤ le20A d q Rr := by unfold le20A; positivity
  have hθ := le20Theta_nonneg hap
  have hV : 0 ≤ le20Vol d R0 := ENNReal.toReal_nonneg
  have hv : 0 ≤ le20VelVol d R0 := ENNReal.toReal_nonneg
  have hQ : 0 ≤ le20Q0 d q R0 Rr a := by unfold le20Q0; positivity
  have hc : 0 ≤ c := (bump_c_pos hbump).le
  have hC : 0 ≤ le20Cg c M Ck Cg := by unfold le20Cg; positivity
  refine ⟨le20TimeConst p a R0 (le20Cg c M Ck Cg) (le20Vol d R0) C14 (le20A d q Rr)
      (le20Theta a p) (le20Q0 d q R0 Rr a), max (max N₁ N₂) (max N₃ N₄), ?_⟩
  intro N hN0 Ψ hΨ i j hij t ht k
  obtain ⟨⟨hn₁, hn₂⟩, hn₃₄⟩ := (show (N₁ ≤ N ∧ N₂ ≤ N) ∧ max N₃ N₄ ≤ N from
    ⟨max_le_iff.mp (max_le_iff.mp hN0).1, (max_le_iff.mp hN0).2⟩)
  obtain ⟨hn₃, hn₄⟩ := max_le_iff.mp hn₃₄
  have htT : t ∈ Icc (0 : ℝ) Tst := ⟨ht.1, ht.2.trans hTT.le⟩
  let b := bst / 2 ^ k
  have hb : 0 < b := by unfold b; positivity
  have hbbst : b ≤ bst := div_le_self hbst.le (one_le_pow₀ (by norm_num))
  obtain ⟨hbh, hbr, hbt, hρ⟩ := hbudget b hb (hbbst.trans hbst₀)
  have htb := (add_le_add_left ht.2 (Real.sqrt b)).trans hbt
  have hS : ∀ l, ∀ τ ∈ Icc (0 : ℝ) Tst, ∀ z, compDens f₀ Ψ l τ z ≠ 0 → z.1 ∈ K ∧ ‖z‖ ≤ R0 := by
    intro l τ hτ z hz
    obtain ⟨h1,h2⟩ := ((hN N hn₁ Ψ hΨ l).1 τ hτ).1 z hz
    exact ⟨h1, h2.trans (le_max_left _ _)⟩
  have hM' : ∀ l z, compDens f₀ Ψ l t z ≤ M :=
    fun l z => (((hN N hn₁ Ψ hΨ l).1 t htT).2.1 z).trans (le_max_left _ _)
  obtain ⟨_, _, hreg⟩ := hΨ.regular
  have hm := fun l => (hreg l t htT).1.continuous.measurable
  have hD := le20_ae q hq hp (hm i) (hm j) hRr
    (fun z hz => hr _ (hS i t htT z hz.ne').1) hM (hM' j)
    (fun z hz => (norm_snd_le z).trans (hS j t htT z hz).2)
  have hker := hck f₀ (count β q N) (side β N q) Ψ j t (hW N hn₂ j) (hm j)
    ((hN N hn₁ Ψ hΨ j).1 t htT).2.2.1 (hM' j) (hS j t htT)
  refine le_trans (le20_transfer hΨ hbump htT i j hM hCk hCg hb htb
    (fun z z' => ‖centeredKernel f₀ (count β q N) (side β N q) Ψ (angAvgForce s q hq) j t z z'‖)
    (fun z z' => ‖gradL s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t z z'‖) (fun _ _ => norm_nonneg _)
    (a := a) (p := p) (hM' i) (hM' j) hD
    (fun z z' hz hz' => hker z z' (hS i t htT z hz.ne').1 (hS j t htT z' hz'.ne').1)
    (hgrad N hn₄ Ψ hΨ i j hij t ht k)) ?_
  have hexp : (1/2:ℝ) - 2*orbitExcess d q s = 1/2 + p - 2*a := by unfold a; ring
  rw [hexp]
  refine le20_time volume _ _ (le20Weight_meas q hq a (hm i) (hm j)) (le20Hit_meas hΨ htT i j b)
    hb (hbh.trans (by norm_num)) ha1 hap.le hR0 hC hV hC14 hA hθ hQ hρ ?_ ?_
  · intro u hu
    have htu : t + u ≤ Tst := by linarith [hu.2]
    exact le20_hit hΨ htT i j hR0 hRr hC14 ha0 hap hb hu.1 htu (hρ u hu) hr hS
      (fun x hx => hvel N hn₃ Ψ hΨ i t htT u hu.1 (hu.2.trans hbr) htu b hb hbh x (hKζ x hx).2)
  · exact le20_mass q hq ha0 hap hRr (hm i) (fun z hz => (hS i t htT z hz.ne').2)
      (fun z hz => ⟨(hS j t htT z hz.ne').2, hr _ (hS j t htT z hz.ne').1⟩)

example : KineticRiesz.Impl.LaneA.LemEstAssembly.Le10gStmt := le10g
example : KineticRiesz.Impl.LaneA.LemEstAssembly.Le20Stmt := le20

end KineticRiesz.Pro.EqualGrid
