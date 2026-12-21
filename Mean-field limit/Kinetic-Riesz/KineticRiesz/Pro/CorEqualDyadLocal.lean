module
public import KineticRiesz.Pro.CorEqualKernel
public import KineticRiesz.Impl.LaneP.LemEst.LE10g
public import KineticRiesz.Impl.LaneJ.LemEst.Le19Final
public import KineticRiesz.Impl.LaneJ.LemEst.Le19Arith
public import KineticRiesz.Impl.LaneJ.LemEst.PairKernelChi

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA
open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneT.LemEst
open KineticRiesz.Impl.LaneP.LemEst KineticRiesz.Impl.LaneJ.LemEst.Le19Main
variable {β : ℝ}

open Classical in
theorem exact_le10e (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ i j : Fin N, i ≠ j → ∀ t ∈ Icc (0 : ℝ) T,
        (∀ z : Phase d, 0 < compDens f₀ Ψ i t z →
          Integrable (fun y : Phase d => angAvgForce s q hq z.1 y.1) (densMeas (compDens f₀ Ψ j t))) := by
  intro Tst hTT hTst ζ hζ
  obtain ⟨K, δ, Rb, Mb, B, e, N₀, hK, hδ, hKζ, he, hN⟩ :=
    exact_tc2 d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨CJ, Rr, hCJ, hRr, hJ⟩ :=
    KineticRiesz.Impl.LaneA.ThClass.exists_angAvgForce_moment d q s hs0 hq hp K hK δ hδ
  refine ⟨N₀, fun N hN0 Ψ hΨ i j _ t ht z hz => ?_⟩
  have htT : t ∈ Icc (0 : ℝ) Tst := ⟨ht.1, ht.2.trans hTT.le⟩
  have hi := ((hN N hN0 Ψ hΨ i).1 t htT).1
  have hj := (hN N hN0 Ψ hΨ j).1 t htT
  obtain ⟨hjK, hjM, hjP, -⟩ := hj
  have hzK := (hi z hz.ne').1
  have hzδ := (hKζ z.1 hzK).2
  obtain ⟨_, _, hreg⟩ := hΨ.regular
  have hmeas : Measurable (compDens f₀ Ψ j t) := (hreg j t htT).1.continuous.measurable
  have hM0 : 0 ≤ Mb := (KineticRiesz.Impl.LaneF.bump_nonneg hbump _).trans (hjM 0)
  have ha : (((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) * 1 < ((d - q : ℕ) : ℝ) := by
    have h2 : (2 : ℝ) ≤ ((d - q : ℕ) : ℝ) := by exact_mod_cast hp
    linarith
  have hmom := hJ z.1 hzK hzδ Rb Mb 1 (compDens f₀ Ψ j t) hM0 hmeas hjM
    (fun y hy => (norm_snd_le y).trans (hjK y hy).2)
    (fun y hy => ⟨(hjK y hy).1, (hKζ y.1 (hjK y hy).1).2⟩) le_rfl ha
  have hfin := KineticRiesz.Impl.LaneA.ThClass.kmBound_ne_top d q CJ Rr Rb Mb
    (((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) (le_refl (1 : ℝ))
    (m := densMeas (compDens f₀ Ψ j t) univ) (by rw [measure_univ]; exact ENNReal.one_ne_top)
  refine ⟨((KineticRiesz.Impl.LaneA.ThClass.measurable_angAvgForce_right s q hq z.1).comp
    measurable_fst).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.2 hfin)
  refine le_trans (le_of_eq ?_) hmom
  refine lintegral_congr fun y => ?_
  rw [Real.rpow_one, ofReal_norm]

open Classical in
theorem exact_le10f (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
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
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ i j : Fin N, i ≠ j → ∀ t ∈ Icc (0 : ℝ) T, ∀ k : ℕ,
        (∀ z z' : Phase d, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t z' →
          IntervalIntegrable
            (fun u => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t u z z')
            volume 0 (Real.sqrt (bst / 2 ^ k))) := by
  intro Tst hTT hTst ζ hζ χ hχs hχ0 hχ1
  obtain ⟨K, δ, Rb, Mb, B, e, N₀, hK, hδ, hKζ, he, hN⟩ :=
    exact_tc2 d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨W, N₁, hW⟩ := exact_exists_gridW (β := β) (q := q)
  obtain ⟨Bχ, -, hBχ⟩ := exists_bound_cutoff hχs.continuous hχ0 hχ1
  have hTT' : 0 < Tst - T := by linarith
  have hb0pos : 0 < min (1 / 2 : ℝ) ((Tst - T) ^ 2) := lt_min (by norm_num) (by positivity)
  refine ⟨0, min (1 / 2 : ℝ) ((Tst - T) ^ 2), hb0pos, fun H _ bst hbst hbstle φ φfar hφ => ?_⟩
  obtain ⟨Ck, hCk0, hCk⟩ := KineticRiesz.Impl.LaneA.LemEst.centeredKernel_pos_bound d q s hs0 hq hp K hK δ hδ
    (hφ.1.of_le (by exact_mod_cast le_top)) hφ.2.1 Rb
  refine ⟨max N₀ N₁, fun N hN0 Ψ hΨ i j _ t ht k z z' hz hz' => ?_⟩
  have htT : t ∈ Icc (0 : ℝ) Tst := ⟨ht.1, ht.2.trans hTT.le⟩
  have hTst0 : 0 ≤ Tst := htT.1.trans htT.2
  set b : ℝ := bst / 2 ^ k with hbdef
  have hb0 : 0 < b := by positivity
  have hbbst : b ≤ bst := div_le_self hbst.le (one_le_pow₀ (by norm_num))
  have hbhalf : b ≤ 1 / 2 := hbbst.trans (hbstle.trans (min_le_left _ _))
  have hbsq : b ≤ (Tst - T) ^ 2 := hbbst.trans (hbstle.trans (min_le_right _ _))
  set L : ℝ := Real.sqrt b with hLdef
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hLle : L ≤ Tst - T := by
    calc Real.sqrt b ≤ Real.sqrt ((Tst - T) ^ 2) := Real.sqrt_le_sqrt hbsq
      _ = Tst - T := Real.sqrt_sq hTT'.le
  have htL : t + L ≤ Tst := by linarith [ht.2]
  have hN0' : N₀ ≤ N := (le_max_left _ _).trans hN0
  have hN1' : N₁ ≤ N := (le_max_right _ _).trans hN0
  have hWN := hW N hN1'
  have hcont_h : Continuous h := hbump.1.continuous
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hTst0⟩
  have tc2 := fun (l : Fin N) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) Tst) => (hN N hN0' Ψ hΨ l).1 τ hτ
  obtain ⟨_, _, hreg⟩ := hΨ.regular
  have hcont : ∀ l : Fin N, ContinuousOn (fun p : ℝ × Phase d => h (Ψ l p.1 0 p.2))
      (Icc (0 : ℝ) Tst ×ˢ univ) :=
    fun l => continuousOn_hflow l (fun τ hτ y => ⟨_, (tc2 l τ hτ).2.2.2.2.2.2 y⟩)
  have hdb : ∀ (l : Fin N) (τ : ℝ), τ ∈ Icc (0 : ℝ) Tst → ∀ y : Phase d, 0 < h (Ψ l τ 0 y) →
      DifferentiableAt ℝ (fun v => h (Ψ l τ 0 (y.1, v))) y.2 ∧
      ‖fderiv ℝ (fun v => h (Ψ l τ 0 (y.1, v))) y.2‖ ≤ max B 0 := by
    intro l τ hτ y hy
    have hU : IsOpen {y : Phase d | 0 < h (Ψ l τ 0 y)} :=
      isOpen_lt continuous_const (hcont_h.comp (hΨ.flow_continuous l τ hτ 0 h0mem))
    obtain ⟨hd1, hd2⟩ := diffAt_inr_of_contDiffOn hU (tc2 l τ hτ).2.2.2.2.1
      (show y ∈ {y : Phase d | 0 < h (Ψ l τ 0 y)} from hy)
    exact ⟨hd1, hd2.trans (((tc2 l τ hτ).2.2.2.2.2.1 y hy 1 (by norm_num)).trans (le_max_left _ _))⟩
  have hM0 : 0 ≤ Mb := (bump_nonneg hbump _).trans ((tc2 i t htT).2.1 0)
  have hBχ0 : 0 ≤ Bχ := (abs_nonneg _).trans (hBχ 0)
  set Kb : ℝ := Ck * W * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
    (1 + Mb * b ^ (((d - q : ℕ) : ℝ))) with hKb
  set Cs : ℝ := Bχ * (2 * (H * Real.log N)) ^ 2 * max B 0 with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  have hterm : ∀ (a a' : Fin N) (z₁ z₂ : Phase d), 0 < compDens f₀ Ψ a t z₁ →
      0 < compDens f₀ Ψ a' t z₂ → ∀ u ∈ Icc (0 : ℝ) L,
      ‖cutScore f₀ h χ H Ψ a (t + u) (Ψ a t (t + u) z₁)
        (centeredKernel f₀ (count β q N) (side β N q) Ψ (dyadicPiece s q hq φ b) a' (t + u) (Ψ a t (t + u) z₁)
          (Ψ a' t (t + u) z₂))‖ ≤ Cs * Kb := by
    intro a a' z₁ z₂ h1 h2 u hu
    have hτ : t + u ∈ Icc (0 : ℝ) Tst := ⟨by linarith [ht.1, hu.1], by linarith [hu.2]⟩
    have hwpos : 0 < compDens f₀ Ψ a (t + u) (Ψ a t (t + u) z₁) :=
      (compDens_transport hΨ a htT hτ z₁) ▸ h1
    have hw'pos : 0 < compDens f₀ Ψ a' (t + u) (Ψ a' t (t + u) z₂) :=
      (compDens_transport hΨ a' htT hτ z₂) ▸ h2
    have hKa := (tc2 a (t + u) hτ).1 _ hwpos.ne'
    have hWnn : 0 ≤ W := ((mul_nonneg (Nat.cast_nonneg _)
      (KineticRiesz.Impl.LaneA.LemEst.gridWeight_nonneg (count β q N) (side β N q) a'))).trans (hWN a')
    have hk := hCk b hb0 hbhalf f₀ (count β q N) (side β N q) Ψ a' (t + u) (Ψ a t (t + u) z₁) (Ψ a' t (t + u) z₂) Mb W hM0
      (hWN a') (hreg a' (t + u) hτ).1.continuous.measurable ((tc2 a' (t + u) hτ).2.1)
      (fun y hy => ⟨((tc2 a' (t + u) hτ).1 y hy).1, (hKζ y.1 ((tc2 a' (t + u) hτ).1 y hy).1).2,
        (norm_snd_le y).trans ((tc2 a' (t + u) hτ).1 y hy).2⟩)
      hKa.1 (hKζ _ hKa.1).2 hw'pos
    have hind : ((if gridDist q hq (Ψ a t (t + u) z₁).1 (Ψ a' t (t + u) z₂).1 ≤ 2 * b then (1 : ℝ) else 0) +
        Mb * b ^ (((d - q : ℕ) : ℝ))) ≤ 1 + Mb * b ^ (((d - q : ℕ) : ℝ)) := by
      split_ifs <;> simp
    have hk' : ‖centeredKernel f₀ (count β q N) (side β N q) Ψ (dyadicPiece s q hq φ b) a' (t + u)
        (Ψ a t (t + u) z₁) (Ψ a' t (t + u) z₂)‖ ≤ Kb :=
      hk.trans (mul_le_mul_of_nonneg_left hind (by positivity))
    obtain ⟨hdf, hnb⟩ := hdb a (t + u) hτ _ (hpos_of_compDens_pos hbump hwpos)
    have hcs := abs_cutScore_le_bump hbump χ H Ψ a (t + u) (Ψ a t (t + u) z₁)
      (centeredKernel f₀ (count β q N) (side β N q) Ψ (dyadicPiece s q hq φ b) a' (t + u) (Ψ a t (t + u) z₁)
        (Ψ a' t (t + u) z₂)) hBχ hχ0 hdf
    rw [Real.norm_eq_abs]
    refine hcs.trans ?_
    have hnn : 0 ≤ Bχ * (2 * (H * Real.log N)) ^ 2 := by positivity
    calc Bχ * (2 * (H * Real.log N)) ^ 2 *
          ‖fderiv ℝ (fun v => h (Ψ a (t + u) 0 ((Ψ a t (t + u) z₁).1, v))) (Ψ a t (t + u) z₁).2‖ *
          ‖centeredKernel f₀ (count β q N) (side β N q) Ψ (dyadicPiece s q hq φ b) a' (t + u) (Ψ a t (t + u) z₁)
            (Ψ a' t (t + u) z₂)‖
        ≤ Bχ * (2 * (H * Real.log N)) ^ 2 * max B 0 * Kb :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnb hnn) hk' (norm_nonneg _) (by positivity)
      _ = Cs * Kb := rfl
  have hbound : ∀ u ∈ Icc (0 : ℝ) L,
      ‖transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u z z'‖ ≤ Cs * Kb + Cs * Kb := by
    intro u hu
    unfold transKernel pairKernel
    exact (norm_add_le _ _).trans (add_le_add (hterm i j z z' hz hz' u hu) (hterm j i z' z hz' hz u hu))
  have hJmeas := measurable_dyadicPiece (d := d) s q hq hφ.1.continuous b
  have hm1 := meas_cutTerm (χ := χ) hbump hΨ hTst0 H hJmeas i j htT hL0 htL z z' (hcont i) (hcont j)
    (fun τ hτ y hy => (hdb i τ hτ y hy).1) hz
  have hm2 := meas_cutTerm (χ := χ) hbump hΨ hTst0 H hJmeas j i htT hL0 htL z' z (hcont j) (hcont i)
    (fun τ hτ y hy => (hdb j τ hτ y hy).1) hz'
  have hmeas : AEStronglyMeasurable
      (fun u => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u z z') (volume.restrict (Icc 0 L)) := by
    simp only [transKernel, pairKernel]
    exact hm1.add hm2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL0]
  exact Integrable.of_bound (μ := volume.restrict (Ioc 0 L))
    (hmeas.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)) (Cs * Kb + Cs * Kb)
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu => hbound u ⟨hu.1.le, hu.2⟩))

open Classical in
theorem exact_le10g (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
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
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ i j : Fin N, i ≠ j → ∀ t ∈ Icc (0 : ℝ) T, ∀ k : ℕ,
        (∀ z z' : Phase d, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t z' →
          DifferentiableAt ℝ (fun v : Pos d =>
            avgU s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t (z.1, v) z') z.2) := by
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
  refine ⟨max (max (max N₀ N₁) (max N₂ N₃)) N₄, fun N hN0 Ψ hΨ i j hij t ht k z z' hz hz' => ?_⟩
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
  have hLb : L ≤ 1 :=
    (Real.sqrt_le_sqrt (hbhalf.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))).trans_eq Real.sqrt_one
  have tc2 := fun (l : Fin N) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) Tst) => (hN N hN0' Ψ hΨ l).1 τ hτ
  obtain ⟨_, _, hreg⟩ := hΨ.regular
  have hWN := hW N hN1'
  have hM0 : 0 ≤ Mb := (bump_nonneg hbump _).trans ((tc2 i t htT).2.1 0)
  have hWnn : 0 ≤ W := ((mul_nonneg (Nat.cast_nonneg _)
      (KineticRiesz.Impl.LaneA.LemEst.gridWeight_nonneg (count β q N) (side β N q) i))).trans (hWN i)
  -- positivity of the density at `(z.1, v)` for `v` near `z.2`
  have hopen : IsOpen {v : Pos d | 0 < compDens f₀ Ψ i t (z.1, v)} :=
    isOpen_lt continuous_const ((hreg i t htT).1.continuous.comp (Continuous.prodMk continuous_const continuous_id))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen z.2 (show 0 < compDens f₀ Ψ i t (z.1, z.2) from hz)
  have hlog0 : 0 ≤ Real.log N := Real.log_natCast_nonneg _
  set Gχ : ℝ := cχ * (2 * (H * Real.log N)) ^ 2 with hGχ
  set G1 : ℝ := cG * ((2 * (H * Real.log N)) ^ 2 + (2 * (H * Real.log N)) ^ 3) with hG1
  have hGχ0 : 0 ≤ Gχ := by positivity
  have hG10 : 0 ≤ G1 := by positivity
  set Cb : ℝ := C * W * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) * (1 + L / b) *
    (1 + Mb * b ^ (((d - q : ℕ) : ℝ))) * (Gχ * (1 + Cx) + G1 * Cv) with hCb
  have hkey : ∀ u ∈ Ioc 0 L, ∀ v ∈ ball z.2 ε,
      DifferentiableAt ℝ (fun v' => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u (z.1, v') z') v ∧
      ‖fderiv ℝ (fun v' => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u (z.1, v') z') v‖ ≤ Cb := by
    intro u hu v hv
    have hu0 : 0 ≤ u := hu.1.le
    have htu : t + u ≤ Tst := by linarith [ht.2, hu.2, hLle]
    have hτ : t + u ∈ Icc (0 : ℝ) Tst := ⟨by linarith [ht.1], htu⟩
    have hzv : 0 < compDens f₀ Ψ i t (z.1, v) := hball hv
    have hposi : 0 < compDens f₀ Ψ i (t + u) (Ψ i t (t + u) (z.1, v)) :=
      (compDens_transport hΨ i htT hτ (z.1, v)) ▸ hzv
    have hposj : 0 < compDens f₀ Ψ j (t + u) (Ψ j t (t + u) z') :=
      (compDens_transport hΨ j htT hτ z') ▸ hz'
    have hsi := hsc N hN3' Ψ hΨ i (t + u) hτ H hH0 _ hposi
    have hsj := hsc N hN3' Ψ hΨ j (t + u) hτ H hH0 _ hposj
    obtain ⟨DA, hDA, -, hDAn⟩ := hsi.2
    obtain ⟨DY, hDY, hDYx, hDYv⟩ := hfl N hN2' Ψ hΨ i t htT u hu0 htu (z.1, v)
    have h17 := hC b hb0 hbhalf f₀ h χ H (count β q N) (side β N q) Ψ i j t u (z.1, v) z' Mb W Gχ G1 Cx Cv hu0 hM0 hGχ0 hG10
      hCx hCv hWN (fun l => (hreg l (t + u) hτ).1.continuous.measurable) (fun l y => (tc2 l (t + u) hτ).2.1 y)
      (fun l y hy => ⟨((tc2 l (t + u) hτ).1 y hy).1, (hKζ y.1 ((tc2 l (t + u) hτ).1 y hy).1).2,
        (norm_snd_le y).trans ((tc2 l (t + u) hτ).1 y hy).2⟩)
      hposi hposj hsi.1.2 hsj.1.2 DA hDA hDAn DY hDY hDYx hDYv
    refine ⟨h17.1, h17.2.trans ?_⟩
    have hind : ((if gridDist q hq (Ψ i t (t + u) (z.1, v)).1 (Ψ j t (t + u) z').1 ≤ 2 * b then (1 : ℝ) else 0) +
        Mb * b ^ (((d - q : ℕ) : ℝ))) ≤ 1 + Mb * b ^ (((d - q : ℕ) : ℝ)) := by
      split_ifs <;> simp
    have hGnn : 0 ≤ Gχ * (1 + Cx) + G1 * Cv := by positivity
    have hu1 : 1 + u / b ≤ 1 + L / b := by
      have : u / b ≤ L / b := div_le_div_of_nonneg_right hu.2 hb0.le
      linarith
    have hbp : 0 ≤ C * W * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) := by positivity
    rw [hCb]
    gcongr
  have hmeas : ∀ v ∈ ball z.2 ε, AEStronglyMeasurable
      (fun u => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u (z.1, v) z')
      (volume.restrict (Ioc 0 (Real.sqrt b))) := fun v hv =>
    (h10fN N hN4' Ψ hΨ i j hij t ht k (z.1, v) z' (hball hv) hz').1.aestronglyMeasurable
  have hint := h10fN N hN4' Ψ hΨ i j hij t ht k z z' hz hz'
  have hfd := (hasFDerivAt_avgU_of_uniform s hq f₀ h χ H φ (count β q N) (side β N q) Ψ hb0 i j t z z' hε hmeas hint
    (fun u hu v hv => (hkey u hu v hv).1) (fun u hu v hv => (hkey u hu v hv).2)).1
  exact hfd.differentiableAt

open Classical in
theorem exact_le19_core (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∀ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → (∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) →
      (∀ r : ℝ, 1 ≤ r → χ r = 1) →
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → (∀ r : ℝ, φ r ≠ 0 → r ∈ Icc (1 / 2 : ℝ) 2) →
    ∀ H : ℝ, 0 ≤ H →
    ∃ Ak : ℝ, 0 ≤ Ak ∧ ∃ N₀ : ℕ, ∀ b : ℝ, 0 < b → b ≤ 1 / 2 → ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ i j : Fin N, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u : ℝ, 0 ≤ u → t + u ≤ Tst →
      ∀ w z' : Phase d, 0 < compDens f₀ Ψ i t w → 0 < compDens f₀ Ψ j t z' →
        |transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u w z'| ≤
            Ak * (1 + Real.log N) ^ 3 * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) ∧
        DifferentiableAt ℝ (fun v : Pos d => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u (w.1, v) z')
          w.2 ∧
        ‖fderiv ℝ (fun v : Pos d => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u (w.1, v) z') w.2‖ ≤
          Ak * (1 + Real.log N) ^ 3 * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
            (1 + u / b) := by
  intro Tst hTT hTst ζ hζ χ hχs hχ0 hχ1 φ hφ1 hφs H hH
  obtain ⟨K, δ, Rb, Mb, B, e, N₀, hK, hδ, hKζ, he, hNt⟩ :=
    exact_tc2 d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨W, N₁, hW⟩ := exact_exists_gridW (β := β) (q := q)
  obtain ⟨Cx, Cv, hCx, hCv, N₂, hfl⟩ := exact_vel_bounds d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨cχ, cG, hcχ, hcG, N₃, hsc⟩ := exact_score_bounds d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχs hχ0 hχ1
  obtain ⟨C0, hC0, hk0⟩ := KineticRiesz.Impl.LaneJ.LemEst.PairChi.pairKernel_pos_bound_chi d q s hs0 hq hp K hK δ hδ hφ1 hφs Rb
  obtain ⟨C1, hC1, hk1⟩ := pairKernel_fderiv_bound d q s hs0 hq hp K hK δ hδ hφ1 hφs Rb
  obtain ⟨W', hW0, hW'⟩ : ∃ W' : ℝ, 0 ≤ W' ∧ ∀ N : ℕ, N₁ ≤ N → ∀ j : Fin N,
      (N : ℝ) * gridWeight (count β q N) (side β N q) j ≤ W' :=
    ⟨max W 0, le_max_right _ _, fun N hN j => (hW N hN j).trans (le_max_left _ _)⟩
  obtain ⟨M', hM0, hM'⟩ : ∃ M' : ℝ, 0 ≤ M' ∧ Mb ≤ M' := ⟨max Mb 0, le_max_right _ _, le_max_left _ _⟩
  have hX1 : 0 ≤ C0 * cχ * (2 * H) ^ 2 * W' * (1 + M') := by positivity
  have hX2 : 0 ≤ C1 * W' * (1 + M') *
      (cχ * (2 * H) ^ 2 * (1 + Cx) + cG * ((2 * H) ^ 2 + (2 * H) ^ 3) * Cv) := by positivity
  refine ⟨C0 * cχ * (2 * H) ^ 2 * W' * (1 + M') + C1 * W' * (1 + M') *
      (cχ * (2 * H) ^ 2 * (1 + Cx) + cG * ((2 * H) ^ 2 + (2 * H) ^ 3) * Cv), add_nonneg hX1 hX2,
    max (max N₀ N₁) (max N₂ N₃), fun b hb hb2 N hN Ψ hΨ i j t ht u hu0 htu w z' hw hz' => ?_⟩
  have hN0' : N₀ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN1' : N₁ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN2' : N₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN3' : N₃ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hτ : t + u ∈ Icc (0 : ℝ) Tst := ⟨by linarith [ht.1], htu⟩
  have hb1 : b ≤ 1 := hb2.trans (by norm_num)
  have tc2 := fun (l : Fin N) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) Tst) => (hNt N hN0' Ψ hΨ l).1 τ hτ
  obtain ⟨_, _, hreg⟩ := hΨ.regular
  have hWN := hW' N hN1'
  have hmeas : ∀ l, Measurable (compDens f₀ Ψ l (t + u)) :=
    fun l => (hreg l (t + u) hτ).1.continuous.measurable
  have hfM : ∀ l y, compDens f₀ Ψ l (t + u) y ≤ M' :=
    fun l y => ((tc2 l (t + u) hτ).2.1 y).trans hM'
  have hfS : ∀ l y, compDens f₀ Ψ l (t + u) y ≠ 0 →
      y.1 ∈ K ∧ (∀ k, δ ≤ planeRadius q hq k y.1) ∧ ‖y.2‖ ≤ Rb :=
    fun l y hy => ⟨((tc2 l (t + u) hτ).1 y hy).1, (hKζ y.1 ((tc2 l (t + u) hτ).1 y hy).1).2,
      (norm_snd_le y).trans ((tc2 l (t + u) hτ).1 y hy).2⟩
  have hposi : 0 < compDens f₀ Ψ i (t + u) (Ψ i t (t + u) w) :=
    (compDens_transport hΨ i ht hτ w) ▸ hw
  have hposj : 0 < compDens f₀ Ψ j (t + u) (Ψ j t (t + u) z') :=
    (compDens_transport hΨ j ht hτ z') ▸ hz'
  have hsi := hsc N hN3' Ψ hΨ i (t + u) hτ H hH _ hposi
  have hsj := hsc N hN3' Ψ hΨ j (t + u) hτ H hH _ hposj
  obtain ⟨DA, hDA, -, hDAn⟩ := hsi.2
  obtain ⟨DY, hDY, hDYx, hDYv⟩ := hfl N hN2' Ψ hΨ i t ht u hu0 htu w
  have hℓ : 0 ≤ Real.log N := Real.log_natCast_nonneg _
  have hGχ0 : 0 ≤ cχ * (2 * (H * Real.log N)) ^ 2 := by positivity
  have hG10 : 0 ≤ cG * ((2 * (H * Real.log N)) ^ 2 + (2 * (H * Real.log N)) ^ 3) := by positivity
  have hind : ((if gridDist q hq (Ψ i t (t + u) w).1 (Ψ j t (t + u) z').1 ≤ 2 * b then (1 : ℝ) else 0)) ≤ 1 := by
    split_ifs <;> norm_num
  have h17a := hk0 b hb hb2 f₀ h χ H (count β q N) (side β N q) Ψ i j (t + u) (Ψ i t (t + u) w) (Ψ j t (t + u) z') M' W'
    (cχ * (2 * (H * Real.log N)) ^ 2) hM0 hWN hmeas hfM hfS hsi.1.2 hsj.1.2 hposi hposj
  have h17b := hk1 b hb hb2 f₀ h χ H (count β q N) (side β N q) Ψ i j t u w z' M' W'
    (cχ * (2 * (H * Real.log N)) ^ 2)
    (cG * ((2 * (H * Real.log N)) ^ 2 + (2 * (H * Real.log N)) ^ 3)) Cx Cv hu0 hM0 hGχ0 hG10 hCx hCv
    hWN hmeas hfM hfS hposi hposj hsi.1.2 hsj.1.2 DA hDA hDAn DY hDY hDYx hDYv
  refine ⟨?_, h17b.1, ?_⟩
  · refine h17a.trans ((KineticRiesz.Impl.LaneJ.LemEst.Le19Arith.abs_arith hC0 hcχ hW0 hM0 hb hb1 (Nat.cast_nonneg _) hℓ hind).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hX2)
      (by positivity)) (by positivity)
  · refine h17b.2.trans ((KineticRiesz.Impl.LaneJ.LemEst.Le19Arith.der_arith hC1 hcχ hcG hH hW0 hM0 hCx hCv hb hb1 (Nat.cast_nonneg _) hℓ hu0
      hind).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hX1) (by positivity)) (by positivity)) (by positivity)

open Classical in
theorem exact_le19 (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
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
        Real.sqrt (bst / 2 ^ k) ≤ Tst - T →
        (∀ z z' : Phase d, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t z' →
          |avgU s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t z z'| ≤
              C * (1 + Real.log N) ^ C *
                (bst / 2 ^ k) ^ (1 / 2 - (((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) ∧
            ‖gradL s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst / 2 ^ k) i j t z z'‖ ≤
              C * (1 + Real.log N) ^ C *
                (bst / 2 ^ k) ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s))) := by
  intro Tst hTT hTst ζ hζ χ hχs hχ0 hχ1
  obtain ⟨H₁, b₁, hb₁, h10f⟩ := exact_le10f d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχs hχ0 hχ1
  have hcore := exact_le19_core d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχs hχ0 hχ1
  refine ⟨max H₁ 0, min b₁ (1 / 2 : ℝ), lt_min hb₁ (by norm_num),
    fun H hH bst hbst hbstle φ φfar hφ => ?_⟩
  have hH1 : H₁ ≤ H := (le_max_left _ _).trans hH
  have hH0 : 0 ≤ H := (le_max_right _ _).trans hH
  obtain ⟨N₄, h10fN⟩ := h10f H hH1 bst hbst (hbstle.trans (min_le_left _ _)) φ φfar hφ
  obtain ⟨Ak, hAk0, N₅, hk⟩ := hcore φ (hφ.1.of_le (by exact_mod_cast le_top)) hφ.2.1 H hH0
  refine ⟨max (2 * Ak) 3, max N₄ N₅, fun N hN Ψ hΨ i j hij t ht k hwin z z' hz hz' => ?_⟩
  have hN4 : N₄ ≤ N := (le_max_left _ _).trans hN
  have hN5 : N₅ ≤ N := (le_max_right _ _).trans hN
  have htT : t ∈ Icc (0 : ℝ) Tst := ⟨ht.1, ht.2.trans hTT.le⟩
  set b : ℝ := bst / 2 ^ k with hbdef
  have hb0 : 0 < b := by positivity
  have hbbst : b ≤ bst := div_le_self hbst.le (one_le_pow₀ (by norm_num))
  have hbhalf : b ≤ 1 / 2 := hbbst.trans (hbstle.trans (min_le_right _ _))
  set L : ℝ := Real.sqrt b with hLdef
  have hL0 : 0 < L := Real.sqrt_pos.2 hb0
  have hℓ : 0 ≤ Real.log N := Real.log_natCast_nonneg _
  have hC3 : (3 : ℝ) ≤ max (2 * Ak) 3 := le_max_right _ _
  have hC2 : 2 * Ak ≤ max (2 * Ak) 3 := le_max_left _ _
  have hAC : Ak ≤ max (2 * Ak) 3 := by linarith
  have hBnn : 0 ≤ Ak * (1 + Real.log N) ^ 3 * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) := by
    positivity
  have htu : ∀ u ∈ Ioc 0 L, t + u ≤ Tst := fun u hu => by linarith [ht.2, hu.2, hwin]
  -- the value bound
  have habs : ∀ u ∈ Ioc 0 L, ‖(1 - u / L) * transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u z z'‖ ≤
      Ak * (1 + Real.log N) ^ 3 * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) := by
    intro u hu
    have hv := (hk b hb0 hbhalf N hN5 Ψ hΨ i j t htT u hu.1.le (htu u hu) z z' hz hz').1
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |1 - u / L| * |transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u z z'|
        ≤ 1 * (Ak * (1 + Real.log N) ^ 3 * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s))) :=
          mul_le_mul (weight_abs_le hL0 hu) hv (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine ⟨?_, ?_⟩
  · have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L)
      (f := fun u => (1 - u / L) * transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u z z')
      (by rw [Set.uIoc_of_le hL0.le]; exact habs)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hL0] at hint
    have hav : |avgU s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t z z'| ≤ _ := hint
    exact hav.trans ((mul_comm _ _).le.trans (KineticRiesz.Impl.LaneJ.LemEst.Le19Arith.avg_main hAk0 hℓ hb0 hAC hC3))
  · -- the gradient bound
    have hopen : IsOpen {v : Pos d | 0 < compDens f₀ Ψ i t (z.1, v)} := by
      obtain ⟨_, _, hreg⟩ := hΨ.regular
      exact isOpen_lt continuous_const ((hreg i t htT).1.continuous.comp
        (Continuous.prodMk continuous_const continuous_id))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen z.2
      (show 0 < compDens f₀ Ψ i t (z.1, z.2) from hz)
    have hkey : ∀ u ∈ Ioc 0 L, ∀ v ∈ ball z.2 ε,
        DifferentiableAt ℝ (fun v' => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u (z.1, v') z') v ∧
        ‖fderiv ℝ (fun v' => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u (z.1, v') z') v‖ ≤
          Ak * (1 + Real.log N) ^ 3 * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
            (1 + L / b) := by
      intro u hu v hv
      have hr := hk b hb0 hbhalf N hN5 Ψ hΨ i j t htT u hu.1.le (htu u hu) (z.1, v) z' (hball hv) hz'
      refine ⟨hr.2.1, hr.2.2.trans (mul_le_mul_of_nonneg_left ?_ hBnn)⟩
      have : u / b ≤ L / b := div_le_div_of_nonneg_right hu.2 hb0.le
      linarith
    have hmeas : ∀ v ∈ ball z.2 ε, AEStronglyMeasurable
        (fun u => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u (z.1, v) z')
        (volume.restrict (Ioc 0 (Real.sqrt b))) := fun v hv =>
      (h10fN N hN4 Ψ hΨ i j hij t ht k (z.1, v) z' (hball hv) hz').1.aestronglyMeasurable
    have hint := h10fN N hN4 Ψ hΨ i j hij t ht k z z' hz hz'
    have hfd := (hasFDerivAt_avgU_of_uniform s hq f₀ h χ H φ (count β q N) (side β N q) Ψ hb0 i j t z z' hε hmeas hint
      (fun u hu v hv => (hkey u hu v hv).1) (fun u hu v hv => (hkey u hu v hv).2)).2
    rw [hfd]
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L)
      (f := fun u => (1 - u / L) • fderiv ℝ
        (fun v' => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u (z.1, v') z') z.2)
      (C := Ak * (1 + Real.log N) ^ 3 * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
        (1 + L / b))
      (by
        rw [Set.uIoc_of_le hL0.le]
        intro u hu
        rw [norm_smul, Real.norm_eq_abs]
        calc |1 - u / L| * ‖fderiv ℝ
              (fun v' => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u (z.1, v') z') z.2‖
            ≤ 1 * (Ak * (1 + Real.log N) ^ 3 * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
              (1 + L / b)) :=
              mul_le_mul (weight_abs_le hL0 hu) (hkey u hu z.2 (mem_ball_self hε)).2 (norm_nonneg _)
                zero_le_one
          _ = _ := one_mul _)
    rw [sub_zero, abs_of_pos hL0] at hI
    exact hI.trans (KineticRiesz.Impl.LaneJ.LemEst.Le19Arith.grad_main hAk0 hℓ hb0 hbhalf hC2 hC3)

end KineticRiesz.Pro.EqualGrid
