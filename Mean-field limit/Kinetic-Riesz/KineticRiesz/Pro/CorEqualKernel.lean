module
public import KineticRiesz.Pro.CorEqualCompareDeriv
public import KineticRiesz.Pro.CorEqualPaths
public import KineticRiesz.Impl.LaneA.LemEstTC2
public import KineticRiesz.Impl.LaneT.LemEst.KernelBounds

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA
open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneT.LemEst

variable {d q : ℕ} {β : ℝ}

theorem exact_exists_gridW :
    ∃ W : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ i : Fin n,
      (n:ℝ)*gridWeight (count β q n) (side β n q) i ≤ W := by
  refine ⟨1,1,fun n hn i => ?_⟩
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [show count β q n = size β q n by rfl,side_gridWeight β q hn,mul_inv_cancel₀ hn']

open Classical in
theorem exact_tc2 (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∃ (K : Set (Pos d)) (δ Rb M B : ℝ) (e : ℕ → ℝ) (N₀ : ℕ),
      IsCompact K ∧ 0 < δ ∧ (∀ x ∈ K, ζ x = 1 ∧ ∀ l, δ ≤ planeRadius q hq l x) ∧
      Tendsto e atTop (𝓝 0) ∧
      ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ i : Fin N,
        (∀ t ∈ Icc (0 : ℝ) Tst,
          (∀ y : Phase d, compDens f₀ Ψ i t y ≠ 0 → y.1 ∈ K ∧ ‖y‖ ≤ Rb) ∧
          (∀ y : Phase d, compDens f₀ Ψ i t y ≤ M) ∧
          IsProbabilityMeasure (densMeas (compDens f₀ Ψ i t)) ∧
          (∀ (α : Fin q → ℝ) (y : Phase d),
            compDens f₀ Ψ i t (phaseRotation q hq α y) = compDens f₀ Ψ i t y) ∧
          ContDiffOn ℝ 2 (fun z => h (Ψ i t 0 z)) {z | 0 < h (Ψ i t 0 z)} ∧
          (∀ z : Phase d, 0 < h (Ψ i t 0 z) → ∀ k : ℕ, k ≤ 2 →
            ‖iteratedFDeriv ℝ k (fun z' => h (Ψ i t 0 z')) z‖ ≤ B) ∧
          ∀ z : Phase d,
            HasFDerivWithinAt (fun p : ℝ × Phase d => h (Ψ i p.1 0 p.2))
              ((fderiv ℝ (fun z' => h (Ψ i t 0 z')) z).comp
                  (ContinuousLinearMap.snd ℝ ℝ (Phase d)) -
                (ContinuousLinearMap.fst ℝ ℝ (Phase d)).smulRight
                  (fderiv ℝ (fun z' => h (Ψ i t 0 z')) z
                    (z.2, ζ z.1 • selfForce s q hq (count β q N) (side β N q i) z.1 +
                      compField s f₀ (gridWeight (count β q N) (side β N q)) Ψ t z.1)))
              (Icc (0 : ℝ) Tst ×ˢ univ) (t, z)) ∧
        ∀ Φ : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ → ∀ t ∈ Icc (0 : ℝ) T,
          (∀ z : Phase d, f₀ z ≠ 0 → ‖Ψ i 0 t z - Φ t z‖ ≤ e N) ∧
          (q = 0 → densMeas (compDens f₀ Ψ i t) = pushDensity f₀ Φ t) := by
  intro Tst hTT hTst ζ hζ
  by_cases hT0 : Tst < 0
  · refine ⟨∅, 1, 0, 0, 0, fun _ => 0, 0, isCompact_empty, one_pos, fun x hx => hx.elim,
      tendsto_const_nhds, fun N _ Ψ _ i => ⟨fun t ht => absurd (ht.1.trans ht.2) (not_le.2 hT0),
      fun Φ _ t ht => absurd (ht.1.trans (ht.2.trans hTT.le)) (not_le.2 hT0)⟩⟩
  push Not at hT0
  have hd1 : 1 ≤ d := by omega
  have hsd1 : s + 1 < (d : ℝ) := by linarith
  have hζ' := hζ
  obtain ⟨-, -, -, -, Φr, hΦr, -⟩ := hζ'
  obtain ⟨K,δ,Rb,Mb,N₁,hK,hδ,hKζ,hKRM⟩ := exact_compFlow_KRM hd hs0 hs hbump hTst hT0 hζ hq0 hβ hrate
  obtain ⟨eΦ,N₂,heΦ,hclose⟩ := exact_compFlow_close hd hs0 hs hbump hTst hT0 hΦr hζ hq0 hβ hrate
  obtain ⟨B,N₃,hH⟩ := exact_compFlow_hess hd hs0 hs hbump hTst hT0 hζ hq0 hβ hrate
  let N₄ : ℕ := 0
  refine ⟨K, δ, Rb, Mb, B, eΦ, max (max N₁ N₂) (max N₃ N₄), hK, hδ, hKζ, heΦ,
    fun N hN Ψ hΨ i => ⟨fun t ht => ?_, fun Φ hΦ t ht => ?_⟩⟩
  · have hN1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
    have hN3 : N₃ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    exact ⟨(hKRM N hN1 Ψ hΨ i t ht).1, (hKRM N hN1 Ψ hΨ i t ht).2,
      (LemEstFlowMP.compFlow_measurePreserving hd1 hs0 hsd1 hbump hζ hΨ i t ht).2.2,
      LemEstInv.compDens_rot_invariant hd1 hs0 hsd1 hbump hζ hΨ i t ht,
      (hH N hN3 Ψ hΨ i t ht).1, (hH N hN3 Ψ hΨ i t ht).2,
      fun z => LemEstTransport.compFlow_transport hd1 hs0 hsd1 hbump hζ hΨ i ht z⟩
  · have hN2 : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
    have hN4 : N₄ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    have hTs : T ≤ Tst := hTT.le
    have ht' : t ∈ Icc (0 : ℝ) Tst := ⟨ht.1, ht.2.trans hTs⟩
    have heq : Φ t = Φr t := KineticRiesz.LaneA.rieszCharSol_eqOn_of_bump hd hs0 hs hbump hΦ
      (KineticRiesz.LaneA.rieszCharSol_mono hΦr hTs) t ht
    refine ⟨fun z _ => ?_, fun hq0' => ?_⟩
    · rw [heq, norm_sub_rev]
      exact hclose N hN2 Ψ hΨ i t ht' z
    · exact False.elim (hq0.ne' hq0')
theorem exact_force_unif (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) {q : ℕ}
    {hq : 2 * q ≤ d} {cb : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq cb h f₀) {Tst : ℝ}
    (hTst : ENNReal.ofReal Tst < rieszTMax s f₀) (hT : 0 ≤ Tst)
    {ζ : Pos d → ℝ} (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1) :
    ∃ (L : ℝ≥0) (Mf : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ i : Fin N, ∀ u ∈ Icc (0 : ℝ) Tst,
        LipschitzWith L (fun x => ζ x • selfForce s q hq (count β q N) (side β N q i) x +
          compField s f₀ (gridWeight (count β q N) (side β N q)) Ψ u x) ∧
        ∀ x, ‖ζ x • selfForce s q hq (count β q N) (side β N q i) x +
          compField s f₀ (gridWeight (count β q N) (side β N q)) Ψ u x‖ ≤ Mf := by
  have hd1 : 1 ≤ d := by omega
  have hsd1 : s + 1 < (d : ℝ) := by linarith
  have hf₀ : ∀ z, 0 ≤ f₀ z := Impl.LaneF.bump_nonneg hbump
  have hζ' := hζ
  obtain ⟨-, -, -, -, Φ, hΦ, -⟩ := hζ'
  obtain ⟨c, hc0, hC1⟩ := exact_compFlow_C1 hd hs0 hsd hbump hTst hT hΦ hζ hq0 hβ hrate
  have hε : (0 : ℝ) < 1 / (2 * (c + 1)) := by positivity
  have hcε : c * (1 / (2 * (c + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨N₁, hN₁⟩ := hC1 _ hε hcε
  obtain ⟨K, δ, Rb, Mb, N₂, -, -, -, hKRM⟩ := exact_compFlow_KRM hd hs0 hsd hbump hTst hT hζ hq0 hβ hrate
  obtain ⟨hf2, H₁, H₂, hH₁0, hH₂0, hH₁, hH₂⟩ := LemEstC2Field.bump_C2_bounds hbump
  obtain ⟨Cs0, hCs00, hev0⟩ := cutoff_self_iter_equal hs0 hζ hq0 hβ hrate 0
  obtain ⟨Cs1, hCs10, hev1⟩ := cutoff_self_iter_equal hs0 hζ hq0 hβ hrate 1
  have hℓ0 : 0 ≤ 2 * c := by positivity
  have hfc : 0 ≤ fieldConst d s Rb := fieldConst_nonneg hsd1 Rb
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((((hev0.and hev1).and
    (eventually_gt_atTop (0:ℕ))).and (eventually_ge_atTop N₁)).and
    (eventually_ge_atTop N₂))
  set Lg : ℝ≥0 := Real.toNNReal (H₁ * (2 * c)) with hLg
  set Lf : ℝ≥0 := Real.toNNReal (max (1 * ((Lg : ℝ) * fieldConst d s (Rb + 1)))
    (2 * (1 * (Mb * fieldConst d s Rb)))) with hLf
  refine ⟨Real.toNNReal Cs1 + Lf, Cs0 + 1 * (Mb * fieldConst d s Rb), N₀, fun N hN Ψ hΨ i u hu => ?_⟩
  obtain ⟨⟨⟨⟨hS0, hS1⟩, hnpos⟩, hN1⟩, hN2⟩ := hN₀ N hN
  have hW : ∑ j, |gridWeight (count β q N) (side β N q) j| = 1 := by
    rw [← sum_gridWeight (β:=β) (q:=q) hnpos]
    refine Finset.sum_congr rfl fun j _ => abs_of_nonneg ?_
    simp only [gridWeight]
    positivity
  obtain ⟨_, Mp, hC1p⟩ := LemEstFlowC1.compFlow_C1 hd1 hs0 hsd1 hf₀ hζ hΨ
  obtain ⟨_, _, hreg⟩ := hΨ.regular
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hT⟩
  have hGℓ : ∀ j, ∀ r ∈ Icc (0 : ℝ) Tst, ∀ z, ‖fderiv ℝ (Ψ j r 0) z‖ ≤ 2 * c := fun j r hr z => by
    have hl : LipschitzWith (2 * c).toNNReal (Ψ j r 0) := LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hℓ0]
      exact (hN₁ N hN1 Ψ hΨ j r hr x y).2
    exact (norm_fderiv_le_of_lipschitz ℝ hl).trans_eq (Real.coe_toNNReal _ hℓ0)
  have hGM : ∀ j, ∀ r ∈ Icc (0 : ℝ) Tst, ∀ z z',
      ‖fderiv ℝ (Ψ j r 0) z - fderiv ℝ (Ψ j r 0) z'‖ ≤ max Mp 0 * ‖z - z'‖ := fun j r hr z z' =>
    ((hC1p j r hr 0 h0T).2.2 z z').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  -- Lipschitz bound of the densities, uniform
  have hdensL : ∀ j, LipschitzWith Lg (compDens f₀ Ψ j u) := fun j => by
    refine lipschitzWith_of_nnnorm_fderiv_le (((hreg j u hu).1).differentiable (by norm_num)) fun y => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, hLg, Real.coe_toNNReal']
    exact (LemEstC2Field.comp_C2_bounds hf2 hH₁ hH₂ (hC1p j u hu 0 h0T).1 (le_max_right Mp 0) (hGℓ j u hu)
      (hGM j u hu) y).1.trans (le_max_left _ _)
  have hdensA : ∀ j y, |compDens f₀ Ψ j u y| ≤ Mb := fun j y => by
    rw [show compDens f₀ Ψ j u y = f₀ (Ψ j u 0 y) from rfl, abs_of_nonneg (hf₀ _)]
    exact (hKRM N hN2 Ψ hΨ j u hu).2 y
  have hdensR : ∀ j y, compDens f₀ Ψ j u y ≠ 0 → ‖y‖ ≤ Rb := fun j y hy =>
    ((hKRM N hN2 Ψ hΨ j u hu).1 y hy).2
  obtain ⟨hFb, hFL⟩ := compField_bound_lipschitz hd1 hs0 hsd1 f₀ (gridWeight (count β q N) (side β N q)) Ψ u hdensA hdensL
    hdensR
  rw [hW] at hFb hFL
  have hsc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => ζ y • selfForce s q hq (count β q N) (side β N q i) y) :=
    LemEstForce.contDiff_cutoffSelf s q hq hζ (count β q N) (side β N q i)
  have hSL : LipschitzWith (Real.toNNReal Cs1) (fun y => ζ y • selfForce s q hq (count β q N) (side β N q i) y) := by
    refine lipschitzWith_of_nnnorm_fderiv_le (hsc.differentiable (by simp)) fun y => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    have := hS1 i y
    rw [norm_iteratedFDeriv_one] at this
    exact this.trans (le_max_left _ _)
  refine ⟨hSL.add hFL, fun x => ?_⟩
  have hS0x : ‖ζ x • selfForce s q hq (count β q N) (side β N q i) x‖ ≤ Cs0 := by
    have := hS0 i x
    rwa [norm_iteratedFDeriv_zero] at this
  exact (norm_add_le _ _).trans (add_le_add hS0x (by simpa using hFb x))
theorem exact_vel_bounds (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∃ Cx Cv : ℝ, 0 ≤ Cx ∧ 0 ≤ Cv ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ i : Fin N, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u : ℝ, 0 ≤ u → t + u ≤ Tst →
      ∀ z : Phase d, ∃ DY : Pos d →L[ℝ] Phase d,
        HasFDerivAt (fun v => Ψ i t (t + u) (z.1, v)) DY z.2 ∧
        (∀ y : Pos d, ‖(DY y).1‖ ≤ Cx * u * ‖y‖) ∧ (∀ y : Pos d, ‖DY y‖ ≤ Cv * ‖y‖) := by
  intro Tst hTT hTst ζ hζ
  by_cases hT0 : 0 ≤ Tst
  swap
  · refine ⟨0, 0, le_rfl, le_rfl, 0, fun N _ Ψ _ i t ht => absurd (ht.1.trans ht.2) hT0⟩
  have hd1 : 1 ≤ d := by omega
  have hsd1 : s + 1 < (d : ℝ) := by linarith
  have hf₀ : ∀ z, 0 ≤ f₀ z := Impl.LaneF.bump_nonneg hbump
  obtain ⟨L, Mf, N₀, hUF⟩ := exact_force_unif hd hs0 hs hbump hTst hT0 hζ hq0 hβ hrate
  set Kp : ℝ := ((max 1 L : NNReal) : ℝ) with hKp
  have hKp0 : 0 ≤ Kp := NNReal.coe_nonneg _
  have hL0 : (0 : ℝ) ≤ L := L.2
  refine ⟨1 + L * Tst * Real.exp (Kp * Tst), Real.exp (Kp * Tst), by positivity, by positivity, N₀,
    fun N hN Ψ hΨ i t ht u hu htu z => ?_⟩
  obtain ⟨Lc, Mc, hC1⟩ := LemEstFlowC1.compFlow_C1 hd1 hs0 hsd1 hf₀ hζ hΨ
  have htu' : t + u ∈ Icc (0 : ℝ) Tst := ⟨by linarith [ht.1], htu⟩
  have hdiff : Differentiable ℝ (Ψ i t (t + u)) := ((hC1 i t ht (t + u) htu').1).differentiable one_ne_zero
  have hL : ∀ i : Fin N, ∀ u ∈ Icc (0 : ℝ) Tst, LipschitzWith L (fun x => ζ x • selfForce s q hq (count β q N) (side β N q i) x +
      compField s f₀ (gridWeight (count β q N) (side β N q)) Ψ u x) := fun i u hu => (hUF N hN Ψ hΨ i u hu).1
  obtain ⟨DY, hg⟩ : ∃ DY : Pos d →L[ℝ] Phase d, HasFDerivAt (fun v => Ψ i t (t + u) (z.1, v)) DY z.2 :=
    ⟨_, (hdiff (z.1, z.2)).hasFDerivAt.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))⟩
  have huT : u ≤ Tst := by linarith [ht.1]
  have hu0 : 0 ≤ u := hu
  have hexp : Real.exp (Kp * u) ≤ Real.exp (Kp * Tst) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left huT hKp0)
  have hCx : 1 + L * u * Real.exp (Kp * u) ≤ 1 + L * Tst * Real.exp (Kp * Tst) := by
    have h1 : (L : ℝ) * u ≤ L * Tst := mul_le_mul_of_nonneg_left huT hL0
    have h2 : (L : ℝ) * u * Real.exp (Kp * u) ≤ L * Tst * Real.exp (Kp * Tst) :=
      mul_le_mul h1 hexp (Real.exp_pos _).le (mul_nonneg hL0 (hT0))
    linarith
  refine ⟨DY, hg, fun y => ?_, fun y => ?_⟩
  · have hf1 : HasFDerivAt (fun v => (Ψ i t (t + u) (z.1, v)).1)
        ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp DY) z.2 :=
      (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp z.2 hg
    have hCx0 : 0 ≤ (1 + L * Tst * Real.exp (Kp * Tst)) * u := by positivity
    have hn := hf1.le_of_lip' hCx0 (Filter.Eventually.of_forall fun v => by
      have h := (compFlow_vel_diff hΨ hT0 hL i ht (b := t + u) (by linarith) htu (z.1, v) (z.1, z.2) rfl).1
      simp only [add_sub_cancel_left] at h
      refine h.trans ?_
      have : ‖((z.1, v) : Phase d).2 - ((z.1, z.2) : Phase d).2‖ = ‖v - z.2‖ := rfl
      rw [this]
      calc u * (1 + L * u * Real.exp (Kp * u)) * ‖v - z.2‖ ≤
            u * (1 + L * Tst * Real.exp (Kp * Tst)) * ‖v - z.2‖ := by gcongr
        _ = _ := by ring)
    calc ‖(DY y).1‖ = ‖((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp DY) y‖ := rfl
      _ ≤ ‖(ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp DY‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right hn (norm_nonneg y)
        calc _ ≤ ((1 + L * Tst * Real.exp (Kp * Tst)) * u) * ‖y‖ := this
          _ = _ := by ring
  · have hCv0 : 0 ≤ Real.exp (Kp * Tst) := (Real.exp_pos _).le
    have hn := hg.le_of_lip' hCv0 (Filter.Eventually.of_forall fun v => by
      have h := (compFlow_vel_diff hΨ hT0 hL i ht (b := t + u) (by linarith) htu (z.1, v) (z.1, z.2) rfl).2
      simp only [add_sub_cancel_left] at h
      refine h.trans ?_
      have : ‖((z.1, v) : Phase d) - ((z.1, z.2) : Phase d)‖ = ‖v - z.2‖ := by
        simp [Prod.norm_def]
      rw [this]
      calc ‖v - z.2‖ * Real.exp (Kp * u) ≤ ‖v - z.2‖ * Real.exp (Kp * Tst) := by gcongr
        _ = _ := by ring)
    exact (DY.le_opNorm y).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg y))
theorem exact_score_bounds (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∀ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → (∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) →
      (∀ r : ℝ, 1 ≤ r → χ r = 1) →
    ∃ cχ cG : ℝ, 0 ≤ cχ ∧ 0 ≤ cG ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ i : Fin N, ∀ τ ∈ Icc (0 : ℝ) Tst, ∀ H : ℝ, 0 ≤ H → ∀ w : Phase d, 0 < compDens f₀ Ψ i τ w →
        -- value of the cut score
        (|χ (H * Real.log N * h (Ψ i τ 0 w))| *
            ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i τ (w.1, v))) w.2‖ ≤
              cχ * ((h (Ψ i τ 0 w))⁻¹) ^ 2 ∧
         |χ (H * Real.log N * h (Ψ i τ 0 w))| *
            ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i τ (w.1, v))) w.2‖ ≤
              cχ * (2 * (H * Real.log N)) ^ 2) ∧
        -- derivative of the cut-off score field
        ∃ DA : Phase d →L[ℝ] (Pos d →L[ℝ] ℝ),
          HasFDerivAt (fun y : Phase d => χ (H * Real.log N * h (Ψ i τ 0 y)) •
            (if 0 < compDens f₀ Ψ i τ y then
              fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i τ (y.1, v))) y.2
             else (0 : Pos d →L[ℝ] ℝ))) DA w ∧
          ‖DA‖ ≤ cG * (((h (Ψ i τ 0 w))⁻¹) ^ 2 + ((h (Ψ i τ 0 w))⁻¹) ^ 3) ∧
          ‖DA‖ ≤ cG * ((2 * (H * Real.log N)) ^ 2 + (2 * (H * Real.log N)) ^ 3) := by

  intro Tst hTT hTst ζ hζ χ hχ h0 h1
  obtain ⟨B0, B1, hB0, hB1, hχB, hχ'B, hsupp', hsupp⟩ := chi_facts hχ h0 h1
  by_cases hT0 : 0 ≤ Tst
  swap
  · exact ⟨0, 0, le_rfl, le_rfl, 0, fun N _ Ψ _ i τ hτ => absurd (hτ.1.trans hτ.2) hT0⟩
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hT0⟩
  have hc : 0 < c := bump_c_pos hbump
  have hh : Continuous h := hbump.1.continuous
  obtain ⟨K, δ, Rb, M, B, e, N₁, -, -, -, -, hTC⟩ := exact_tc2 d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ, B' = max B 0 := ⟨_, rfl⟩
  have hB'0 : 0 ≤ B' := by rw [hB']; exact le_max_right _ _
  refine ⟨B0 * B', B0 * B' + (B1 + 2 * B0) * B' * B', by positivity, by positivity, N₁,
    fun N hN Ψ hΨ i τ hτ H hH w hw => ?_⟩
  obtain ⟨-, -, -, -, hCD, hiter, -⟩ := (hTC N hN Ψ hΨ i).1 τ hτ
  obtain ⟨g, hgdef⟩ : ∃ g : Phase d → ℝ, ∀ y, g y = h (Ψ i τ 0 y) := ⟨fun y => h (Ψ i τ 0 y), fun y => rfl⟩
  have hgfun : (fun z => h (Ψ i τ 0 z)) = g := funext fun z => (hgdef z).symm
  rw [hgfun] at hCD hiter
  simp only [← hgdef] at hCD hiter ⊢
  have hgc : Continuous g := by
    have : g = fun y => h (Ψ i τ 0 y) := funext hgdef
    rw [this]; exact hh.comp (hΨ.flow_continuous i τ hτ 0 h0T)
  have hμ : ∀ y, compDens f₀ Ψ i τ y = if 0 < g y then c * Real.exp (-1 / g y) else 0 := fun y => by
    rw [hgdef]; exact hbump.2.2.1 _
  have hwg : 0 < g w := by
    by_contra hneg
    rw [hμ] at hw
    simp only [hneg, ↓reduceIte] at hw
    exact lt_irrefl _ hw
  have hU : IsOpen {z | 0 < g z} := isOpen_lt continuous_const hgc
  have hCDa : ∀ y, 0 < g y → ContDiffAt ℝ 2 g y := fun y hy => hCD.contDiffAt (hU.mem_nhds hy)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = H * Real.log N := ⟨_, rfl⟩
  simp only [← hℓ]
  have hℓ0 : 0 ≤ ℓ := by
    rw [hℓ]; exact mul_nonneg hH (Real.log_nonneg (Nat.one_le_cast.2 (Fin.pos i)))
  have hscore : ∀ y, 0 < g y → fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i τ (y.1, v))) y.2 =
      ((g y)⁻¹ * (g y)⁻¹) • (fderiv ℝ g y).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) := fun y hy =>
    score_eq_of_bump hc hμ hgc hy ((hCDa y hy).differentiableAt (by norm_num))
  have hB1w : ‖fderiv ℝ g w‖ ≤ B' := by
    have := hiter w hwg 1 (by norm_num)
    rw [norm_iteratedFDeriv_one] at this
    exact this.trans (by rw [hB']; exact le_max_left _ _)
  have hB2w : ‖fderiv ℝ (fderiv ℝ g) w‖ ≤ B' := by
    have := hiter w hwg 2 le_rfl
    calc ‖fderiv ℝ (fderiv ℝ g) w‖ = ‖iteratedFDeriv ℝ 1 (fderiv ℝ g) w‖ := (norm_iteratedFDeriv_one _).symm
      _ = ‖iteratedFDeriv ℝ (1 + 1) g w‖ := norm_iteratedFDeriv_fderiv
      _ ≤ B' := this.trans (by rw [hB']; exact le_max_left _ _)
  have hιpos : 0 < (g w)⁻¹ := inv_pos.2 hwg
  have ha : |χ (ℓ * g w)| ≤ B0 := hχB _
  have ha' : |deriv χ (ℓ * g w)| ≤ B1 := hχ'B _
  have hsupA' : |deriv χ (ℓ * g w)| ≠ 0 → ℓ ≤ (g w)⁻¹ := fun hne => by
    have hr := hsupp' _ (abs_ne_zero.1 hne)
    calc ℓ = (ℓ * g w) * (g w)⁻¹ := by field_simp
      _ ≤ 1 * (g w)⁻¹ := by gcongr; exact hr.2
      _ = (g w)⁻¹ := one_mul _
  have hsupA : |χ (ℓ * g w)| ≠ 0 ∨ |deriv χ (ℓ * g w)| ≠ 0 → (g w)⁻¹ ≤ 2 * ℓ := fun hne => by
    have hr : 1 / 2 ≤ ℓ * g w := by
      rcases hne with hne | hne
      · exact (hsupp _ (abs_ne_zero.1 hne)).le
      · exact (hsupp' _ (abs_ne_zero.1 hne)).1
    rw [← one_div, div_le_iff₀ hwg]
    linarith
  obtain ⟨b1, b2, b3, b4⟩ := score_real_bounds (abs_nonneg (χ (ℓ * g w))) (abs_nonneg (deriv χ (ℓ * g w)))
    hℓ0 hιpos hB'0 ha ha' hB1 hsupA' hsupA
  -- value of the cut score
  have hval : |χ (ℓ * g w)| * ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i τ (w.1, v))) w.2‖ ≤
      |χ (ℓ * g w)| * ((g w)⁻¹ ^ 2 * B') := by
    rw [hscore w hwg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (g w)⁻¹ * (g w)⁻¹), ← sq]
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by nlinarith [norm_nonneg (fderiv ℝ g w), ContinuousLinearMap.norm_inr_le_one ℝ (Pos d) (Pos d)])) (by positivity)
  have hval' : |χ (ℓ * g w)| * ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i τ (w.1, v))) w.2‖ ≤
      |χ (ℓ * g w)| * (g w)⁻¹ ^ 2 * B' := hval.trans (le_of_eq (by ring))
  refine ⟨⟨hval'.trans b1, hval'.trans b2⟩, ?_⟩
  obtain ⟨DA, hDA, hDAn⟩ := score_core hχ ℓ hwg (hCDa w hwg) hB1w hB2w
  have hAeq : (fun y : Phase d => χ (ℓ * g y) •
      (if 0 < compDens f₀ Ψ i τ y then
        fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i τ (y.1, v))) y.2
       else (0 : Pos d →L[ℝ] ℝ))) =ᶠ[𝓝 w] fun y => (χ (ℓ * g y) * ((g y)⁻¹ * (g y)⁻¹)) •
        (fderiv ℝ g y).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)) := by
    filter_upwards [hU.mem_nhds hwg] with y hy
    have hy' : 0 < g y := hy
    have hpos : 0 < compDens f₀ Ψ i τ y := by
      rw [hμ]; simp only [hy', ↓reduceIte]; exact mul_pos hc (Real.exp_pos _)
    simp only [hpos, ↓reduceIte, hscore y hy', smul_smul]
  refine ⟨DA, hDA.congr_of_eventuallyEq hAeq, ?_, ?_⟩
  · rw [abs_of_nonneg hℓ0] at hDAn
    exact hDAn.trans b3
  · rw [abs_of_nonneg hℓ0] at hDAn
    exact hDAn.trans b4
theorem exact_kernel_bounds (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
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
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin N → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ i j : Fin N, i ≠ j → ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → b ≤ bst →
      ∀ u : ℝ, 0 ≤ u → u ≤ Real.sqrt b →
      ∀ z z' : Phase d, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t z' →
        -- value, weight form
        (|transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u z z'| ≤
            C * (((h (Ψ i t 0 z))⁻¹) ^ 2 + ((h (Ψ j t 0 z'))⁻¹) ^ 2) * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) * ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then 1 else 0) + M * b ^ (((d - q : ℕ) : ℝ))) ∧
         -- value, C_n form
         |transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u z z'| ≤
            C * (2 * (H * Real.log N)) ^ 2 * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) * ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then 1 else 0) + M * b ^ (((d - q : ℕ) : ℝ)))) ∧
        -- derivative in the first velocity, weight form
        (DifferentiableAt ℝ (fun v => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u (z.1, v) z') z.2 ∧
          ‖fderiv ℝ (fun v => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u (z.1, v) z') z.2‖ ≤
            C * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) * (1 + u / b) * ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then 1 else 0) + M * b ^ (((d - q : ℕ) : ℝ))) * ((((h (Ψ i t 0 z))⁻¹) ^ 2 + ((h (Ψ j t 0 z'))⁻¹) ^ 2) + (((h (Ψ i t 0 z))⁻¹) ^ 2 + ((h (Ψ i t 0 z))⁻¹) ^ 3))) ∧
        -- derivative, C_n form
        ‖fderiv ℝ (fun v => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u (z.1, v) z') z.2‖ ≤
            C * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) * (1 + u / b) * ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then 1 else 0) + M * b ^ (((d - q : ℕ) : ℝ))) * ((2 * (H * Real.log N)) ^ 2 + ((2 * (H * Real.log N)) ^ 2 + (2 * (H * Real.log N)) ^ 3)) := by
  intro Tst hTT hTst ζ hζ χ hχ h0 h1
  obtain ⟨K, δ, Rb, M, B, e, N₁, hKc, hδ, hK1, -, hTC⟩ :=
    exact_tc2 d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨W, N₂, hW⟩ := exact_exists_gridW (β := β) (q := q)
  obtain ⟨Cx, Cv, hCx, hCv, N₃, hFl⟩ := exact_vel_bounds d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨cχ, cG, hcχ, hcG, N₄, hSc⟩ := exact_score_bounds d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχ h0 h1
  have hTT0 : 0 < Tst - T := by linarith
  refine ⟨0, min (1 / 2) ((Tst - T) ^ 2), lt_min (by norm_num) (by positivity), ?_⟩
  intro H hH0 bst hbst hbb φ φfar hφ
  have hn1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le hn1
  obtain ⟨C1, hC1, hPD⟩ := pairKernel_fderiv_bound d q s hs0 hq hp K hKc δ hδ hφ1 hφ.2.1 Rb
  obtain ⟨C2, hC2, hPC⟩ := KineticRiesz.Impl.LaneJ.LemEst.PairChi.pairKernel_pos_bound_chi d q s hs0 hq hp K
    hKc δ hδ hφ1 hφ.2.1 Rb
  have hW0 : 0 ≤ max W 0 := le_max_right _ _
  refine ⟨C2 * cχ * max W 0 + C1 * max W 0 * (cχ * (1 + Cx) + cG * Cv), max M 0, by positivity,
    le_max_right _ _, max (max N₁ N₂) (max N₃ N₄), ?_⟩
  intro N hN Ψ hΨ i j hij t ht b hb hbbst u hu hub z z' hz hz'
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2 : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN3 : N₃ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN4 : N₄ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have htT : t ∈ Icc (0 : ℝ) Tst := ⟨ht.1, ht.2.trans hTT.le⟩
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, htT.1.trans htT.2⟩
  have hb2 : b ≤ 1 / 2 := hbbst.trans (hbb.trans (min_le_left _ _))
  have hsq : Real.sqrt b ≤ Tst - T :=
    Real.sqrt_le_iff.mpr ⟨hTT0.le, hbbst.trans (hbb.trans (min_le_right _ _))⟩
  have htu : t + u ≤ Tst := by linarith [ht.2, hub, hsq]
  have hτ : t + u ∈ Icc (0 : ℝ) Tst := ⟨by linarith [ht.1], htu⟩
  obtain ⟨Bk, Rk, hreg⟩ := hΨ.regular
  have hmeas : ∀ l, Measurable (compDens f₀ Ψ l (t + u)) := fun l =>
    (hreg l (t + u) hτ).1.continuous.measurable
  have hfM : ∀ l y, compDens f₀ Ψ l (t + u) y ≤ max M 0 := fun l y =>
    (((hTC N hN1 Ψ hΨ l).1 (t + u) hτ).2.1 y).trans (le_max_left _ _)
  have hfS : ∀ l y, compDens f₀ Ψ l (t + u) y ≠ 0 →
      y.1 ∈ K ∧ (∀ k, δ ≤ planeRadius q hq k y.1) ∧ ‖y.2‖ ≤ Rb := fun l y hy => by
    obtain ⟨hyK, hyR⟩ := ((hTC N hN1 Ψ hΨ l).1 (t + u) hτ).1 y hy
    exact ⟨hyK, (hK1 _ hyK).2, (norm_snd_le y).trans hyR⟩
  have hWN : ∀ l, ((N : ℕ) : ℝ) * gridWeight (count β q N) (side β N q) l ≤ max W 0 := fun l =>
    (hW N hN2 l).trans (le_max_left _ _)
  have hwz : 0 < compDens f₀ Ψ i (t + u) (Ψ i t (t + u) z) := by
    rw [KineticRiesz.Impl.LaneP.LemEst.compDens_transport hΨ i htT hτ z]; exact hz
  have hwz' : 0 < compDens f₀ Ψ j (t + u) (Ψ j t (t + u) z') := by
    rw [KineticRiesz.Impl.LaneP.LemEst.compDens_transport hΨ j htT hτ z']; exact hz'
  have hhi : h (Ψ i (t + u) 0 (Ψ i t (t + u) z)) = h (Ψ i t 0 z) := by
    rw [show Ψ i (t + u) 0 (Ψ i t (t + u) z) = Ψ i t 0 z from
      congrFun (hΨ.flow_comp i t htT (t + u) hτ 0 h0m) z]
  have hhj : h (Ψ j (t + u) 0 (Ψ j t (t + u) z')) = h (Ψ j t 0 z') := by
    rw [show Ψ j (t + u) 0 (Ψ j t (t + u) z') = Ψ j t 0 z' from
      congrFun (hΨ.flow_comp j t htT (t + u) hτ 0 h0m) z']
  obtain ⟨⟨hvi1, hvi2⟩, DA, hDA, hdA1, hdA2⟩ := hSc N hN4 Ψ hΨ i (t + u) hτ H hH0
    (Ψ i t (t + u) z) hwz
  obtain ⟨⟨hvj1, hvj2⟩, -⟩ := hSc N hN4 Ψ hΨ j (t + u) hτ H hH0 (Ψ j t (t + u) z') hwz'
  rw [hhi] at hvi1 hvi2 hdA1
  rw [hhj] at hvj1 hvj2
  obtain ⟨DY, hDY, hDYx, hDYv⟩ := hFl N hN3 Ψ hΨ i t htT u hu htu z
  have hE : 0 ≤ b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) := Real.rpow_nonneg hb.le _
  have hInd : 0 ≤ ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then (1 : ℝ) else 0) +
      max M 0 * b ^ (((d - q : ℕ) : ℝ))) := by
    refine add_nonneg (by split_ifs <;> norm_num) (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hb.le _))
  have hP : 0 ≤ 1 + u / b := by positivity
  have hι : 0 ≤ ((h (Ψ i t 0 z))⁻¹) ^ 2 := sq_nonneg _
  have hι' : 0 ≤ ((h (Ψ j t 0 z'))⁻¹) ^ 2 := sq_nonneg _
  have hι3 : 0 ≤ ((h (Ψ i t 0 z))⁻¹) ^ 3 := by
    have hz0 : 0 < h (Ψ i t 0 z) := by
      by_contra hneg
      have hle : h (Ψ i t 0 z) ≤ 0 := not_lt.mp hneg
      have := hbump.2.2.1 (Ψ i t 0 z)
      have hpos : 0 < compDens f₀ Ψ i t z := hz
      rw [show compDens f₀ Ψ i t z = f₀ (Ψ i t 0 z) from rfl, this] at hpos
      simp only [not_lt.mpr hle, ↓reduceIte] at hpos
      exact lt_irrefl _ hpos
    positivity
  have hL : 0 ≤ (2 * (H * Real.log N)) ^ 2 := sq_nonneg _
  have hLn : 0 ≤ 2 * (H * Real.log N) := by
    have : 0 ≤ Real.log N := Real.log_natCast_nonneg _
    positivity
  have hker : ∀ Gc : ℝ,
      |χ (H * Real.log N * h (Ψ i t 0 z))| *
        ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i (t + u) ((Ψ i t (t + u) z).1, v)))
          (Ψ i t (t + u) z).2‖ ≤ Gc →
      |χ (H * Real.log N * h (Ψ j t 0 z'))| *
        ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ j (t + u) ((Ψ j t (t + u) z').1, v)))
          (Ψ j t (t + u) z').2‖ ≤ Gc →
      |transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u z z'| ≤
        C2 * Gc * max W 0 * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
          ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then 1 else 0) +
            max M 0 * b ^ (((d - q : ℕ) : ℝ))) := fun Gc hGi hGj =>
    hPC b hb hb2 f₀ h χ H (count β q N) (side β N q) Ψ i j (t + u) (Ψ i t (t + u) z) (Ψ j t (t + u) z') (max M 0)
      (max W 0) Gc (le_max_right _ _) hWN hmeas hfM hfS (by rw [hhi]; exact hGi) (by rw [hhj]; exact hGj) hwz hwz'
  have hder : ∀ Gc G1 : ℝ, 0 ≤ Gc → 0 ≤ G1 →
      |χ (H * Real.log N * h (Ψ i t 0 z))| *
        ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i (t + u) ((Ψ i t (t + u) z).1, v)))
          (Ψ i t (t + u) z).2‖ ≤ Gc →
      |χ (H * Real.log N * h (Ψ j t 0 z'))| *
        ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ j (t + u) ((Ψ j t (t + u) z').1, v)))
          (Ψ j t (t + u) z').2‖ ≤ Gc →
      ‖DA‖ ≤ G1 →
      DifferentiableAt ℝ (fun v => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u (z.1, v) z') z.2 ∧
      ‖fderiv ℝ (fun v => transKernel s hq f₀ h χ H φ (count β q N) (side β N q) Ψ b i j t u (z.1, v) z') z.2‖ ≤
        C1 * max W 0 * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) * (1 + u / b) *
          ((if gridDist q hq (Ψ i t (t + u) z).1 (Ψ j t (t + u) z').1 ≤ 2 * b then 1 else 0) +
            max M 0 * b ^ (((d - q : ℕ) : ℝ))) * (Gc * (1 + Cx) + G1 * Cv) :=
    fun Gc G1 hG0 hG1 hGi hGj hDAb =>
    hPD b hb hb2 f₀ h χ H (count β q N) (side β N q) Ψ i j t u z z' (max M 0) (max W 0) Gc G1 Cx Cv hu (le_max_right _ _)
      hG0 hG1 hCx hCv hWN hmeas hfM hfS hwz hwz' (by rw [hhi]; exact hGi) (by rw [hhj]; exact hGj) DA hDA hDAb DY hDY hDYx hDYv
  have hCa : C2 * cχ * max W 0 ≤
      C2 * cχ * max W 0 + C1 * max W 0 * (cχ * (1 + Cx) + cG * Cv) :=
    le_add_of_nonneg_right (by positivity)
  have hCb : C1 * max W 0 * (cχ * (1 + Cx) + cG * Cv) ≤
      C2 * cχ * max W 0 + C1 * max W 0 * (cχ * (1 + Cx) + cG * Cv) :=
    le_add_of_nonneg_left (by positivity)
  -- weight-form values
  have gw : cχ * ((h (Ψ i t 0 z))⁻¹) ^ 2 ≤ cχ * (((h (Ψ i t 0 z))⁻¹) ^ 2 + ((h (Ψ j t 0 z'))⁻¹) ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hι') hcχ
  have gw' : cχ * ((h (Ψ j t 0 z'))⁻¹) ^ 2 ≤ cχ * (((h (Ψ i t 0 z))⁻¹) ^ 2 + ((h (Ψ j t 0 z'))⁻¹) ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hι) hcχ
  have hGwi := hvi1.trans gw
  have hGwj := hvj1.trans gw'
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have := hker _ hGwi hGwj
    exact kb_val (this.trans_eq (by ring)) hCa (add_nonneg hι hι') hE hInd
  · have := hker _ hvi2 hvj2
    exact kb_val (this.trans_eq (by ring)) hCa hL hE hInd
  · have := hder _ _ (by positivity) (by positivity) hGwi hGwj hdA1
    refine ⟨this.1, kb_der (gχ := ((h (Ψ i t 0 z))⁻¹) ^ 2 + ((h (Ψ j t 0 z'))⁻¹) ^ 2)
      (g1 := ((h (Ψ i t 0 z))⁻¹) ^ 2 + ((h (Ψ i t 0 z))⁻¹) ^ 3) this.2 hC1 hW0 hE hP hInd
      (add_nonneg hι hι') (add_nonneg hι hι3) hcχ hcG hCx hCv hCb⟩
  · have := hder _ _ (by positivity) (by positivity) hvi2 hvj2 hdA2
    exact kb_der (gχ := (2 * (H * Real.log N)) ^ 2)
      (g1 := (2 * (H * Real.log N)) ^ 2 + (2 * (H * Real.log N)) ^ 3) this.2 hC1 hW0 hE hP hInd
      hL (add_nonneg hL (pow_nonneg hLn 3)) hcχ hcG hCx hCv hCb
end KineticRiesz.Pro.EqualGrid
