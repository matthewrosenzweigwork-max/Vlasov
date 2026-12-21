module

public import KineticRiesz.Impl.LaneA.LemEstC1Core
public import KineticRiesz.Impl.LaneA.LemEstCloseRef
public import KineticRiesz.Impl.LaneA.LemEstFlowC1
public import KineticRiesz.Impl.LaneH.GavgPush

/-!
# lem:est LE-9b, part 2e wiring (author A): reference `C^{1,1}` data for the uniform `C¹` closeness

For bump data, `ofReal T_* < T_max` and the rough solution `Φ ∈ IsRieszCharSol s f₀ T_*`, the reference
hypotheses of `LemEstC1Core.compFlow_C1_close` are discharged:
- `dens_C11`: B2's density `f_t` (`C³`, derivatives through order three bounded by `B`) is `C^{1,1}` with
  constants `B, B`;
- `ref_field_C11`: the field `x ↦ ∫ K_s(x - y.1) d(densMeas f_t)` is `C^{1,1}` with constants `B fieldConst(R)`
  (phase-space eq:gridconv, `LemEstFieldC2.kTilConv_C11`, derivative moved onto the density);
- `ref_surj`: `Φ_t` is onto for `t ∈ [0, T_*]` (via the smooth solution on `[0, b]`, `b > T_*`, and H's
  `charFlow_eq_flow_mp`), so `f_t = f₀ ∘ Φ_t⁻¹ ≥ 0`;
- `ref_lip`: `Φ_t` is `e^{(1+AE1) T_*}`-Lipschitz (E's `traj_lip`) and `e^{(1+AE1) T_*}`-co-Lipschitz
  (`LemEstC1Gap.back_lip`).
`compFlow_C1_ref`: constants `AE1, AE2, Af1, Af2, R_f, c` chosen before `n, ζ, N, side, Ψ, a₁, g₀, η`
(PRD-67 P-2), with grid weights summing to one. Route: notes/LE9B_ROUTE.txt, UPDATE (15:25).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Convolution

namespace KineticRiesz.Impl.LaneA.LemEstC1Ref

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.LemEstFieldC2

variable {d : ℕ}

/-- `C³` with bounded derivatives through order three gives `C^{1,1}` with constants `B, B`. -/
theorem dens_C11 {g : Phase d → ℝ} (hg : ContDiff ℝ 3 g) {B : ℝ}
    (hB : ∀ k ≤ 3, ∀ y, ‖iteratedFDeriv ℝ k g y‖ ≤ B) :
    (∀ y, HasFDerivAt g (fderiv ℝ g y) y) ∧ (∀ y, ‖fderiv ℝ g y‖ ≤ B) ∧
      ∀ y y', ‖fderiv ℝ g y - fderiv ℝ g y'‖ ≤ B * ‖y - y'‖ := by
  have hd1 := hg.differentiable (by norm_num)
  refine ⟨fun y => (hd1 y).hasFDerivAt, fun y => ?_, fun y y' => ?_⟩
  · have := hB 1 (by norm_num) y
    rwa [norm_iteratedFDeriv_one] at this
  · have hc2 : ContDiff ℝ 2 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
    have hdd := hc2.differentiable (by norm_num)
    exact LemEstC1Gap.lip_of_deriv_bound (fun x => (hdd x).hasFDerivAt) (fun x => by
      have := hB 2 (by norm_num) x
      rwa [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]) y y'

/-- The field of a `C³` density (moved onto the density) is `C^{1,1}` with constants `B fieldConst(R)`. -/
theorem ref_field_C11 (hd1 : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd1 : s + 1 < d) {g : Phase d → ℝ}
    (hg : ContDiff ℝ 3 g) (hnn : ∀ y, 0 ≤ g y) {B R : ℝ} (hR : ∀ y, g y ≠ 0 → ‖y‖ ≤ R)
    (hB : ∀ k ≤ 3, ∀ y, ‖iteratedFDeriv ℝ k g y‖ ≤ B) :
    (∀ x, HasFDerivAt (fun x : Pos d => ∫ y, rieszForce s (x - y.1) ∂(densMeas g))
      (fderiv ℝ (fun x : Pos d => ∫ y, rieszForce s (x - y.1) ∂(densMeas g)) x) x) ∧
    (∀ x, ‖fderiv ℝ (fun x : Pos d => ∫ y, rieszForce s (x - y.1) ∂(densMeas g)) x‖ ≤
      B * fieldConst d s R) ∧
    ∀ x x', ‖fderiv ℝ (fun x : Pos d => ∫ y, rieszForce s (x - y.1) ∂(densMeas g)) x -
      fderiv ℝ (fun x : Pos d => ∫ y, rieszForce s (x - y.1) ∂(densMeas g)) x'‖ ≤
        B * fieldConst d s R * ‖x - x'‖ := by
  obtain ⟨DG, -, hD, hDb, hDl⟩ := kTilConv_C11 hd1 hs0 hsd1 (hg.of_le (by norm_num)) hR
    (fun k hk => hB k (by omega))
  set ι := ContinuousLinearMap.inl ℝ (Pos d) (Pos d) with hι
  have hfun : (fun x : Pos d => ∫ y, rieszForce s (x - y.1) ∂(densMeas g)) =
      fun x => (kTil s ⋆[smulBil d, volume] g) (ι x) := by
    funext x
    rw [densField_eq_conv s hg.continuous.measurable hnn]
    rfl
  have hder : ∀ x, HasFDerivAt (fun x : Pos d => ∫ y, rieszForce s (x - y.1) ∂(densMeas g))
      ((DG (ι x)).comp ι) x := fun x => by
    rw [hfun]
    exact (hD _).comp x ι.hasFDerivAt
  have hfd : ∀ x, fderiv ℝ (fun x : Pos d => ∫ y, rieszForce s (x - y.1) ∂(densMeas g)) x =
      (DG (ι x)).comp ι := fun x => (hder x).fderiv
  refine ⟨fun x => by rw [hfd]; exact hder x, fun x => ?_, fun x x' => ?_⟩
  · rw [hfd]
    exact (LemEstFlowC1.norm_comp_inl_le _).trans (hDb _)
  · rw [hfd, hfd, ← ContinuousLinearMap.sub_comp]
    refine (LemEstFlowC1.norm_comp_inl_le _).trans ((hDl _ _).trans (le_of_eq ?_))
    rw [← map_sub, hι, LemEstFlowC1.norm_inl_apply]

/-- `Φ_t` is onto for `t ∈ [0, T_*]` (bump data). -/
theorem ref_surj (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) {q : ℕ}
    {hq : 2 * q ≤ d} {c : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq c h f₀) {Tst : ℝ}
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f₀ Tst Φ) :
    ∀ t ∈ Icc (0 : ℝ) Tst, ∀ y, ∃ w, Φ t w = y := by
  intro t ht y
  have hTst0 : 0 ≤ Tst := ht.1.trans ht.2
  have hsd1 : s + 1 < d := by linarith
  have hs := KineticRiesz.Impl.LaneE.X5b.lemRange_of hs0 hsd1
  have hf0 : ∀ z, 0 ≤ f₀ z := LaneA.bumpWith_nonneg hbump
  have hcs : HasCompactSupport f₀ := LaneA.bumpWith_hasCompactSupport hbump
  have hL := LemEst.ofReal_lt_smoothLifespanFwd hd hs0 hsd hbump hΦ
  obtain ⟨b, hb⟩ := lt_iSup_iff.1 hL
  obtain ⟨⟨f, hf⟩, hb'⟩ := lt_iSup_iff.1 hb
  have hTb : Tst < (b : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal] at hb'
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hTst0).1 hb'
  have hb0 : 0 < (b : ℝ) := lt_of_le_of_lt hTst0 hTb
  obtain ⟨Φ', hΦ'⟩ := KineticRiesz.Impl.LaneE.X5b.exists_charFlow hs hb0 hf
  have hΦ'b := KineticRiesz.Impl.LaneE.X5b.isRieszCharSol_of_smooth hs0 hsd1 hf0 hcs hb0 hf hΦ'
  have heq := LaneA.rieszCharSol_eqOn_of_bump hd hs0 hsd hbump hΦ
    (LaneA.rieszCharSol_mono hΦ'b hTb.le)
  have hsH : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := by
    rcases hs0.lt_or_eq with hlt | hle
    · exact Or.inl ⟨hlt, by linarith⟩
    · exact Or.inr ⟨hle.symm, hd⟩
  obtain ⟨Y, Yi, -, -, hinv, -, hΦY, -⟩ := LaneH.charFlow_eq_flow_mp hsH hb0 le_rfl hb0.le hf hΦ'
  refine ⟨Yi t y, ?_⟩
  have htb : t ∈ Icc (0 : ℝ) b := ⟨ht.1, ht.2.trans hTb.le⟩
  rw [heq t ht, hΦY t htb]
  exact (hinv t).2 y

/-- Lipschitz and co-Lipschitz bounds of `Φ_t` from a Lipschitz field. -/
theorem ref_lip {Tst AE1 : ℝ} (hAE1 : 0 ≤ AE1) {Φ : ℝ → Phase d → Phase d} {E : ℝ → Pos d → Pos d}
    (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) Tst,
      HasDerivWithinAt (fun u => Φ u z) ((Φ t z).2, E t (Φ t z).1) (Icc 0 Tst) t)
    (hEL : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x x', ‖E t x - E t x'‖ ≤ AE1 * ‖x - x'‖) :
    ∀ t ∈ Icc (0 : ℝ) Tst, ∀ w w',
      ‖Φ t w - Φ t w'‖ ≤ Real.exp ((1 + AE1) * Tst) * ‖w - w'‖ ∧
      ‖w - w'‖ ≤ Real.exp ((1 + AE1) * Tst) * ‖Φ t w - Φ t w'‖ := by
  intro t ht w w'
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 Tst := Icc_subset_Icc_right ht.2
  have h1 : 0 ≤ 1 + AE1 := by linarith
  have hV : ∀ r ∈ Icc (0 : ℝ) t, LipschitzWith (1 + AE1).toNNReal
      (fun z : Phase d => ((z.2, E r z.1) : Phase d)) := fun r hr =>
    LipschitzWith.of_dist_le_mul fun z z' => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ h1]
      exact LemEstC1Core.charVec_lip (F := E r) hAE1 (hEL r (hsub hr)) z z'
  have hder : ∀ z, ∀ r ∈ Icc (0 : ℝ) t, HasDerivWithinAt (fun r => Φ r z)
      ((fun r (z : Phase d) => ((z.2, E r z.1) : Phase d)) r (Φ r z)) (Icc 0 t) r :=
    fun z r hr => (hΦ z r (hsub hr)).mono hsub
  have hexp : Real.exp ((1 + AE1).toNNReal * t) ≤ Real.exp ((1 + AE1) * Tst) := by
    rw [Real.coe_toNNReal _ h1]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 h1)
  constructor
  · have h := LaneE.C4.traj_lip (V := fun r (z : Phase d) => ((z.2, E r z.1) : Phase d)) hV
      (hder w) (hder w') ht.1
    rw [hΦ0, hΦ0] at h
    refine h.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
  · have h := LemEstC1Gap.back_lip (V := fun r (z : Phase d) => ((z.2, E r z.1) : Phase d)) ht.1 hV
      (hder w) (hder w')
    rw [hΦ0, hΦ0] at h
    refine h.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)

/-- **LE-9b (2e), wired.** Uniform `C¹` closeness and the uniform Lipschitz bound `2c` of `Ψ_{i,t,0}` for
bump data, with all reference constants chosen before the comparison flow. -/
theorem compFlow_C1_ref (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) {q : ℕ}
    {hq : 2 * q ≤ d} {cb : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq cb h f₀) {Tst : ℝ}
    (hTst : ENNReal.ofReal Tst < rieszTMax s f₀) (hT : 0 ≤ Tst)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f₀ Tst Φ) :
    ∃ AE1 AE2 Af1 Af2 Rf c : ℝ, 0 ≤ AE1 ∧ 0 ≤ AE2 ∧ 0 ≤ Af1 ∧ 0 ≤ Af2 ∧ 0 ≤ c ∧
      ∀ (n : ℕ) (ζ : Pos d → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ)
        (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d), IsCompCutoff s q hq f₀ Tst ζ →
        IsCompFlow s q hq f₀ ζ N side Tst Ψ → ∑ j, gridWeight N side j = 1 →
        ∀ a₁ g0 η : ℝ, 0 ≤ a₁ → 0 ≤ g0 → 0 < η →
        (∀ i x x', ‖ζ x • selfForce s q hq N (side i) x - ζ x' • selfForce s q hq N (side i) x'‖ ≤
          a₁ * ‖x - x'‖) →
        (∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ z, ‖Φ t z - Ψ i 0 t z‖ ≤ g0) → g0 ≤ 1 →
        a₁ + 1 * (Af2 * g0 * fieldConst d s (Rf + 1 + 1) + 2 * (Af1 * g0) * fieldConst d s (Rf + 1)) ≤ 1 →
        c * η ≤ 1 / 2 →
        (a₁ + 1 * (Af2 * g0 * fieldConst d s (Rf + 1 + 1) + 2 * (Af1 * g0) * fieldConst d s (Rf + 1)) +
            AE2 * g0) * c * Tst *
          Real.exp ((1 + 1 * fieldConst d s (Rf + 1 + 1) * (2 * c) * (Af1 + Af2) * η + (1 + AE1) + AE2 +
            1 * fieldConst d s (Rf + 1 + 1) * (2 * c) * (Af1 + Af2) * c) * Tst) < η →
        ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ w w',
          ‖(Ψ i 0 t w - Φ t w) - (Ψ i 0 t w' - Φ t w')‖ ≤ η * ‖w - w'‖ ∧
          ‖Ψ i t 0 w - Ψ i t 0 w'‖ ≤ 2 * c * ‖w - w'‖ := by
  have hsd1 : s + 1 < d := by linarith
  have hd1 : 1 ≤ d := by omega
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hT⟩
  have hf₀ : ∀ z, 0 ≤ f₀ z := LaneA.bumpWith_nonneg hbump
  obtain ⟨ft, B, R, hB⟩ := rieszCharSol_bump_smooth hd s hs0 hsd q hq f₀ cb h hbump Tst hTst hΦ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans ((hB 0 h0T).2.2.2.1 0 (by norm_num) 0)
  have hfc := fieldConst_nonneg hsd1 R
  have hsurj := ref_surj hd hs0 hsd hbump hΦ
  have hft0 : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ y, 0 ≤ ft t y := fun t ht y => by
    obtain ⟨w, rfl⟩ := hsurj t ht y
    rw [(hB t ht).2.1 w]
    exact hf₀ w
  have hEq : ∀ t ∈ Icc (0 : ℝ) Tst, rieszField s ((pushDensity f₀ Φ t).map Prod.fst) =
      fun x => ∫ y, rieszForce s (x - y.1) ∂(densMeas (ft t)) := fun t ht =>
    funext fun x => LemEstCloseField.rieszField_pushDensity_eq (hB t ht).1 x
  have hFC := fun t (ht : t ∈ Icc (0 : ℝ) Tst) =>
    ref_field_C11 hd1 hs0 hsd1 (hB t ht).2.2.1 (hft0 t ht) (hB t ht).2.2.2.2 (hB t ht).2.2.2.1
  have hDC := fun t (ht : t ∈ Icc (0 : ℝ) Tst) => dens_C11 (hB t ht).2.2.1 (hB t ht).2.2.2.1
  set AE : ℝ := B * fieldConst d s R with hAE
  have hAE0 : 0 ≤ AE := mul_nonneg hB0 hfc
  have hΦ0 : ∀ z, Φ 0 z = z := fun z => by
    have := hΦ.flow_eq z 0 h0T
    simpa using this
  have hΦd := LemEstCloseRef.ref_hasDeriv hd hs0 hsd hbump hΦ
  have hEd : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x, HasFDerivAt (rieszField s ((pushDensity f₀ Φ t).map Prod.fst))
      (fderiv ℝ (rieszField s ((pushDensity f₀ Φ t).map Prod.fst)) x) x := fun t ht x => by
    rw [hEq t ht]; exact (hFC t ht).1 x
  have hE1 : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x,
      ‖fderiv ℝ (rieszField s ((pushDensity f₀ Φ t).map Prod.fst)) x‖ ≤ AE := fun t ht x => by
    rw [hEq t ht]; exact (hFC t ht).2.1 x
  have hE2 : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x x',
      ‖fderiv ℝ (rieszField s ((pushDensity f₀ Φ t).map Prod.fst)) x -
        fderiv ℝ (rieszField s ((pushDensity f₀ Φ t).map Prod.fst)) x'‖ ≤ AE * ‖x - x'‖ :=
    fun t ht x x' => by rw [hEq t ht]; exact (hFC t ht).2.2 x x'
  have hlip := ref_lip hAE0 hΦ0 hΦd (fun t ht x x' => LemEstC1Gap.lip_of_deriv_bound (hEd t ht) (hE1 t ht) x x')
  refine ⟨AE, AE, B, B, R, Real.exp ((1 + AE) * Tst), hAE0, hAE0, hB0, hB0, (Real.exp_pos _).le, ?_⟩
  intro n ζ N side Ψ hζ hΨ hsum a₁ g0 η ha₁ hg00 hη hS1 hg0 hg01 hb1 hcη hsmall
  have hW : ∑ j, |gridWeight N side j| = 1 := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun j _ => abs_of_nonneg (by unfold gridWeight; positivity)
  have hE : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x, rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x =
      (∑ j, gridWeight N side j) • ∫ y, rieszForce s (x - y.1) ∂(densMeas (ft t)) := fun t ht x => by
    rw [hsum, one_smul, hEq t ht]
  exact LemEstC1Core.compFlow_C1_close hd1 hs0 hsd1 hζ hΨ hf₀ (ℓ := Real.exp ((1 + AE) * Tst))
    hT hAE0 hB0 (Real.exp_pos _).le (Real.exp_pos _).le ha₁ hg00 hη hΦ0 hΦd hEd hE1 hE2 hE
    (fun t ht => (hB t ht).2.2.1.continuous.measurable) hft0 (fun t ht => (hDC t ht).1)
    (fun t ht => (hDC t ht).2.1) (fun t ht => (hDC t ht).2.2) (fun t ht => (hB t ht).2.2.2.2)
    (fun t ht => (hB t ht).2.1) (fun t ht w w' => (hlip t ht w w').1) (fun t ht w w' => (hlip t ht w w').2)
    hS1 hg0 hg01 (by rw [hW]; exact hb1) hcη (by rw [hW]; exact hsmall)

end KineticRiesz.Impl.LaneA.LemEstC1Ref
