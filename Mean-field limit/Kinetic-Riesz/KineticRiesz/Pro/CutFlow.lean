module
public import KineticRiesz.Pro.CutSlice

/-! The field gap on the common lifetime, including the first time of possible loss of control. -/
set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneE.C4
open MeasureTheory Set
open LaneA.LemEst
open scoped NNReal ENNReal
variable {d q : ℕ}

theorem cut_flow_control {s b T : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) (hq : 2 * q ≤ d)
    (hb : 0 < b) (hbT : b ≤ T) {K : ℝ≥0}
    {F B : Phase d → ℝ} {m : ℝ} (hF : ContDiff ℝ 1 F) (hB : ContDiff ℝ 1 B)
    {b1 ε R M₀ M₁ M₂ : ℝ} (hε : 0 ≤ ε) (hR : 0 ≤ R) (hM₂ : 0 ≤ M₂)
    (hB01 : ∀ z, 0 ≤ B z ∧ B z ≤ 1) (hb1 : ∀ z, ‖fderiv ℝ B z‖ ≤ b1)
    (hBsupp : ∀ w, 1 - B w ≠ 0 → ∃ k : Fin q, ‖pvec hq k w.1‖ ≤ ε ∧ ‖pvec hq k w.2‖ ≤ ε)
    (hf0 : ∀ z, |F z| ≤ M₀) (hf1 : ∀ z, ‖fderiv ℝ F z‖ ≤ M₁)
    (hf2 : ∀ p p', ‖fderiv ℝ F p - fderiv ℝ F p'‖ ≤ M₂ * ‖p - p'‖)
    (hsupp : ∀ z, F z ≠ 0 → ‖z‖ ≤ R)
    {f g : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 F 0 b f)
    (hg : IsSmoothRieszSol s 1 (fun z => B z * F z / m) 0 b g)
    (hinv : ∀ t ∈ Icc (0 : ℝ) b, ∀ α z, g t (phaseRotation q hq α z) = g t z)
    {Φ Ψ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (hΨ : IsSmoothCharFlow s 1 g 0 b Ψ)
    (hV : ∀ u ∈ Icc (0 : ℝ) b, LipschitzWith K (fun z : Phase d => (z.2, rieszFieldSmooth s (f u) z.1)))
    (hΦR : ∀ u ∈ Icc (0 : ℝ) b, ∀ z, F z ≠ 0 → ‖Φ u z‖ ≤ R)
    (hΨR : ∀ u ∈ Icc (0 : ℝ) b, ∀ z, F z ≠ 0 → ‖Ψ u z‖ ≤ R)
    {M : ℝ} (hM : 0 ≤ M)
    (h2 : ∀ r ∈ Icc (0 : ℝ) b, ∀ y a a' : Pos d, ‖rieszFieldSmooth s (f r) (y + a + a') -
      rieszFieldSmooth s (f r) (y + a) - rieszFieldSmooth s (f r) (y + a') + rieszFieldSmooth s (f r) y‖ ≤
        M * ‖a‖ * ‖a'‖)
    {C : ℝ} (hC : C = Real.exp (((K + 1 : ℝ≥0) : ℝ) * T))
    (hsmall : cutErr d q s m R M₀ M₁ ε C b1 *
      Real.exp (bootConst (fieldC1Const d s R) M₁ M₂ M (C * C) (Real.exp (K * T)) T * T) ≤ 1 / 2) :
    ∀ u ∈ Icc (0 : ℝ) b, LipschitzWith (K + 1) (fun z : Phase d => (z.2, rieszFieldSmooth s (g u) z.1)) ∧
      ∀ x, ‖rieszFieldSmooth s (g u) x - rieszFieldSmooth s (f u) x‖ ≤
        cutErr d q s m R M₀ M₁ ε C b1 *
        Real.exp (bootConst (fieldC1Const d s R) M₁ M₂ M (C * C) (Real.exp (K * T)) T * T) := by
  have hs := X5b.lemRange_of hs0 hsd
  have hT := hb.le.trans hbT
  have hC1 : 1 ≤ C := by rw [hC]; exact Real.one_le_exp_iff.mpr (mul_nonneg (K + 1).2 hT)
  obtain ⟨Y, Yi, -, -, hYinv, hΦY, -, -, hy⟩ := flow_rep hs hb hf hΦ
  obtain ⟨Z, Zi, -, -, hZinv, hΨZ, -, -, hz, -⟩ := cut_transport hs hb hg hΨ
  have hYi : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Φ t (Yi t w) = w :=
    fun t ht w => (hΦY t ht _).trans ((hYinv t).2 w)
  have hZi : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, Ψ t (Zi t w) = w :=
    fun t ht w => (hΨZ t ht _).trans ((hZinv t).2 w)
  have hYR : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, F (Yi t w) ≠ 0 → ‖w‖ ≤ R := by
    intro t ht w hw
    simpa only [hYi t ht w] using hΦR t ht _ hw
  have hZR : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, F (Zi t w) ≠ 0 → ‖w‖ ≤ R := by
    intro t ht w hw
    simpa only [hZi t ht w] using hΨR t ht _ hw
  obtain ⟨D, W, hD, hW, hc⟩ := gap_controls (R := R) hs0 hsd hb.le hf hg
    (fun t ht w hw => hYR t ht w (by rwa [← hy t ht w]))
    (fun t ht w hw => hZR t ht w fun h => hw (by rw [hz t ht, h]; ring))
  have h0 := hc 0 ⟨le_rfl, hb.le⟩
  have hinit : D 0 + W 0 ≤ cutErr d q s m R M₀ M₁ ε C b1 := by
    have hfi : f 0 = F := (show IsSmoothRieszSolExt s 1 (fun _ _ => 0) F 0 b f from hf).initial
    have hgi : g 0 = fun z => B z * F z / m := (show IsSmoothRieszSolExt s 1 (fun _ _ => 0)
      (fun z => B z * F z / m) 0 b g from hg).initial
    simp only [hfi, hgi] at h0
    exact cut_initial hs0 hsd hq hF hB hε hC1 hR hM₂ hB01 hb1 hBsupp hf0 hf1 hf2 hsupp
      h0.2.2.2.1 h0.2.2.2.2.1
  have hA : 0 ≤ bootConst (fieldC1Const d s R) M₁ M₂ M (C * C) (Real.exp (K * T)) T := by
    have := LaneA.nearConst_nonneg (d := d) hsd
    have hM₁ := (norm_nonneg _).trans (hf1 0)
    have hC0 := zero_le_one.trans hC1
    unfold bootConst fieldC1Const
    positivity
  have hE := (add_nonneg h0.1.1 h0.1.2).trans hinit
  have hresult := cut_bootstrap hb.le hbT hD hW (fun t ht => (hc t ht).1.1) hA hE hsmall hinit
  suffices hstep : ∀ u ∈ Icc (0 : ℝ) b, (∀ r ∈ Icc (0 : ℝ) u, W r ≤ 1) →
      D u + W u ≤ cutErr d q s m R M₀ M₁ ε C b1 +
      bootConst (fieldC1Const d s R) M₁ M₂ M (C * C) (Real.exp (K * T)) T *
      ∫ r in (0 : ℝ)..u, (D r + W r) by
    intro u hu
    have hr := hresult hstep u hu
    have H := hc u hu
    have hw1 : W u ≤ 1 := (le_add_of_nonneg_left H.1.1).trans
      (hr.trans (hsmall.trans (by norm_num)))
    exact ⟨phase_add_one (hV u hu) H.1.2 hw1 H.2.2.1, fun x =>
      (H.2.1 x).trans ((le_add_of_nonneg_right H.1.2).trans hr)⟩
  intro u hu hw
  have sub : Icc (0 : ℝ) u ⊆ Icc 0 b := Icc_subset_Icc le_rfl hu.2
  have hV' : ∀ r ∈ Icc (0 : ℝ) u, LipschitzWith (K + 1)
      (fun z : Phase d => (z.2, rieszFieldSmooth s (g r) z.1)) :=
    fun r hr => phase_add_one (hV r (sub hr)) (hc r (sub hr)).1.2 (hw r hr) (hc r (sub hr)).2.2.1
  have hΨu := LaneH.G4b.IsSmoothCharFlow.restrict hΨ le_rfl hu.2
  have hgu := LaneH.G4b.IsSmoothRieszSol.restrict hg le_rfl hu.2
  have hr : ∀ t ∈ Icc (0 : ℝ) u, ∀ w, Ψ t (Zi t w) = w := fun t ht => hZi t (sub ht)
  have hl : ∀ t ∈ Icc (0 : ℝ) u, ∀ z, Zi t (Ψ t z) = z := by
    intro t ht z
    rw [hΨZ t (sub ht), (hZinv t).1 z]
  have hu' : u ∈ Icc (0 : ℝ) u := ⟨hu.1, le_rfl⟩
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hu.2.trans hbT) (K + 1).2)
  have hp := flow_plane_dist hs hgu (fun r h => hinv r (sub h)) hΨu hV' hl hr
  rw [hC]
  refine gap_slice_flow hs0 hsd hq hΦ hΨ hYi hZi hu (hu.2.trans hbT) hD hW
    (fun r h => (hc r (sub h)).1.2) hM (fun r h => hV r (sub h)) hV'
    (fun r h => (hc r (sub h)).2.1) (fun r h => (hc r (sub h)).2.2.1)
    (fun r h => h2 r (sub h)) (hc u hu).2.2.2.1 (hc u hu).2.2.2.2.1
    (hz u hu) (hy u hu) hF hB (invFlow_contDiff hs hg hΨ hZi hu) (invFlow_contDiff hs hf hΦ hYi hu)
    hε (Real.exp_pos _).le hR hM₂ hB01 hb1 hBsupp hf0 hf1 hf2 ?_ (hZR u hu) (hYR u hu) ?_
  · intro w
    exact (norm_fderiv_invFlow_le hΨu hV' hr hu' w).trans (hexp.trans
      (le_mul_of_one_le_right (Real.exp_pos _).le (hC ▸ hC1)))
  · intro k z
    exact (hp k u hu' z).1.2.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)) (by norm_num))

end KineticRiesz.Impl.LaneE.C4
