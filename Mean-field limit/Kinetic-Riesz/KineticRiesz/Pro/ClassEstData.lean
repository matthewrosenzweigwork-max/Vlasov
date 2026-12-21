module

public import KineticRiesz.Pro.ClassDyadicLaws
public import KineticRiesz.Impl.LaneF.LemEst

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class


open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst
open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Pro.Est

/-- Specialize lem:est at the exact comparison data. The same choice of
initial scale and constants supplies all the bounds needed for Q, V,
and centering in the second argument of the velocity derivative. -/
theorem comparison_dyad_data (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀)
    (Tst : ℝ) (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f₀)
    (ζ : Pos d → ℝ) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (h0 : ∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) (h1 : ∀ r : ℝ, 1 ≤ r → χ r = 1) :
    ∃ H₀ b₀ : ℝ, 0 < b₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N in atTop,
      (∃ Ψ, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ) ∧
      ∀ Ψ, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ t ∈ Icc (0 : ℝ) T,
      let μ := fun i => densMeas (compDens f₀ Ψ i t)
      let a := ((d - q : ℕ) : ℝ)/2 + orbitExcess d q s
      let p := 1/4 - orbitExcess d q s
      DyadData μ (fun k i j => avgU s hq f₀ h χ H φ N (side N) Ψ (bst/2^k) i j t)
        bst (1/2+p) (a-1/2) D ∧
      DyadData μ (fun k i j => avgV s hq f₀ h χ H φ N (side N) Ψ (bst/2^k) i j t) bst p a D ∧
      ∀ (k : ℕ) i j, i ≠ j → ∀ z, 0 < compDens f₀ Ψ i t z →
        let L := gradL s hq f₀ h χ H φ N (side N) Ψ (bst/2^k) i j t z
        Integrable L (μ j) ∧ ∫ y, L y ∂μ j = 0 := by
  obtain ⟨He,be,hbe,he⟩ := (lem_est d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side
    hgrid hgrid0 f₀ c h hbump T hT).2 Tst hTT hTst ζ hζ χ hχ h0 h1
  obtain ⟨Hk,bk,hbk,hk⟩ := KineticRiesz.Impl.LaneT.LemEst.compFlow_kernel_bounds
    d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side
    hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχ h0 h1
  obtain ⟨_,_,_,_,_,_,Nt,_,_,_,_,hTC⟩ := KineticRiesz.Impl.LaneA.LemEstTC2.compFlow_tc2
    d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side
    hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ
  have hgap : 0 < Tst-T := sub_pos.mpr hTT
  refine ⟨max 0 (max He Hk), min (min 1 ((Tst-T)^2)) (min be bk), by positivity, ?_⟩
  intro H hH' bst hbst hbb φ φfar hφ
  obtain ⟨hH,hH'⟩ := max_le_iff.mp hH'
  obtain ⟨hHe,hHk⟩ := max_le_iff.mp hH'
  obtain ⟨hb1,hwin⟩ := le_min_iff.mp (le_min_iff.mp hbb).1
  obtain ⟨hbe',hbk'⟩ := le_min_iff.mp (le_min_iff.mp hbb).2
  obtain ⟨C,Ne,hest⟩ := he H hHe bst hbst hbe' φ φfar hφ
  obtain ⟨K,M,hK,hM,Nk,hker⟩ := hk H hHk bst hbst hbk' φ φfar hφ
  let D := max 3 (max C (K*(2*H)^2*(1+M)))
  have hD3 : 3 ≤ D := le_max_left _ _
  obtain ⟨hCD,hKD⟩ := max_le_iff.mp (show max C (K*(2*H)^2*(1+M)) ≤ D from le_max_right _ _)
  have hD : 0 < D := by linarith
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_ge_atTop Nt, eventually_ge_atTop Ne, eventually_ge_atTop Nk] with N ht0 he0 hk0
  refine ⟨(hest N he0).1,?_⟩
  intro Ψ hΨ t ht μ a p
  have hE := ((hest N he0).2 Ψ hΨ).2.2
  have hTC' := hTC N ht0 Ψ hΨ
  have ht' : t ∈ Icc (0 : ℝ) Tst := ⟨ht.1, ht.2.trans hTT.le⟩
  have hg (i) : Continuous (fun x : ℝ × Phase d => h (Ψ i (clampT Tst x.1) 0 x.2)) :=
    clamp_hflow_of_D (ht'.1.trans ht'.2) i (fun u hu z => ⟨_, ((hTC' i).1 u hu).2.2.2.2.2.2 z⟩)
  have hdif := fun i u hu => ((hTC' i).1 u hu).2.2.2.2.1
  have hprob (i) : IsProbabilityMeasure (μ i) := ((hTC' i).1 t ht').2.2.1
  have hb (k : ℕ) : 0 < bst/2^k := by positivity
  have hb' (k : ℕ) : bst/2^k ≤ bst := div_le_self hbst.le (one_le_pow₀ (by norm_num))
  have hw (k : ℕ) : t ∈ Icc (0 : ℝ) (Tst - Real.sqrt (bst/2^k)) := by
    have hs' := Real.sqrt_le_iff.mpr ⟨hgap.le, (hb' k).trans hwin⟩
    exact ⟨ht.1, by linarith [ht.2]⟩
  have hd' : 1 ≤ d := by omega
  have hs' : s+1 < d := by linarith
  refine ⟨dyadData_of_est hΨ ht' hprob _ hbst hD.le hCD ?_ ?_,
    dyadData_of_est hΨ ht' hprob _ hbst hD.le hCD ?_ ?_, ?_⟩
  · intro k i j _
    have h := avgU_center hd' hs0 hs' hbump hζ hΨ i j hg hdif hχ.continuous h0 hH (hb k)
      hφ.1.continuous hφ.2.1 (hw k)
    exact ⟨h.1,h.2.1⟩
  · intro k i j hij
    obtain ⟨_,_,_,hu,hulim,_,hcol,hrow⟩ := hE i j hij.ne t ht k
    refine ⟨hu,fun z hz => (hrow z hz).2,fun y hy => (hcol y hy).2,?_⟩
    intro z y hz hy
    rw [neg_sub]
    exact (hulim z y hz hy).1.trans (mul_le_mul_of_nonneg_right (log_mono hD.le hCD _) (by positivity))
  · intro k i j _
    have h := avgV_center hd' hs0 hs' hbump hζ hΨ i j hg hdif hχ.continuous h0 hH (hb k)
      hφ.1.continuous hφ.2.1 (hw k)
    exact ⟨h.1,h.2.1⟩
  · intro k i j hij
    obtain ⟨_,_,hv,_,_,_,hcol,hrow⟩ := hE i j hij.ne t ht k
    refine ⟨le_trans (le_add_right le_rfl) hv,fun z hz => le_trans (le_add_right le_rfl) (hrow z hz).1,
      fun y hy => le_trans (le_add_right le_rfl) (hcol y hy).1,?_⟩
    have hpt : PointBounds s hq f₀ h χ H φ N (side N) Ψ (bst/2^k) i j t K M :=
      hker N hk0 Ψ hΨ i j hij.ne t ht _ (hb k) (hb' k)
    exact fun z y hz hy => avgV_sup hK hH hM (hb k) ((hb' k).trans hb1) hpt hD3 hKD hz hy
  · intro k i j hij z hz
    obtain ⟨hu,_,_,_,hl,_⟩ := hE i j hij t ht k
    exact gradL_center hd' hs0 hs' hbump hζ hΨ i j hg hdif hχ.continuous h0 hH (hb k)
      hφ.1.continuous hφ.2.1 (hw k) (fun x y hx hy => (hu x y hx hy).2)
      (fun x y hx hy => (hl x y hx hy).2) z hz

#print axioms comparison_dyad_data

end KineticRiesz.Pro.Class
