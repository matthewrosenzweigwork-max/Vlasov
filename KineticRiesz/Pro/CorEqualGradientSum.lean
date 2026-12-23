module
public import KineticRiesz.Pro.ClassGradientSum
public import KineticRiesz.Pro.CorEqualDyadEst
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst
open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Pro.Est
open KineticRiesz.Pro.Class.Triple
open KineticRiesz.Pro.Class KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneT.LemEst
variable {β : ℝ}

theorem exact_comparison_grad_data (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) (hTmain0 : 0 ≤ T)
    (Tst : ℝ) (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f₀)
    (ζ : Pos d → ℝ) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (h0 : ∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) (h1 : ∀ r : ℝ, 1 ≤ r → χ r = 1) :
    ∃ H₀ b₀ : ℝ, 0 < b₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N in atTop,
      (∃ Ψ, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ) ∧
      ∀ Ψ, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ t ∈ Icc (0 : ℝ) T,
      let μ := fun i => densMeas (compDens f₀ Ψ i t)
      let p := 1/4 - orbitExcess d q s
      let L := fun (k : ℕ) i j => gradL s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst/2^k) i j t
      ∀ i j, i ≠ j →
        (∀ᵐ x ∂μ i, Integrable (fun y : Phase d => angAvgForce s q hq x.1 y.1) (μ j)) ∧
        ∀ S : Finset ℕ,
        let G := fun x y => ∑ k ∈ S, mask (compDens f₀ Ψ i t) (compDens f₀ Ψ j t) (L k i j) x y
        Measurable (Function.uncurry G) ∧
        (∀ᵐ x ∂μ i, Integrable (G x) (μ j) ∧ ∫ y, G x y ∂μ j = 0) ∧
        eLpNorm (Function.uncurry G) 2 ((μ i).prod (μ j)) ≤
          ∑ k ∈ S, ENNReal.ofReal (D * (bst/2^k)^p) := by
  obtain ⟨He,be,hbe,he⟩ := (exact_dyad_est d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT hTmain0).2 Tst hTT hTst ζ hζ χ hχ h0 h1
  obtain ⟨_,_,_,_,_,_,Nt,_,_,_,_,hTC⟩ := exact_tc2 d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ
  have hgap : 0 < Tst-T := sub_pos.mpr hTT
  refine ⟨max 0 He, min (min 1 ((Tst-T)^2)) be, by positivity, ?_⟩
  intro H hH' bst hbst hbb φ φfar hφ
  obtain ⟨hH,hH'⟩ := max_le_iff.mp hH'
  have hHe := hH'
  obtain ⟨hb1,hwin⟩ := le_min_iff.mp (le_min_iff.mp hbb).1
  have hbe' := (le_min_iff.mp hbb).2
  obtain ⟨C,Ne,hest⟩ := he H hHe bst hbst hbe' φ φfar hφ
  let D := max 1 C
  have hCD : C ≤ D := le_max_right _ _
  have hD : 0 < D := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_ge_atTop Nt, eventually_ge_atTop Ne] with N ht0 he0
  refine ⟨(hest N he0).1,?_⟩
  intro Ψ hΨ t ht μ p L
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
  intro i j hij
  have hx := ae_compDens_pos hΨ ht' i
  have hy := ae_compDens_pos hΨ ht' j
  refine ⟨hx.mono (fun x hpos => (hE i j hij t ht 0).2.1 x hpos),?_⟩
  intro S
  refine gradient_sum (μ i) (μ j) _ _ (fun k => L k i j)
    (fun k => ENNReal.ofReal (D * (bst/2^k)^p)) S hx hy ?_ ?_ ?_
  · intro k
    obtain ⟨_,_,hreg⟩ := hΨ.regular
    have hu := (hE i j hij t ht k).1
    have hum := (avgU_center hd' hs0 hs' hbump hζ hΨ i j hg hdif hχ.continuous h0 hH (hb k)
      hφ.1.continuous hφ.2.1 (hw k)).1
    exact mask_meas (hreg i t ht').1.continuous.measurable (hreg j t ht').1.continuous.measurable
      hum (fun x y hx hy => (hu x y hx hy).2)
  · intro k x hpos
    obtain ⟨hu,_,_,_,hl,_⟩ := hE i j hij t ht k
    exact gradL_center hd' hs0 hs' hbump hζ hΨ i j hg hdif hχ.continuous h0 hH (hb k)
        hφ.1.continuous hφ.2.1 (hw k) (fun x y hx hy => (hu x y hx hy).2)
        (fun x y hx hy => (hl x y hx hy).2) x hpos
  · intro k
    exact (le_trans (le_add_left le_rfl) (hE i j hij t ht k).2.2.1).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCD (by positivity)))


end KineticRiesz.Pro.EqualGrid
