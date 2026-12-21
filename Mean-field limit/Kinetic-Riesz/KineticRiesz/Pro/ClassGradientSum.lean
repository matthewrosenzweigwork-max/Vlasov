module

public import KineticRiesz.Pro.ClassDyadicLaws
public import KineticRiesz.Frozen.LaneF.LemEst
public import KineticRiesz.Pro.ClassGradMask
public import KineticRiesz.Pro.ClassForceTrip

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class


open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst
open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Pro.Est

open Triple
lemma centered_sum_normed {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (ν : Measure X) (S : Finset ℕ)
    (F : ℕ → X → E) (h : ∀ k, Integrable (F k) ν ∧ ∫ y, F k y ∂ν = 0) :
    Integrable (fun y => ∑ k ∈ S, F k y) ν ∧ ∫ y, ∑ k ∈ S, F k y ∂ν = 0 := by
  have ha : ∀ k ∈ S, Integrable (F k) ν := fun k _ => (h k).1
  refine ⟨integrable_finsetSum S ha, ?_⟩
  rw [integral_finsetSum S ha]
  exact Finset.sum_eq_zero fun k _ => (h k).2

lemma lp_sum_normed {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (ν : Measure X) (S : Finset ℕ) (F : ℕ → X → E) (c : ℕ → ℝ≥0∞)
    (h : ∀ k, eLpNorm (F k) 2 ν ≤ c k) : eLpNorm (∑ k ∈ S, F k) 2 ν ≤ ∑ k ∈ S, c k := by
  have hb : ∀ k ∈ S, eLpNorm (F k) 2 ν ≤ c k := fun k _ => h k
  exact (eLpNorm_sum_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (Finset.sum_le_sum hb)

lemma gradient_sum {d : ℕ} (μ ν : Measure (Phase d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f g : Phase d → ℝ) (L : ℕ → Phase d → Phase d → Pos d →L[ℝ] ℝ)
    (c : ℕ → ℝ≥0∞) (S : Finset ℕ)
    (hx : ∀ᵐ x ∂μ, 0 < f x) (hy : ∀ᵐ y ∂ν, 0 < g y)
    (hm : ∀ k, Measurable (Function.uncurry (mask f g (L k))))
    (hc : ∀ k x, 0 < f x → Integrable (L k x) ν ∧ ∫ y, L k x y ∂ν = 0)
    (hl : ∀ k, eLpNorm (Function.uncurry (L k)) 2 (μ.prod ν) ≤ c k) :
    let G := fun x y => ∑ k ∈ S, mask f g (L k) x y
    Measurable (Function.uncurry G) ∧
    (∀ᵐ x ∂μ, Integrable (G x) ν ∧ ∫ y, G x y ∂ν = 0) ∧
    eLpNorm (Function.uncurry G) 2 (μ.prod ν) ≤ ∑ k ∈ S, c k := by
  intro G
  let F := fun k => mask f g (L k)
  refine ⟨Finset.measurable_fun_sum S (fun k _ => hm k),?_,?_⟩
  · filter_upwards [hx] with x hpos
    have h (k) : Integrable (F k x) ν ∧ ∫ y, F k x y ∂ν = 0 := by
      have he : F k x =ᵐ[ν] L k x := hy.mono (fun _ hy' => mask_eq hpos hy')
      exact ⟨(hc k x hpos).1.congr he.symm, (integral_congr_ae he).trans (hc k x hpos).2⟩
    exact centered_sum_normed ν S (fun k => F k x) h
  · have he : Function.uncurry G = ∑ k ∈ S, Function.uncurry (F k) := by
      funext w; rw [Finset.sum_apply]; rfl
    rw [he]
    refine lp_sum_normed (μ.prod ν) S (fun k => Function.uncurry (F k)) c ?_
    intro k
    have he' : Function.uncurry (F k) =ᵐ[μ.prod ν] Function.uncurry (L k) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx, Measure.quasiMeasurePreserving_snd.ae hy]
        with w hw hw'
      exact mask_eq hw hw'
    exact (eLpNorm_congr_ae he').trans_le (hl k)

/-- TC-7 data for any finite selection of retained scales. The derivatives
are extended by zero off the positive-density region. -/
theorem comparison_grad_data (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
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
      let p := 1/4 - orbitExcess d q s
      let L := fun (k : ℕ) i j => gradL s hq f₀ h χ H φ N (side N) Ψ (bst/2^k) i j t
      ∀ i j, i ≠ j →
        (∀ᵐ x ∂μ i, Integrable (fun y : Phase d => angAvgForce s q hq x.1 y.1) (μ j)) ∧
        ∀ S : Finset ℕ,
        let G := fun x y => ∑ k ∈ S, mask (compDens f₀ Ψ i t) (compDens f₀ Ψ j t) (L k i j) x y
        Measurable (Function.uncurry G) ∧
        (∀ᵐ x ∂μ i, Integrable (G x) (μ j) ∧ ∫ y, G x y ∂μ j = 0) ∧
        eLpNorm (Function.uncurry G) 2 ((μ i).prod (μ j)) ≤
          ∑ k ∈ S, ENNReal.ofReal (D * (bst/2^k)^p) := by
  obtain ⟨He,be,hbe,he⟩ := (KineticRiesz.LaneF.lem_est d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side
    hgrid hgrid0 f₀ c h hbump T hT).2 Tst hTT hTst ζ hζ χ hχ h0 h1
  obtain ⟨_,_,_,_,_,_,Nt,_,_,_,_,hTC⟩ := KineticRiesz.Impl.LaneA.LemEstTC2.compFlow_tc2
    d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side
    hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ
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

#print axioms comparison_grad_data
end KineticRiesz.Pro.Class
