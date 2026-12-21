module
public import KineticRiesz.Pro.ClassBiasEv
public import KineticRiesz.Pro.CorEqualDyadEst
public import KineticRiesz.Pro.CorEqualGradientSum
public import KineticRiesz.Pro.CorEqualQJoint
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst
open KineticRiesz.Impl.LaneA.LemEstPicClass
open KineticRiesz.Pro.Class.Triple
open KineticRiesz.Pro.Class KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneT.LemEst
variable {β : ℝ}

theorem exact_comparison_bias (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) (hTmain0 : 0 ≤ T)
    (Tst : ℝ) (hTT : T < Tst) (hTs : ENNReal.ofReal Tst < rieszTMax s f₀)
    (ζ : Pos d → ℝ) (hζ : IsCompCutoff s q hq f₀ Tst ζ) (hT0 : 0 ≤ Tst)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχ0 : ∀ r : ℝ, r ≤ 1/2 → χ r = 0) (hχ1 : ∀ r : ℝ, 1 ≤ r → χ r = 1) :
    ∃ H₀ b₀ : ℝ, 0 < b₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∀ᶠ N in atTop, ∀ Ψ, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ t ∈ Icc (0:ℝ) T, ∀ S : Finset ℕ,
        let E := biasCost s hq f₀ h χ H φ (count β q N) (side β N q) Ψ bst S t
        Measurable E ∧ (∀ x, 0 ≤ E x) ∧
        ∫⁻ z, ENNReal.ofReal (E z) ∂repLaw f₀ Ψ t ≤ ENNReal.ofReal ((N : ℝ)^((-1:ℝ)/4)) := by
  obtain ⟨H₀,b₀,hb₀,hg⟩ := exact_comparison_grad_data d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT hTmain0 Tst hTT hTs ζ hζ χ hχ hχ0 hχ1
  obtain ⟨K,δ,V,M,_,_,N₀,_,_,_,_,hTC⟩ := exact_tc2 d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTs ζ hζ
  obtain ⟨W,N₁,hw⟩ := exact_exists_gridW (β := β) (q := q)
  obtain ⟨C,hC,hj⟩ := exact_joint_eventually d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT hTmain0 Tst hTT hTs ζ hζ hT0 χ hχ hχ0 hχ1
  have hn : Tendsto (fun n : ℕ => n) atTop atTop := tendsto_id
  refine ⟨max 0 H₀,b₀,hb₀,?_⟩
  intro H hH' bst hbst hbb φ φfar hφ
  obtain ⟨hH,hH₀⟩ := max_le_iff.mp hH'
  obtain ⟨D,hD,hdata⟩ := hg H hH₀ bst hbst hbb φ φfar hφ
  obtain ⟨B,hB,hdy⟩ := dyad_mass hbst (sub_pos.mpr horb)
  let U := |W| * |M * fieldConst d s V|
  have hU : 0 ≤ U := by unfold U; positivity
  have hbudget := bias_budget hU hC (mul_pos hD hB).le H
  filter_upwards [hdata,hj,eventually_ge_atTop N₀,eventually_ge_atTop N₁,
    hn.eventually hbudget, hn.eventually (eventually_gt_atTop 0)] with N hN hjN hN₀ hN₁ hbud hn'
  intro Ψ hΨ t ht S E
  let μ := fun i => densMeas (compDens f₀ Ψ i t)
  let L := fun i j x y => ∑ k ∈ S, mask (compDens f₀ Ψ i t) (compDens f₀ Ψ j t)
      (gradL s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst/2^k) i j t) x y
  have hg' := hN.2 Ψ hΨ t ht
  have ht' : t ∈ Icc (0:ℝ) Tst := ⟨ht.1,ht.2.trans hTT.le⟩
  have htc i := (hTC N hN₀ Ψ hΨ i).1 t ht'
  have hp' (i) : IsProbabilityMeasure (μ i) := (htc i).2.2.1
  have hR (i) (z) (hz : compDens f₀ Ψ i t z ≠ 0) := ((htc i).1 z hz).2
  have hb := bias_field (by omega) hs0 (by linarith) hbump hΨ ht' hn' (fun i => (htc i).2.1)
    hR (hw N hN₁) hp'
  have hl (i j) (hij : i ≠ j) :
      eLpNorm (Function.uncurry (L i j)) 2 ((μ i).prod (μ j)) ≤ ENNReal.ofReal (D*B) := by
    refine (((hg' i j hij).2 S).2.2).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity),← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hdy S) hD.le)
  have hA : 0 ≤ U / N := by positivity
  have hS := bias_score hbump hΨ ht' hA (B := C * (2 * (H * Real.log N))^2)
    (by positivity) hp' (hjN Ψ hΨ).1.1 (fun i => (htc i).2.2.2.2.1) hR hχ.continuous hχ0 hH
    (fun i => (hjN Ψ hΨ).2 i t ht' H hH) (bias s f₀ (count β q N) (side β N q) Ψ t)
    (fun i => (hb i).1) (fun i => (hb i).2)
  have hL := bias_grad μ (fun i x => bias s f₀ (count β q N) (side β N q) Ψ t i x.1) L
    hA (mul_pos hD hB).le (fun i => (hb i).1.comp measurable_fst)
    (fun i x => (hb i).2 x.1) (fun i j hij => ((hg' i j hij).2 S).1)
    (fun i j hij => ((hg' i j hij).2 S).2.1) hl hn'
  have he := bias_join (repLaw f₀ Ψ t) hS.1 hL.1 (by positivity) (by positivity)
    hS.2 hL.2 hbud
  exact ⟨he.1,fun x => add_nonneg (abs_nonneg _) (abs_nonneg _),he.2⟩


end KineticRiesz.Pro.EqualGrid
