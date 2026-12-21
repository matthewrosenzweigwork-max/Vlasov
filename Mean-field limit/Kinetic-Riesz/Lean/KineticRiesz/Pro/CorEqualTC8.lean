module
public import KineticRiesz.Pro.ClassTC8
public import KineticRiesz.Pro.CorEqualDyadEst
public import KineticRiesz.Pro.CorEqualEstData
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Pro.Class KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneT.LemEst
variable {β : ℝ}

theorem exact_tc8 (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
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
    let a := ((d-q : ℕ) : ℝ)/2 + orbitExcess d q s
    let p := 1/4 - orbitExcess d q s
    ∀ B₀ K : ℝ, 0 < B₀ → B₀*(a-1/2) < 1 → 0 < K →
    ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ D L ε ξ : ℝ, 0 < D → 0 < ε → ξ ≤ (1/(2*a))*(p/2) →
    ∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧
    ∀ᶠ N in atTop,
      (∃ Ψ, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ) ∧
      ∀ Ψ, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      ∀ t ∈ Icc (0 : ℝ) T,
      let μ := fun i => densMeas (compDens f₀ Ψ i t)
      let U := fun (k : ℕ) i j => avgU s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst/2^k) i j t
      let V := fun (k : ℕ) i j => avgV s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst/2^k) i j t
      ∀ (S : Finset ℕ), (∀ k ∈ S, (N : ℝ)^(-B₀) ≤ bst/2^k ∧ bst/2^k ≤ r₀) →
      ∀ (G : Set (Config d N)) (X : Config d N → ℝ),
      ComparisonError μ G X S V D L ε ξ →
      ∀ r : ℝ, 1 ≤ r/2 → r ≤ Real.log N ^ 2 →
        ComparisonLaw (repLaw f₀ Ψ t) G X (statSum S U) r K c' C' ((N : ℝ)^(-ξ)) := by
  obtain ⟨H₀,b₀,hb₀,hest⟩ := exact_comparison_dyad_data d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT hTmain0 Tst hTT hTst ζ hζ χ hχ h0 h1
  have hn : Tendsto (fun n : ℕ => n) atTop atTop := tendsto_id
  refine ⟨H₀,b₀,hb₀,?_⟩
  intro H hH bst hbst hbb φ φfar hφ a p B₀ K hB₀ hBa hK
  obtain ⟨C,hC,h⟩ := hest H hH bst hbst hbb φ φfar hφ
  have ha : 1/2 ≤ a := by
    have hp' : (2 : ℝ) ≤ (d-q : ℕ) := by exact_mod_cast hp
    have he : 0 ≤ orbitExcess d q s := le_max_right _ _
    unfold a
    linarith
  have hp' : 0 < p := sub_pos.mpr horb
  obtain ⟨r₀,hr₀,hcomp⟩ := dyadic_comparison_law (Phase d) hbst hp' ha hB₀ hBa hC hK
  refine ⟨r₀,hr₀,?_⟩
  intro D L ε ξ hD hε hξ
  obtain ⟨c',C',hc',hC',h'⟩ := hcomp D L ε ξ hD hε hξ
  refine ⟨c',C',hc',hC',?_⟩
  filter_upwards [h,hn.eventually h'] with N hN hN'
  refine ⟨hN.1,?_⟩
  intro Ψ hΨ t ht μ U V S hS G X hX r hr hr'
  have ht' : t ∈ Icc (0 : ℝ) Tst := ⟨ht.1, ht.2.trans hTT.le⟩
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    (KineticRiesz.Impl.LaneA.LemEstFlowMP.compFlow_measurePreserving (by omega) hs0 (by linarith)
      hbump hζ hΨ i t ht').2.2
  have hdat := hN.2 Ψ hΨ t ht
  exact hN' μ U V hdat.1 hdat.2.1 S hS G X hX r hr hr'


end KineticRiesz.Pro.EqualGrid
