module
public import KineticRiesz.Pro.ClassDistinctFinal
public import KineticRiesz.Pro.CorEqualDyadEst
public import KineticRiesz.Pro.CorEqualContractions
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneP.LemEst
open KineticRiesz.Impl.LaneB.LemStats KineticRiesz.Pro.Est KineticRiesz.Pro.Class.Triple
open KineticRiesz.Pro.Class KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneT.LemEst
variable {β : ℝ}

theorem exact_distinct_label (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (ht0 : 0 ≤ T) (hT : ENNReal.ofReal T < rieszTMax s f₀)
    (Tst : ℝ) (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f₀)
    (ζ : Pos d → ℝ) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (h0 : ∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) (h1 : ∀ r : ℝ, 1 ≤ r → χ r = 1) :
    ∃ ξ H₀ b₀ : ℝ, 0 < ξ ∧ 0 < b₀ ∧
    ∀ H : ℝ, H₀ ≤ H → 0 < H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∃ D L ε : ℝ, 0 < D ∧ 0 < L ∧ 0 < ε ∧ ∀ᶠ N in atTop, ∀ Ψ, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
    ∀ S : Finset ℕ, ∀ t ∈ Icc (0 : ℝ) T,
    let μ := fun i => densMeas (compDens f₀ Ψ i t)
    ∃ W : Fin N → Fin N → Phase d → Phase d → ℝ,
    PairData μ W D (L * (1+Real.log N)^L) ((N : ℝ)^(1-ε)) ∧
    ∃ E : Config d N → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
      (∫⁻ x, ENNReal.ofReal (E x) ∂Measure.pi (fun i => densMeas (compDens f₀ Ψ i t))) ≤
        ENNReal.ofReal (D * (N : ℝ)^(-ξ)) ∧
      ∀ x, |triple (fun i j l =>
        (∑ k ∈ S, KineticRiesz.Pro.Class.Triple.mask (compDens f₀ Ψ i t) (compDens f₀ Ψ l t)
          (gradL s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst/2^k) i l t) (x i) (x l))
          (centeredKernel f₀ (count β q N) (side β N q) Ψ (angAvgForce s q hq) j t (x i) (x j))) - ustatNonident W (fun i x => x i) x| ≤ E x := by
  obtain ⟨H₀,b₀,hb₀,hg⟩ := exact_comparison_contractions d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T ht0 hT Tst hTT hTst ζ hζ χ hχ h0 h1
  let a := ((d-q:ℕ):ℝ)/2 + orbitExcess d q s
  let p := 1/4 - orbitExcess d q s
  have he : 0 ≤ orbitExcess d q s := by unfold orbitExcess; exact le_max_right _ _
  have ha : 0 ≤ a := by unfold a; positivity
  have hp' : 0 < p := sub_pos.mpr horb
  let z := 1/(a+1)
  have hz : 0 < z := by unfold z; positivity
  have hza : z*a < 1 := by
    rw [show z*a = a/(a+1) by unfold z; ring]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  let ξ := min (1/8) (z*(p/2))
  refine ⟨ξ,H₀,b₀,by unfold ξ; positivity,hb₀,?_⟩
  intro H hH _ bst hbst hbb φ φfar hφ
  obtain ⟨J,C,hJ,hC,hdata⟩ := hg H hH bst hbst hbb φ φfar hφ
  obtain ⟨D,L,ε,hD,hL,hε,hall⟩ := triple_dyad (Phase d) d hbst hp' ha hC hJ hz hza
    (show ξ ≤ z*(p/2) from min_le_right _ _) (min_le_left _ _)
  have hn : Tendsto (fun n : ℕ => n) atTop atTop := tendsto_id
  refine ⟨D,L,ε,hD,hL,hε,?_⟩
  filter_upwards [hdata,hn.eventually hall] with N hN hn'
  intro Ψ hΨ S t ht μ
  obtain ⟨hprob,hU,htr⟩ := hN.2 Ψ hΨ t ht
  let K := fun j => centeredKernel f₀ (count β q N) (side β N q) Ψ (angAvgForce s q hq) j t
  let G := fun (k : ℕ) i j => mask (compDens f₀ Ψ i t) (compDens f₀ Ψ j t)
    (gradL s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst/2^k) i j t)
  exact @hn' μ hprob K G _ hU htr S


end KineticRiesz.Pro.EqualGrid
