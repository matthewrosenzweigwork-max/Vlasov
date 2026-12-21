module
public import KineticRiesz.Pro.ClassContractions
public import KineticRiesz.Pro.ClassTripleDyad
public import KineticRiesz.Impl.LaneA.ThClassFbGrowth
/-! Estimate for distinct labels, after removing their two-label projection,
for the full centered angular force, uniformly in the finite set of scales. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneP.LemEst
open KineticRiesz.Impl.LaneB.LemStats KineticRiesz.Pro.Est Triple
theorem distinct_label (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (ht0 : 0 ≤ T) (hT : ENNReal.ofReal T < rieszTMax s f₀)
    (Tst : ℝ) (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f₀)
    (ζ : Pos d → ℝ) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (h0 : ∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) (h1 : ∀ r : ℝ, 1 ≤ r → χ r = 1) :
    ∃ ξ H₀ b₀ : ℝ, 0 < ξ ∧ 0 < b₀ ∧
    ∀ H : ℝ, H₀ ≤ H → 0 < H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∃ D L ε : ℝ, 0 < D ∧ 0 < L ∧ 0 < ε ∧ ∀ᶠ N in atTop, ∀ Ψ, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
    ∀ S : Finset ℕ, ∀ t ∈ Icc (0 : ℝ) T,
    let μ := fun i => densMeas (compDens f₀ Ψ i t)
    ∃ W : Fin (nG N) → Fin (nG N) → Phase d → Phase d → ℝ,
    PairData μ W D (L * (1+Real.log (nG N))^L) ((nG N:ℝ)^(1-ε)) ∧
    ∃ E : Config d (nG N) → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
      (∫⁻ x, ENNReal.ofReal (E x) ∂Measure.pi (fun i => densMeas (compDens f₀ Ψ i t))) ≤
        ENNReal.ofReal (D * (nG N:ℝ)^(-ξ)) ∧
      ∀ x, |triple (fun i j l =>
        (∑ k ∈ S, Triple.mask (compDens f₀ Ψ i t) (compDens f₀ Ψ l t)
          (gradL s hq f₀ h χ H φ N (side N) Ψ (bst/2^k) i l t) (x i) (x l))
          (centeredKernel f₀ N (side N) Ψ (angAvgForce s q hq) j t (x i) (x j))) - ustatNonident W (fun i x => x i) x| ≤ E x := by
  obtain ⟨H₀,b₀,hb₀,hg⟩ := comparison_contractions d q s hd hs0 hs hq hp horb hextra
    β η lam A A' A'' R θ nG side hgrid hgrid0 f₀ c h hbump T ht0 hT Tst hTT hTst ζ hζ χ hχ h0 h1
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
  have hn : Tendsto nG atTop atTop := by
    rcases Nat.eq_zero_or_pos q with heq|hpos
    · rw [show nG = id from funext (hgrid0 heq)]; exact tendsto_id
    obtain ⟨hP,m,hG⟩ := hgrid hpos
    have hv := ThClassFbGrowth.tendsto_nG hG hP.1 hP.2.2.2.1
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hv.eventually (eventually_ge_atTop (b:ℝ))] with N hN
    exact_mod_cast hN
  refine ⟨D,L,ε,hD,hL,hε,?_⟩
  filter_upwards [hdata,hn.eventually hall] with N hN hn'
  intro Ψ hΨ S t ht μ
  obtain ⟨hprob,hU,htr⟩ := hN.2 Ψ hΨ t ht
  let K := fun j => centeredKernel f₀ N (side N) Ψ (angAvgForce s q hq) j t
  let G := fun (k : ℕ) i j => mask (compDens f₀ Ψ i t) (compDens f₀ Ψ j t)
    (gradL s hq f₀ h χ H φ N (side N) Ψ (bst/2^k) i j t)
  exact @hn' μ hprob K G _ hU htr S

#print axioms distinct_label
end KineticRiesz.Pro.Class
