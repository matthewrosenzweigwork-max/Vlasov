module
public import KineticRiesz.Pro.ClassOmit
public import KineticRiesz.Pro.CorEqualOmitQuad
public import KineticRiesz.Pro.CorEqualDyadEst
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.EqualGrid
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Pro.Class
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.ThClass
open KineticRiesz.Impl.LaneP.LemEst KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneT.LemEst KineticRiesz.Pro.Est
variable {d n q N : ℕ} {hq : 2*q ≤ d}
variable {T Tst s c₀ β A A' A'' : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}

theorem exact_omission_all (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1) (hAβ : A < β)
    (hb : BumpWith q hq c₀ h f₀) (hT : 0 ≤ T)
    (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f₀)
    (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχ0 : ∀ r : ℝ, r ≤ 1/2 → χ r = 0) (hχ1 : ∀ r : ℝ, 1 ≤ r → χ r = 1) {B₀ : ℝ} (hB : 0 < B₀)
    (hΔ : 1 < B₀ * (((d-q:ℕ):ℝ) - (((d-q:ℕ):ℝ)/2 + orbitExcess d q s))) :
    ∃ ξ H₀ b₀ : ℝ, 0 < ξ ∧ 0 < b₀ ∧
    ∀ H : ℝ, H₀ ≤ H → 0 < H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∀ r₀ : ℝ, 0 < r₀ →
    ∃ D L : ℝ, 0 < D ∧ 0 < L ∧
    ∀ᶠ N in atTop, ∀ Ψ, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
    ∃ (S : Finset ℕ) (ψ : ℝ → ℝ), (∀ k ∈ S, (N : ℝ)^(-B₀) ≤ bst/2^k ∧ bst/2^k ≤ r₀) ∧
    ∀ t ∈ Icc (0:ℝ) T,
    let μ := fun i => densMeas (compDens f₀ Ψ i t)
    let W := fun i j => pairKernel s hq f₀ h χ H ψ (count β q N) (side β N q) Ψ 1 i j t
    PairData μ W D (L * (1+Real.log N)^L) ((N : ℝ)^((1:ℝ)/2)) ∧
    ∃ E : Config d N → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
      (∫⁻ x, ENNReal.ofReal (E x) ∂Measure.pi μ) ≤ ENNReal.ofReal ((N : ℝ)^(-ξ)) ∧
      ∀ x ∈ comparisonRegion hq f₀ h Ψ ∅ ∅ H A A' A'' t,
      let As := fun i => scoreCLM f₀ h χ H Ψ i t (x i)
      let Ls := fun i j => ∑ k ∈ S, gradL s hq f₀ h χ H φ (count β q N) (side β N q) Ψ (bst/2^k) i j t (x i) (x j)
      let Dv := fun i => accR s hq (count β q N) (side β N q) ∅ (fun j => (x j).1) i -
        refAcc s hq f₀ ζ (count β q N) (side β N q) Ψ i t (x i).1
      let b := fun i => bias s f₀ (count β q N) (side β N q) Ψ t i (x i).1
      let K := fun i j => centeredKernel f₀ (count β q N) (side β N q) Ψ (angAvgForce s q hq) j t (x i) (x j)
      |ordered (fun i j => As i (omittedK s hq f₀ (count β q N) (side β N q) Ψ t bst φ ψ S j (x i) (x j)))| ≤ E x ∧
      |∑ i, As i (quadErr Dv b K i)| ≤ 1 ∧
      |ordered (fun i j => Ls i j (quadErr Dv b K i))| ≤ 1 := by
  have hn : Tendsto (fun n : ℕ => n) atTop atTop := tendsto_id
  have hTTmax := (ENNReal.ofReal_le_ofReal hTT.le).trans_lt hTst
  let e := ((d-q:ℕ):ℝ)/2 + orbitExcess d q s
  have he0 : 0 ≤ e := add_nonneg (by positivity) (le_max_right _ _)
  let u := 1+B₀*(e+1)
  have hquad := exact_omit_quad_ev (A' := A') (A'' := A'') hd hs0 hs hp hq0 hβ hrate hAβ hb hT hTT hTst hζ (u+1)
  have h' : 1/B₀ < ((d-q:ℕ):ℝ) - e := (div_lt_iff₀' hB).mpr hΔ
  obtain ⟨a,ha1,ha2⟩ := exists_between h'
  have ha := (by positivity : 0 < 1/B₀).trans ha1
  have haB := (div_lt_iff₀' hB).mp ha1
  let ξ := (B₀*a-1)/2
  have hξ : 0 < ξ := by unfold ξ; linarith
  have hξ' : 1-B₀*a < -ξ := by unfold ξ; linarith
  obtain ⟨He,be,hbe,he⟩ := (exact_dyad_est d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c₀ h hb T hTTmax hT).2 Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  obtain ⟨G,_,hG,_,Ng,hSc⟩ := exact_score_bounds d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c₀ h hb T hTTmax Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  obtain ⟨Kx,δ,V,M,N₀,hK,hδ,hkr,hB'⟩ := exact_compFlow_KRM hd hs0 hs hb hTst (hT.trans hTT.le) hζ hq0 hβ hrate
  obtain ⟨W,N₁,hw⟩ := exact_exists_gridW (β := β) (q := q)
  obtain ⟨_,N₂,hdif⟩ := exact_compFlow_hess hd hs0 hs hb hTst (hT.trans hTT.le) hζ hq0 hβ hrate
  refine ⟨ξ,He,min be (1/2),hξ,by positivity,?_⟩
  intro H hHe hH bst hbst hbb φ φfar hφ r₀ hr₀
  obtain ⟨C,Ne,hest⟩ := he H hHe bst hbst (le_min_iff.mp hbb).1 φ φfar hφ
  obtain ⟨ψ,U,hψ,hδψ,hpart,hS⟩ := omit_choice hbst hφ hr₀
  obtain ⟨J,hJ,hj⟩ := omit_far_raw hq hs0 hK hψ hδψ
  obtain ⟨L,hL,hcost⟩ := far_cost (H := H) hG (show 0 ≤ |W| * (J+J) by positivity) hB.le he0
  obtain ⟨Z,hZ,hnear⟩ := omit_near hq hs0 hp hK hδ V (abs_nonneg M) (abs_nonneg W)
    hbst (le_min_iff.mp hbb).2 hφ.1.continuous hφ.2.1 ha ha2
  let M' := c₀ * (Nat.factorial 4 : ℝ) * volume.real (Metric.closedBall (0 : Phase d) V)
  let C' := G * (|W| * (J+J))
  let D := max 1 (Real.sqrt (2*C'^2*(M'+M')))
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  let Cg := max 1 C
  have hCg : 0 < Cg := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨D,L,hD,hL,?_⟩
  filter_upwards [hquad, eventually_ge_atTop Ng, eventually_ge_atTop N₀, eventually_ge_atTop N₁,
    eventually_ge_atTop N₂, eventually_ge_atTop Ne,hn.eventually hcost,
    hn.eventually (omit_rate hξ' hG hZ H),hn.eventually (retained_poly hbst hCg he0 B₀),
    hn.eventually (eventually_ge_atTop 1)] with N hqN hgN hN₀ hN₁ hN₂ hNe hco horr hpoly hn₁
  intro Ψ hΨ
  have hn1 : 1 ≤ (N : ℝ) := by exact_mod_cast hn₁
  have hn0 := zero_lt_one.trans_le hn1
  obtain ⟨S,hS',hSU,hkeep⟩ := hS ((N : ℝ)^(-B₀)) (by positivity)
  refine ⟨S,ψ,hS',?_⟩
  intro t ht μ W'
  have ht' : t ∈ Icc (0:ℝ) Tst := ⟨ht.1,ht.2.trans hTT.le⟩
  have hE := ((hest N hNe).2 Ψ hΨ).2.2
  have hV j := (hB' N hN₀ Ψ hΨ j t ht').1
  have hw' j := (hw N hN₁ j).trans (le_abs_self W)
  have hsc (i x) (hx : 0 < compDens f₀ Ψ i t x) :
      ‖scoreCLM f₀ h χ H Ψ i t x‖ ≤ G * (h (Ψ i t 0 x))⁻¹ ^ 2 ∧
      ‖scoreCLM f₀ h χ H Ψ i t x‖ ≤ G * (2*(H*Real.log N))^2 := by
    have h1 := (hSc N hgN Ψ hΨ i t ht' H hH.le x hx).1
    exact ⟨norm_Abar_le _ _ _ _ _ _ _ _ hx h1.1, norm_Abar_le _ _ _ _ _ _ _ _ hx h1.2⟩
  have hprob (i) : IsProbabilityMeasure (densMeas (compDens f₀ Ψ i t)) :=
    (LemEstFlowMP.compFlow_measurePreserving (by omega : 1 ≤ d) hs0 (by linarith : s+1<d) hb hζ hΨ i t ht').2.2
  have hg (i) : Continuous (fun p : ℝ × Phase d => h (Ψ i (KineticRiesz.Impl.LaneA.LemEstPicClass.clampT Tst p.1) 0 p.2)) :=
    clamp_hflow_of_D (hT.trans hTT.le) i (fun v hv x =>
      ⟨_,LemEstTransport.compFlow_transport (by omega) hs0 (by linarith) hb hζ hΨ i hv x⟩)
  constructor
  · exact (far_data hb hΨ ht' hg (fun j => (hdif N hN₂ Ψ hΨ j t ht').1) hχ.continuous hχ0
      hH.le hψ hδψ hV (abs_nonneg W) hJ hG hw' hj hsc).mono (le_max_right _ _) hco.2.1 hco.2.2
  obtain ⟨_,_,hreg⟩ := hΨ.regular
  obtain ⟨E,hEm,hE0,hE1,hEA⟩ := hnear N (count β q N) (side β N q) f₀ Ψ t hprob
    (fun i => (hreg i t ht').1.continuous)
    (fun j y => ((hB' N hN₀ Ψ hΨ j t ht').2 y).trans (le_abs_self _))
    (fun j y hy => ⟨(hV j y hy).1,(hkr _ (hV j y hy).1).2,(hV j y hy).2⟩)
    hw' (fun i j hij => (Est.ae_compDens_pos hΨ ht' i).mono fun x hx => (hE i j hij t ht 0).2.1 x hx)
    ψ hψ hδψ S U ((N : ℝ)^(-B₀)) (by positivity) hSU hkeep hpart
    (G * (2*(H*Real.log N))^2) (by positivity)
  refine ⟨E,hEm,hE0,hE1.trans (ENNReal.ofReal_le_ofReal horr),?_⟩
  intro x hx As Ls Dv b K
  have hsx i := (hsc i (x i) (hx.2.1 i)).2
  refine ⟨hEA x As hsx,quad_sum (e := u) hn1 (fun i => (hsx i).trans hco.1) ?_
    (hqN Ψ hΨ H t ht x hx)⟩
  intro i j hij
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans (hpoly S (fun k hk => (hS' k hk).1)))
  intro k hk
  have hh := ((hE i j hij t ht k).2.2.2.2.1 _ _ (hx.2.1 i) (hx.2.1 j)).2
  exact hh.trans (mul_le_mul_of_nonneg_right (log_mono hCg.le (le_max_right _ _) _) (by positivity))


end KineticRiesz.Pro.EqualGrid
