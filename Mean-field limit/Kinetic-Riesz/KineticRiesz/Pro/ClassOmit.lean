module
public import KineticRiesz.Pro.ClassOmitCost
public import KineticRiesz.Pro.ClassOmitQuad
public import KineticRiesz.Pro.ClassTC8
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
variable {d n q N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}

open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.ThClass
variable {T Tst s c₀ b r L : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {Q : ℝ → Config d n → ℝ}

open KineticRiesz.Impl.LaneP.LemEst KineticRiesz.Impl.LaneA
variable {φ φf χ : ℝ → ℝ} {bst t H : ℝ}
variable {β η lam A A' A'' R θ : ℝ}
  {nG m : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
open KineticRiesz.Impl.LaneT.LemEst KineticRiesz.Pro.Est

theorem omission_all (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      IsGridFamily q β η lam nG m sd)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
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
    ∀ᶠ N in atTop, ∀ Ψ, IsCompFlow s q hq f₀ ζ N (sd N) Tst Ψ →
    ∀ spec exc : Finset (Fin (nG N)), (∀ i, i ∉ exc → ∀ j, sd N i j = m N) →
    ∃ (S : Finset ℕ) (ψ : ℝ → ℝ), (∀ k ∈ S, (nG N:ℝ)^(-B₀) ≤ bst/2^k ∧ bst/2^k ≤ r₀) ∧
    ∀ t ∈ Icc (0:ℝ) T,
    let μ := fun i => densMeas (compDens f₀ Ψ i t)
    let W := fun i j => pairKernel s hq f₀ h χ H ψ N (sd N) Ψ 1 i j t
    PairData μ W D (L * (1+Real.log (nG N))^L) ((nG N:ℝ)^((1:ℝ)/2)) ∧
    ∃ E : Config d (nG N) → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
      (∫⁻ x, ENNReal.ofReal (E x) ∂Measure.pi μ) ≤ ENNReal.ofReal ((nG N:ℝ)^(-ξ)) ∧
      ∀ x ∈ comparisonRegion hq f₀ h Ψ spec exc H A A' A'' t,
      let As := fun i => scoreCLM f₀ h χ H Ψ i t (x i)
      let Ls := fun i j => ∑ k ∈ S, gradL s hq f₀ h χ H φ N (sd N) Ψ (bst/2^k) i j t (x i) (x j)
      let Dv := fun i => accR s hq N (sd N) exc (fun j => (x j).1) i -
        refAcc s hq f₀ ζ N (sd N) Ψ i t (x i).1
      let b := fun i => bias s f₀ N (sd N) Ψ t i (x i).1
      let K := fun i j => centeredKernel f₀ N (sd N) Ψ (angAvgForce s q hq) j t (x i) (x j)
      |ordered (fun i j => As i (omittedK s hq f₀ N (sd N) Ψ t bst φ ψ S j (x i) (x j)))| ≤ E x ∧
      |∑ i, As i (quadErr Dv b K i)| ≤ 1 ∧
      |ordered (fun i j => Ls i j (quadErr Dv b K i))| ≤ 1 := by
  have hgr : 0 < q → PowersCond (d-q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m sd := fun h => ⟨(hgrid h).1,m,(hgrid h).2⟩
  have hn : Tendsto nG atTop atTop := by
    rcases Nat.eq_zero_or_pos q with h|h
    · rw [show nG = id from funext (hgrid0 h)]; exact tendsto_id
    · obtain ⟨hp,hg⟩ := hgrid h
      exact tendsto_grid hg hp.1 hp.2.2.2.1
  have hTTmax := (ENNReal.ofReal_le_ofReal hTT.le).trans_lt hTst
  let e := ((d-q:ℕ):ℝ)/2 + orbitExcess d q s
  have he0 : 0 ≤ e := add_nonneg (by positivity) (le_max_right _ _)
  let u := 1+B₀*(e+1)
  have hquad := omit_quad_ev hd hs0 hs hp hgrid hgrid0 hb hT hTT hTst hζ (u+1)
  have h' : 1/B₀ < ((d-q:ℕ):ℝ) - e := (div_lt_iff₀' hB).mpr hΔ
  obtain ⟨a,ha1,ha2⟩ := exists_between h'
  have ha := (by positivity : 0 < 1/B₀).trans ha1
  have haB := (div_lt_iff₀' hB).mp ha1
  let ξ := (B₀*a-1)/2
  have hξ : 0 < ξ := by unfold ξ; linarith
  have hξ' : 1-B₀*a < -ξ := by unfold ξ; linarith
  obtain ⟨He,be,hbe,he⟩ := (lem_est d q s hd hs0 hs hq hp horb hextra β η lam
    A A' A'' R θ nG sd hgr hgrid0 f₀ c₀ h hb T hTTmax).2 Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  obtain ⟨G,_,hG,_,Ng,hSc⟩ := compFlow_score_bounds d q s hd hs0 hs hq hp horb hextra β η lam
    A A' A'' R θ nG sd hgr hgrid0 f₀ c₀ h hb T hTTmax Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  obtain ⟨Kx,δ,V,M,N₀,hK,hδ,hkr,hB'⟩ := LemEstCloseEv.compFlow_KRM_ev hd hs0 hs hb hTst
    (hT.trans hTT.le) hζ (d-q) (orbitExcess d q s) β η lam A A' A'' R θ nG sd hgr hgrid0
  obtain ⟨W,N₁,hw⟩ := exists_gridW s q β η lam A A' A'' R θ nG sd hgr hgrid0
  obtain ⟨_,N₂,hdif⟩ := LemEstHessEv.compFlow_hess_ev hd hs0 hs hb hTst (hT.trans hTT.le) hζ
    (d-q) (orbitExcess d q s) β η lam A A' A'' R θ nG sd hgr hgrid0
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
    hn.eventually (eventually_ge_atTop 1)] with N hqN hgN hN₀ hN₁ hN₂ hNe hco hrate hpoly hn₁
  intro Ψ hΨ spec exc hcube
  have hn1 : 1 ≤ (nG N:ℝ) := by exact_mod_cast hn₁
  have hn0 := zero_lt_one.trans_le hn1
  obtain ⟨S,hS',hSU,hkeep⟩ := hS ((nG N:ℝ)^(-B₀)) (by positivity)
  refine ⟨S,ψ,hS',?_⟩
  intro t ht μ W'
  have ht' : t ∈ Icc (0:ℝ) Tst := ⟨ht.1,ht.2.trans hTT.le⟩
  have hE := ((hest N hNe).2 Ψ hΨ).2.2
  have hV j := (hB' N hN₀ Ψ hΨ j t ht').1
  have hw' j := (hw N hN₁ j).trans (le_abs_self W)
  have hsc (i x) (hx : 0 < compDens f₀ Ψ i t x) :
      ‖scoreCLM f₀ h χ H Ψ i t x‖ ≤ G * (h (Ψ i t 0 x))⁻¹ ^ 2 ∧
      ‖scoreCLM f₀ h χ H Ψ i t x‖ ≤ G * (2*(H*Real.log (nG N)))^2 := by
    have h1 := (hSc N hgN Ψ hΨ i t ht' H hH.le x hx).1
    exact ⟨norm_Abar_le _ _ _ _ _ _ _ _ hx h1.1, norm_Abar_le _ _ _ _ _ _ _ _ hx h1.2⟩
  have hprob (i) : IsProbabilityMeasure (densMeas (compDens f₀ Ψ i t)) :=
    (LemEstFlowMP.compFlow_measurePreserving (by omega : 1 ≤ d) hs0 (by linarith : s+1<d) hb hζ hΨ i t ht').2.2
  have hg (i) : Continuous (fun p : ℝ × Phase d => h (Ψ i (clampT Tst p.1) 0 p.2)) :=
    clamp_hflow_of_D (hT.trans hTT.le) i (fun v hv x =>
      ⟨_,LemEstTransport.compFlow_transport (by omega) hs0 (by linarith) hb hζ hΨ i hv x⟩)
  constructor
  · exact (far_data hb hΨ ht' hg (fun j => (hdif N hN₂ Ψ hΨ j t ht').1) hχ.continuous hχ0
      hH.le hψ hδψ hV (abs_nonneg W) hJ hG hw' hj hsc).mono (le_max_right _ _) hco.2.1 hco.2.2
  obtain ⟨_,_,hreg⟩ := hΨ.regular
  obtain ⟨E,hEm,hE0,hE1,hEA⟩ := hnear (nG N) N (sd N) f₀ Ψ t hprob
    (fun i => (hreg i t ht').1.continuous)
    (fun j y => ((hB' N hN₀ Ψ hΨ j t ht').2 y).trans (le_abs_self _))
    (fun j y hy => ⟨(hV j y hy).1,(hkr _ (hV j y hy).1).2,(hV j y hy).2⟩)
    hw' (fun i j hij => (Est.ae_compDens_pos hΨ ht' i).mono fun x hx => (hE i j hij t ht 0).2.1 x hx)
    ψ hψ hδψ S U ((nG N:ℝ)^(-B₀)) (by positivity) hSU hkeep hpart
    (G * (2*(H*Real.log (nG N)))^2) (by positivity)
  refine ⟨E,hEm,hE0,hE1.trans (ENNReal.ofReal_le_ofReal hrate),?_⟩
  intro x hx As Ls Dv b K
  have hsx i := (hsc i (x i) (hx.2.1 i)).2
  refine ⟨hEA x As hsx,quad_sum (e := u) hn1 (fun i => (hsx i).trans hco.1) ?_
    (hqN Ψ hΨ spec exc hcube H t ht x hx)⟩
  intro i j hij
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans (hpoly S (fun k hk => (hS' k hk).1)))
  intro k hk
  have hh := ((hE i j hij t ht k).2.2.2.2.1 _ _ (hx.2.1 i) (hx.2.1 j)).2
  exact hh.trans (mul_le_mul_of_nonneg_right (log_mono hCg.le (le_max_right _ _) _) (by positivity))

theorem omission (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1) (hq0 : 0 < q)
    (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (hP : PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ)
    (hG : IsGridFamily q β η lam nG m sd)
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
    ∀ᶠ N in atTop, ∀ Ψ, IsCompFlow s q hq f₀ ζ N (sd N) Tst Ψ →
    ∀ spec exc : Finset (Fin (nG N)), (∀ i, i ∉ exc → ∀ j, sd N i j = m N) →
    ∃ (S : Finset ℕ) (ψ : ℝ → ℝ), (∀ k ∈ S, (nG N:ℝ)^(-B₀) ≤ bst/2^k ∧ bst/2^k ≤ r₀) ∧
    ∀ t ∈ Icc (0:ℝ) T,
    let μ := fun i => densMeas (compDens f₀ Ψ i t)
    let W := fun i j => pairKernel s hq f₀ h χ H ψ N (sd N) Ψ 1 i j t
    PairData μ W D (L * (1+Real.log (nG N))^L) ((nG N:ℝ)^((1:ℝ)/2)) ∧
    ∃ E : Config d (nG N) → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
      (∫⁻ x, ENNReal.ofReal (E x) ∂Measure.pi μ) ≤ ENNReal.ofReal ((nG N:ℝ)^(-ξ)) ∧
      ∀ x ∈ comparisonRegion hq f₀ h Ψ spec exc H A A' A'' t,
      let As := fun i => scoreCLM f₀ h χ H Ψ i t (x i)
      let Ls := fun i j => ∑ k ∈ S, gradL s hq f₀ h χ H φ N (sd N) Ψ (bst/2^k) i j t (x i) (x j)
      let Dv := fun i => accR s hq N (sd N) exc (fun j => (x j).1) i -
        refAcc s hq f₀ ζ N (sd N) Ψ i t (x i).1
      let b := fun i => bias s f₀ N (sd N) Ψ t i (x i).1
      let K := fun i j => centeredKernel f₀ N (sd N) Ψ (angAvgForce s q hq) j t (x i) (x j)
      |ordered (fun i j => As i (omittedK s hq f₀ N (sd N) Ψ t bst φ ψ S j (x i) (x j)))| ≤ E x ∧
      |∑ i, As i (quadErr Dv b K i)| ≤ 1 ∧
      |ordered (fun i j => Ls i j (quadErr Dv b K i))| ≤ 1 := by
  exact omission_all hd hs0 hs hp horb hextra (fun _ => ⟨hP,hG⟩) (fun h => absurd h hq0.ne')
    hb hT hTT hTst hζ χ hχ hχ0 hχ1 hB hΔ

#print axioms omission_all
#print axioms omission
end KineticRiesz.Pro.Class
