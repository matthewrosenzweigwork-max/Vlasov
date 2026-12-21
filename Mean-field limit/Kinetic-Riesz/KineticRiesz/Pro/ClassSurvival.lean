module
public import KineticRiesz.Pro.ClassResidual
public import KineticRiesz.Pro.ClassReduction

/-! Tracking from a quantified stopping bound for the representative flow. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneF
variable {d q n N : ℕ} {hq : 2 * q ≤ d} {s c T Tst : ℝ}
variable {μ h : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {ζ : Pos d → ℝ}
variable {nG m : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
variable {β η lam A A' A'' R θ : ℝ}

variable {K : Set (Pos d)} {δ : ℝ}

def SurvivalBound (s : ℝ) (hq : 2 * q ≤ d) (lam A A' A'' : ℝ)
    (K : Set (Pos d)) (δ T Tst : ℝ) (μ : Phase d → ℝ) (ζ : Pos d → ℝ)
    (nG m : ℕ → ℕ) (sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ) (l γ : ℝ) : Prop :=
  ∃ (Csp : ℝ) (C : ℝ≥0∞), C ≠ ⊤ ∧
    ∀ᶠ N in atTop, ∃ (Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d)
        (Y : ℝ → Config d (nG N) → Config d (nG N)) (S : Set (Config d (nG N)))
        (acc : ℝ → Config d (nG N) → Fin (nG N) → Pos d),
      IsCompFlow s q hq μ ζ N (sd N) Tst Ψ ∧
      survivors s hq lam A A' A'' K δ T Csp N (m N) (sd N) Y S acc ∧ MeasurableSet S ∧
      Measurable (fun p : Config d (nG N) × ℝ => Y p.2 p.1) ∧
      prodLaw μ (nG N) Sᶜ ≤ (nG N : ℝ≥0∞) ^ (-γ) * C ∧
      (∀ t ∈ Icc (0 : ℝ) T, ((prodLaw μ (nG N)).restrict S).map (Y t) ≤
        (nG N : ℝ≥0∞) ^ (3 * l) • Measure.pi (fun j => densMeas (compDens μ Ψ j t)))

theorem survivors.mono {side : Fin n → Fin q → ℕ} {m : ℕ}
    {Y : ℝ → Config d n → Config d n} {S : Set (Config d n)}
    {acc : ℝ → Config d n → Fin n → Pos d} {Csp : ℝ}
    (h : survivors s hq lam A A' A'' K δ T Csp N m side Y S acc)
    {K' : Set (Pos d)} {δ' : ℝ} (hK : K ⊆ K') (hδ : δ' ≤ δ) :
    survivors s hq lam A A' A'' K' δ' T Csp N m side Y S acc := by
  obtain ⟨spec, exc, hse, hcube, hsp, hex, hs⟩ := h
  refine ⟨spec, exc, hse, hcube, hsp, hex, fun x hx => ?_⟩
  obtain ⟨h0, hder, hacc, hKx, hA, hA', hA''⟩ := hs x hx
  exact ⟨h0, hder, hacc, fun t ht i =>
    ⟨hK (hKx t ht i).1, fun j => hδ.trans ((hKx t ht i).2 j)⟩, hA, hA', hA''⟩

theorem tracking_probability_of_stop (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4) (hq0 : 0 < q)
    (hP : PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ)
    (hG : IsGridFamily q β η lam nG m sd) (hK : IsCompact K) (hδ : 0 < δ)
    (hT0 : 0 < T) (hTT : T ≤ Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s μ)
    (hb : BumpWith q hq c h μ) (hΦ : IsRieszCharSol s μ T Φ)
    (hζ : IsCompCutoff s q hq μ Tst ζ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (l κ γ : ℝ), κ + 3 * l < ρ → κ < γ →
    SurvivalBound s hq lam A A' A'' K δ T Tst μ ζ nG m sd l γ →
    ∀ (P : (N : ℕ) → Measure (DataSp d q (nG N) (sd N))),
    AdmData hq θ nG sd P → LikeCond μ κ nG sd P →
    ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N => arrayLaw hq N (P N)
      {Z | ε ≤ (N : ℝ≥0∞)⁻¹ * ∑ i, ⨆ t : Icc (0 : ℝ) T,
        edist (particlePath (odeField s 1) T Z t i) (Φ t (Z i))}) atTop (𝓝 0) := by
  obtain ⟨K',δ',V,M,N₀,hK',hδ',hkr,hB⟩ := LemEstCloseEv.compFlow_KRM_ev hd hs0 hsd hb hTst
    (hT0.le.trans hTT) hζ (d-q) (orbitExcess d q s) β η lam A A' A'' R θ nG sd
    (fun _ => ⟨hP,m,hG⟩) (fun h => absurd h hq0.ne')
  obtain ⟨W,N₁,hw⟩ := nGridWeight_bound q β η lam hP.2.2.1 hP.2.2.2.2.1 nG m sd hG
  have hT := (ENNReal.ofReal_le_ofReal hTT).trans_lt hTst
  obtain ⟨ρ,hρ,h⟩ := tracking_probability_of_survivors hd hs0 hsd hp horb hq0 hP hG
    (hK.union hK') (lt_min hδ hδ') (abs_nonneg M) V W hT0 hT hb hΦ
  refine ⟨ρ,hρ,?_⟩
  rintro l κ γ hl hγ ⟨Csp,C,hC,hs⟩
  obtain ⟨e, he, he0, ha⟩ := approx_acceleration hd hs0 hsd hp hq0 hP hG hK hδ
    hT0 hTT hTst hb hΦ hζ Csp |M| V W
  apply h l κ γ Csp hl hγ e he C hC
  filter_upwards [hs, ha, eventually_ge_atTop N₀, eventually_ge_atTop N₁]
    with N hN haN hN₀ hN₁
  obtain ⟨Ψ, Y, S, acc, hΨ, hsurv, hS, hY, hsc, hlaw⟩ := hN
  have ht' (t) (ht : t ∈ Icc (0 : ℝ) T) : t ∈ Icc (0 : ℝ) Tst := ⟨ht.1, ht.2.trans hTT⟩
  have hh (t) (ht : t ∈ Icc (0 : ℝ) T) (i) := hB N hN₀ Ψ hΨ i t (ht' t ht)
  have hm (t) (ht : t ∈ Icc (0 : ℝ) T) (j) (y) : compDens μ Ψ j t y ≤ |M| :=
    ((hh t ht j).2 y).trans (le_abs_self _)
  have hV (t) (ht : t ∈ Icc (0 : ℝ) T) (j) (y) (hy : compDens μ Ψ j t y ≠ 0) :=
    ((hh t ht j).1 y hy).2
  have hW (j) := (hw N hN₁ j).2
  have hd' : 1 ≤ d := by omega
  have hsd' : s + 1 < d := by linarith
  refine ⟨Ψ, Y, S, acc, hsurv.mono subset_union_left (min_le_left _ _), hS, hY, hsc, hlaw,
    ?_, ?_, ?_, hm, ?_, ?_, hW, he0 N, haN Ψ hΨ ?_ hV hW Y S acc hsurv⟩
  · intro j p hp'
    have htr := (LemEstTransport.compFlow_transport hd' hs0 hsd' hb hζ hΨ j
      (ht' p.1 hp'.1) p.2).continuousWithinAt
    exact htr.mono (prod_mono (Icc_subset_Icc_right hTT) subset_rfl)
  · obtain ⟨_, _, hreg⟩ := hΨ.regular
    exact fun t ht j => (hreg j t (ht' t ht)).1.continuous.measurable
  · exact fun t ht j =>
      (LemEstFlowMP.compFlow_measurePreserving hd' hs0 hsd' hb hζ hΨ j t (ht' t ht)).2.2
  · exact fun t ht j y hy => (norm_snd_le y).trans (hV t ht j y hy)
  · intro t ht j y hy
    have hy' := ((hh t ht j).1 y hy).1
    exact ⟨Or.inr hy', fun k => (min_le_right _ _).trans ((hkr _ hy').2 k)⟩
  · intro t ht j y
    rw [abs_of_nonneg (show 0 ≤ compDens μ Ψ j t y from KineticRiesz.LaneA.bumpWith_nonneg hb _)]
    exact hm t ht j y

end KineticRiesz.Pro.Class
