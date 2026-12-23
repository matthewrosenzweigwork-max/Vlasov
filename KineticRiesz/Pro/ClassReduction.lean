module
public import KineticRiesz.Pro.ClassEvents
public import KineticRiesz.Frozen.Shared.prodLaw

/-! From a stopped-law bound for the representative system to uniform
comparison of the labelled paths in probability. The rates are chosen
before the stopping exponent and before the likelihood loss. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneF

variable {d q n N : ℕ} {hq : 2 * q ≤ d} {s c T : ℝ}
variable {μ h : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
variable {nG m : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
variable {β η lam A A' A'' R θ : ℝ}

theorem tracking_probability_of_survivors (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4) (hq0 : 0 < q)
    (hP : PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ)
    (hG : IsGridFamily q β η lam nG m sd)
    {K : Set (Pos d)} (hK : IsCompact K) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (V W : ℝ) (hT0 : 0 < T) (hT : ENNReal.ofReal T < rieszTMax s μ)
    (hb : BumpWith q hq c h μ) (hΦ : IsRieszCharSol s μ T Φ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (l κ γ Csp : ℝ), κ + 3 * l < ρ → κ < γ →
    ∀ (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) →
    ∀ C : ℝ≥0∞, C ≠ ⊤ →
    (∀ᶠ N in atTop, ∃ (Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d)
        (Y : ℝ → Config d (nG N) → Config d (nG N)) (S : Set (Config d (nG N)))
        (acc : ℝ → Config d (nG N) → Fin (nG N) → Pos d),
      survivors s hq lam A A' A'' K δ T Csp N (m N) (sd N) Y S acc ∧ MeasurableSet S ∧
      Measurable (fun p : Config d (nG N) × ℝ => Y p.2 p.1) ∧
      prodLaw μ (nG N) Sᶜ ≤ (nG N : ℝ≥0∞) ^ (-γ) * C ∧
      (∀ t ∈ Icc (0 : ℝ) T, ((prodLaw μ (nG N)).restrict S).map (Y t) ≤
        (nG N : ℝ≥0∞) ^ (3 * l) • Measure.pi (fun j => densMeas (compDens μ Ψ j t))) ∧
      (∀ j, ContinuousOn (fun p : ℝ × Phase d => h (Ψ j p.1 0 p.2)) (Icc (0 : ℝ) T ×ˢ univ)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ j, Measurable (compDens μ Ψ j t)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ j, IsProbabilityMeasure (densMeas (compDens μ Ψ j t))) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ j y, compDens μ Ψ j t y ≤ M) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ j y, compDens μ Ψ j t y ≠ 0 → ‖y.2‖ ≤ V) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ j y, compDens μ Ψ j t y ≠ 0 →
        y.1 ∈ K ∧ ∀ k, δ ≤ planeRadius q hq k y.1) ∧
      (∀ j, (nG N : ℝ) * gridWeight N (sd N) j ≤ W) ∧ 0 ≤ e N ∧
      (∀ x ∈ S, ∀ i, ∀ t ∈ Icc (0 : ℝ) T,
        ‖acc t x i - rieszField s ((pushDensity μ Φ t).map Prod.fst) (Y t x i).1‖ ≤
          e N + ‖fluct s hq N (sd N) μ Ψ t i (Y t x i) (Y t x)‖)) →
    ∀ (P : (N : ℕ) → Measure (DataSp d q (nG N) (sd N))),
    AdmData hq θ nG sd P → LikeCond μ κ nG sd P →
    ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N => arrayLaw hq N (P N)
      {Z | ε ≤ (N : ℝ≥0∞)⁻¹ * ∑ i, ⨆ t : Icc (0 : ℝ) T,
        edist (particlePath (odeField s 1) T Z t i) (Φ t (Z i))}) atTop (𝓝 0) := by
  obtain ⟨γ₁, hγ₁, C₁, D, hC₁, hD, h₁⟩ := tc15 hd hs0 hsd hp horb hb hT0.le hT hΦ hK hδ hM V W
  obtain ⟨Rr, hRr0, hRr⟩ := exists_radius_bound q hq hK
  obtain ⟨γ₂, hγ₂, C₂, hC₂, h₂⟩ := tc16 hq hp horb hP hRr0 hM V T hT0.le
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, ?_⟩
  intro l κ γ Csp hsmall hγ e he C hC hsurv P ha hlike
  refine tracking_probability_of_reps hd hs0 hsd hp horb hq0 hP hG hK hδ hT0 hT hb hΦ ha hlike
    (Csp := Csp) ?_
  intro ε hε
  obtain ⟨τ, hτ, hτ', hgap⟩ := threshold hε hD he T
  obtain ⟨hsmall₁, hsmall₂⟩ := lt_min_iff.mp hsmall
  have hn := ThClassFbGrowth.tendsto_nG hG hP.1 hP.2.2.2.1
  have hlim₁ := scaled_bound_small hn (κ := κ) (u := 3 * l - γ₁)
    (by linarith) hC₁ (ENNReal.ofReal_ne_top (r := T)) hτ
  have hlim₂ := scaled_bound_small hn (κ := κ) (u := 3 * l - γ₂)
    (by linarith) hC₂ ENNReal.one_ne_top one_ne_zero
  have hlim₀ := scaled_bound_small hn (κ := κ) (u := -γ)
    (by linarith) hC ENNReal.one_ne_top one_ne_zero
  have hlim := hlim₀.add (hlim₁.add hlim₂)
  simp only [zero_add, one_mul, div_one] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  obtain ⟨_, hg⟩ := hG.2
  filter_upwards [hsurv, hgap, hn.eventually (eventually_gt_atTop 0), hg] with N hN hgN hnN hgrid
  have hn' : 0 < nG N := by exact_mod_cast (show 0 < (nG N : ℝ) from hnN)
  obtain ⟨Ψ, Y, S, acc, hs, hS, hY, hsc, hlaw, hΨ, hm, hp', hfm, hfV, hfK, hW, he', hacc⟩ := hN
  have hsum := bad_le_three hs hn' hT0.le (prodLaw μ (nG N)) Φ ε R
  obtain ⟨_, _, _, _, _, _, hx⟩ := hs
  let : IsProbabilityMeasure (densMeas μ) := ⟨by
    rw [densMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hb.2.2.2.2.2.2⟩
  let : IsProbabilityMeasure (prodLaw μ (nG N)) := by unfold prodLaw; infer_instance
  have hclose := h₁ l (nG N) N (sd N) Ψ (prodLaw μ (nG N)) Y S acc (e N) τ ε hn'
    hgrid.2.1 he' hτ hτ' hgN hΨ hY hm hp' hfm hfV hfK hW hlaw (fun x h => (hx x h).2.1) hacc
  have hLam := h₂ l (nG N) (fun t j => compDens μ Ψ j t) (prodLaw μ (nG N)) Y S hn' hS hY hm hp'
    hfm hfV (fun t ht j y hy => hRr _ (hfK t ht j y hy).1) hlaw (fun x h => (hx x h).2.2.2.2.1)
  have hup := hsum.trans (add_le_add hsc (add_le_add hclose hLam))
  exact (mul_le_mul_right hup ((nG N : ℝ≥0∞) ^ κ)).trans_eq (by rw [mul_add, mul_add])

end KineticRiesz.Pro.Class
