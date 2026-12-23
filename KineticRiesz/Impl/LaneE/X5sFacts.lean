module

public import KineticRiesz.Impl.LaneE.X5cBoot
public import KineticRiesz.Impl.LaneE.X5b
public import KineticRiesz.Impl.LaneE.N6Shared

/-!
# th:main approximation chain, X5s.1b: the N6 facts for the approximants `μ_j`

Source l.9166-9173 and l.9400-9407. For `j` in the `ε = 1` set of `x5c_boot`, every smooth solution `f`
of `μ_j = u_j / ∫ u_j` on `[0,b]`, `0 < b ≤ T`, satisfies the three facts consumed by
`N6Top.n6_top_of_facts` (X5s.1a), with constants depending on `j` but not on `b` or `f`:
* (a) a support radius (rough flow `Φ` on the support ball of `μ_j`, plus the `ε = 1` closeness of
  `x5c_boot`),
* (b) `|ρ_t| ≤ R₀` (the density bound of `x5c_boot` and `X5b.marginal_eq`),
* (c) above Coulomb, `‖D E_t‖ ≤ Λ₀` (the unit-scale Lipschitz bound of `x5c_boot` and
  `X5b.rieszField_marginal_eq`).
H1 of `x5c_boot` (a Lipschitz field on `[0,b]` for the characteristic flow of a smooth solution) is the
staged `X5b.lip_force_of`; it is proved here, never assumed. The `(g, u)` hypotheses `hgu` are those of
`x5c_boot`, byte for byte.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5s

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
open KineticRiesz

variable {d : ℕ}

/-- A unit-scale Lipschitz bound bounds the derivative. -/
theorem norm_fderiv_le_of_unit {F : Pos d → Pos d} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (h : ∀ x x' : Pos d, ‖x - x'‖ ≤ 1 → ‖F x - F x'‖ ≤ Λ * ‖x - x'‖) (x : Pos d) :
    ‖fderiv ℝ F x‖ ≤ Λ := by
  refine norm_fderiv_le_of_lip' ℝ hΛ ?_
  filter_upwards [closedBall_mem_nhds x one_pos] with y hy
  exact h y x (by rwa [mem_closedBall, dist_eq_norm] at hy)

/-- The facts for one smooth compactly supported datum `μ` from the `ε = 1` conclusion of the bootstrap. -/
theorem facts_of_boot {s : ℝ} (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1) {μ : Phase d → ℝ}
    (hμ0 : ∀ z, 0 ≤ μ z) {Rs : ℝ} (hRs : ∀ z, Rs < ‖z‖ → μ z = 0)
    {f₀ : Phase d → ℝ} {T : ℝ} {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f₀ T Φ)
    {R₀ Λ₀ : ℝ≥0} {P₀ : ℝ}
    (hj : ∀ T' : ℝ, T' ≤ T →
      ∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s μ T' Φ' →
      (∃ L' : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T',
        LipschitzWith L' (rieszField s ((pushDensity μ Φ' t).map Prod.fst))) →
      (∀ t ∈ Icc (0 : ℝ) T', ∀ z, ‖Φ t z - Φ' t z‖ ≤ 1) ∧
      (∀ t ∈ Icc (0 : ℝ) T', ∀ z, ‖(Φ' t z).2 - z.2‖ ≤ P₀ + 1) ∧
      (∀ t ∈ Icc (0 : ℝ) T',
        (pushDensity μ Φ' t).map Prod.fst ≤ (R₀ : ℝ≥0∞) • volume ∧
        (pushDensity f₀ Φ' t).map Prod.fst ≤ (R₀ : ℝ≥0∞) • volume) ∧
      ((d : ℝ) - 2 < s → ∀ t ∈ Icc (0 : ℝ) T', ∀ x x' : Pos d, ‖x - x'‖ ≤ 1 →
        ‖rieszField s ((pushDensity μ Φ' t).map Prod.fst) x -
          rieszField s ((pushDensity μ Φ' t).map Prod.fst) x'‖ ≤ Λ₀ * ‖x - x'‖)) :
    HasCompactSupport μ ∧
    ∃ R Bρ L : ℝ, 0 ≤ R ∧ 0 ≤ Bρ ∧ ∀ b : ℝ, 0 < b → b ≤ T → ∀ f : ℝ → Phase d → ℝ,
      IsSmoothRieszSol s 1 μ 0 b f → ∀ t ∈ Icc (0 : ℝ) b,
        (∀ z, f t z ≠ 0 → ‖z‖ ≤ R) ∧ (∀ y, |spatialDensity (f t) y| ≤ Bρ) ∧
        ((d : ℝ) - 2 < s → ∀ x, ‖fderiv ℝ (rieszFieldSmooth s (f t)) x‖ ≤ L) := by
  have hsd1 : s + 1 < d := by linarith
  have hsr := X5b.lemRange_of hs0 hsd1
  have hw : ∀ w, μ w ≠ 0 → ‖w‖ ≤ Rs := fun w hne => by
    by_contra h
    exact hne (hRs w (not_le.1 h))
  have hμc : HasCompactSupport μ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Phase d) Rs) fun z hz => by
      rw [mem_closedBall, dist_zero_right, not_le] at hz
      exact hRs z hz
  obtain ⟨Rφ, hRφ⟩ := N6.charSol_bound hΦ Rs
  refine ⟨hμc, max (Rφ + 1) 0, R₀, Λ₀, le_max_right _ _, R₀.2, fun b hb hbT f hf t ht => ?_⟩
  have htT : t ∈ Icc (0 : ℝ) T := ⟨ht.1, ht.2.trans hbT⟩
  obtain ⟨Φ', hΦ'⟩ := X5b.exists_charFlow hsr hb hf
  have hΦ'b := X5b.isRieszCharSol_of_smooth hs0 hsd1 hμ0 hμc hb hf hΦ'
  obtain ⟨Rf, hRf⟩ := X5b.sol_nonneg_and_support hsr hμ0 hμc hb hf hΦ'
  obtain ⟨L', hL'⟩ := X5b.lip_force_of hs0 hsd1 hb hf hΦ' hRf
  obtain ⟨hcl, -, hden, hlip⟩ := hj b hbT Φ' hΦ'b ⟨L', hL'⟩
  obtain ⟨Y, Yi, -, -, hinv, hconst, hΦY⟩ := LaneH.charFlow_eq_flow hsr hb le_rfl hb.le hf hΦ'
  refine ⟨fun z hne => ?_, fun y => ?_, fun hgt x => ?_⟩
  · have hz : Y t (Yi t z) = z := (hinv t).2 z
    rw [← hz] at hne ⊢
    rw [hconst t ht] at hne
    rw [← hΦY t ht]
    have h1 := hRφ t htT (Yi t z) (hw _ hne)
    have h2 := hcl t ht (Yi t z)
    have h3 := norm_sub_norm_le (Φ' t (Yi t z)) (Φ t (Yi t z))
    rw [norm_sub_rev] at h3
    exact (by linarith : ‖Φ' t (Yi t z)‖ ≤ Rφ + 1).trans (le_max_left _ _)
  · obtain ⟨hρ, -, hρ0⟩ := X5b.rho_facts hf hRf ht
    have hm := X5b.marginal_eq hsr hb hf hΦ' (fun u hu => (hRf u hu).1) ht
    have hle := (hden t ht).1
    rw [hm] at hle
    rw [abs_of_nonneg (hρ0 y)]
    exact N6.le_of_withDensity_le hρ.continuous hle y
  · rw [← X5b.rieszField_marginal_eq hs0 hsd1 hb hf hΦ' hRf ht]
    exact norm_fderiv_le_of_unit Λ₀.2 (hlip hgt t ht) x

/-- X5s.1b: eventually in `j`, `μ_j` is smooth with compact support and satisfies the facts of
`N6Top.n6_top_of_facts` on every `[0,b]`, `0 < b ≤ T`, with constants independent of `b` and `f`. -/
theorem x5s_facts {q : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) {f₀ : Phase d → ℝ} (hf₀ : IsRotationAdmissible s q hq f₀)
    (g : Phase d → ℝ) (u : ℕ → Phase d → ℝ)
    (hgu :
      LowerSemicontinuous g ∧ g =ᵐ[volume] f₀ ∧ (∀ z, 0 ≤ g z) ∧
      (∀ α z, g (phaseRotation q hq α z) = g z) ∧
      (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤ ∧
      (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u j) ∧ HasCompactSupport (u j) ∧
        (∀ α z, u j (phaseRotation q hq α z) = u j z) ∧ (∀ z, 0 ≤ u j z) ∧ (∀ z, u j z ≤ g z)) ∧
      Tendsto (fun j => ∫ z, (1 + ‖z.2‖ ^ 2) * (f₀ z - u j z)) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ z, u j z) atTop (𝓝 1) ∧
      ((d : ℝ) - 2 < s →
        (∃ Lu : ℝ≥0∞, Lu < ⊤ ∧ ∀ᶠ j in atTop,
          (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν, ⨆ (_ : z ≠ z'),
            edist (u j z) (u j z') / edist z z') ≤ Lu) ∧
        (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν, ⨆ (_ : z ≠ z'),
          edist (g z) (g z') / edist z z') < ⊤))
    (T : ℝ) (Φ : ℝ → Phase d → Phase d) (hΦ : IsRieszCharSol s f₀ T Φ) :
    ∀ᶠ j in atTop, IsProbDensity (fun z => u j z / ∫ z, u j z) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => u j z / ∫ z, u j z) ∧
      HasCompactSupport (fun z => u j z / ∫ z, u j z) ∧
      ∃ R Bρ L : ℝ, 0 ≤ R ∧ 0 ≤ Bρ ∧ ∀ b : ℝ, 0 < b → b ≤ T → ∀ f : ℝ → Phase d → ℝ,
        IsSmoothRieszSol s 1 (fun z => u j z / ∫ z, u j z) 0 b f → ∀ t ∈ Icc (0 : ℝ) b,
          (∀ z, f t z ≠ 0 → ‖z‖ ≤ R) ∧ (∀ y, |spatialDensity (f t) y| ≤ Bρ) ∧
          ((d : ℝ) - 2 < s → ∀ x, ‖fderiv ℝ (rieszFieldSmooth s (f t)) x‖ ≤ L) := by
  obtain ⟨R₀, Λ₀, P₀, hboot⟩ := X5c.x5c_boot hd hs0 hs hq hf₀ g u hgu T Φ hΦ
  obtain ⟨-, hgf, -, -, -, hu, -, ha, -⟩ := hgu
  have hu' : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u j) ∧ HasCompactSupport (u j) :=
    fun j => ⟨(hu j).1, (hu j).2.1⟩
  have hmu := X5c.eventually_mu hf₀.1 hgf hu' (fun j => (hu j).2.2.2.1)
    (fun j => (hu j).2.2.2.2) ha
  filter_upwards [hboot 1 one_pos, hmu] with j hj hm
  obtain ⟨-, -, hprob, -, ⟨Rs, hRs⟩, -⟩ := hm
  obtain ⟨hμc, hfacts⟩ := facts_of_boot hs0 hs hprob.1 hRs hΦ hj
  exact ⟨hprob, (hu j).1.div_const _, hμc, hfacts⟩

end KineticRiesz.Impl.LaneE.X5s
