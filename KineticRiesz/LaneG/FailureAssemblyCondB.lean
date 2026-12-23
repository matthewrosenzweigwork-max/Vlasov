module

public import KineticRiesz.LaneG.FailureAssemblyCondA
public import KineticRiesz.LaneG.FailureAssemblyLim
public import KineticRiesz.LaneG.FailureDiag

/-!
# th:failure, F20-main (CondB-2): limits of the witness laws

Each lemma takes a family of laws `μ N` (later `densLaw (Q N)`) that equals the product law
`f₀^{⊗N}` off a set of "good" `N`, and, for good `N`, is within `δ_N` of the restored rescaled law
`R = restoreQ h1 f₀ ((1-γ_N)•D♯P₀) γ_N` of a sampled law `P₀` (energy, C9 test, marginal KL, full
KL), where `P₀` satisfies the sub-chain bounds at level `γ_N`. With `γ_N, δ_N → 0` this gives:
* `energy_limit` (eq:energy), `marg_limit` (eq:init, KL part), `c9_limit` (C9),
* `jplus_limit` (C11, `s > 0`), `jzero_limit` (C12, `s = 0`).

Proof-internal helpers for th:failure (F20-main); unconditional.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneG.Scaling
  KineticRiesz.LaneF
open scoped ENNReal NNReal

variable {d : ℕ}

/-! ### ENNReal algebra -/

theorem ofReal_energy_alg {γ A B z δ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hz : 0 ≤ z) (hδ : 0 ≤ δ) :
    ENNReal.ofReal (1 - γ) * (ENNReal.ofReal A * ENNReal.ofReal γ +
        (ENNReal.ofReal B * ENNReal.ofReal γ + ENNReal.ofReal z)) + ENNReal.ofReal δ =
      ENNReal.ofReal ((1 - γ) * (A * γ + (B * γ + z)) + δ) := by
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_add (by positivity) hz,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add (mul_nonneg (by linarith) (by positivity)) hδ]

theorem ofReal_marg_alg {γ k δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hk : 0 ≤ k) (hδ : 0 ≤ δ) :
    ENNReal.ofReal (1 - γ) * ENNReal.ofReal γ + ENNReal.ofReal (k * γ * Real.log (1 / γ)) +
        ENNReal.ofReal δ =
      ENNReal.ofReal ((1 - γ) * γ + k * (γ * Real.log (1 / γ)) + δ) := by
  have hl := mul_log_one_div_nonneg hγ0 hγ1
  rw [← ENNReal.ofReal_mul (by linarith), mul_assoc,
    ← ENNReal.ofReal_add (mul_nonneg (by linarith) hγ0.le) (mul_nonneg hk hl),
    ← ENNReal.ofReal_add (by nlinarith [mul_nonneg hk hl]) hδ]

theorem ofReal_c9_alg {γ x δ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hx : 0 ≤ x) (hδ : 0 ≤ δ) :
    ENNReal.ofReal (1 - γ) * ENNReal.ofReal x + ENNReal.ofReal γ + ENNReal.ofReal δ =
      ENNReal.ofReal ((1 - γ) * x + γ + δ) := by
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (mul_nonneg (by linarith) hx) hγ0,
    ← ENNReal.ofReal_add (by nlinarith) hδ]

theorem ae_noCollision_of_null {N : ℕ} {P₀ : Measure (Config d N)}
    (h : P₀ {Z | ¬ NoCollision Z} = 0) : ∀ᵐ Z ∂P₀, NoCollision Z := by
  rw [ae_iff]; simpa using h

/-! ### eq:energy -/

theorem energy_limit {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {fc : Phase d → ℝ} (hfc : IsCcProbDensity fc) {lam a : ℝ} (ha : 0 < a)
    (hrel : lam * 1 ^ 2 * a ^ (s + 2) = 1) {μ : (N : ℕ) → Measure (Config d N)} {good : ℕ → Prop}
    {γN δN : ℕ → ℝ} (hγ : Tendsto γN atTop (𝓝 0)) (hγ0 : ∀ N, 0 < γN N) (hγ1 : ∀ N, γN N < 1)
    (hδ : Tendsto δN atTop (𝓝 0)) (hδ0 : ∀ N, 0 ≤ δN N)
    (hbad : ∀ N, ¬ good N → μ N = prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N)
    (hgood : ∀ N, good N → ∃ (h1 : 1 ≤ N) (P₀ : Measure (Config d N)) (_ : IsProbabilityMeasure P₀),
      P₀ {Z | ¬ NoCollision Z} = 0 ∧
      (ENNReal.ofReal (1 - γN N) • P₀).map (fun Z => Z ⟨0, h1⟩) ≤ densMeas fc ∧
      ∫⁻ Z, ENNReal.ofReal |(2 * (N : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 - (kineticPart fc).toReal / 2|
        ∂P₀ ≤ ENNReal.ofReal (γN N) ∧
      ∫⁻ Z, ENNReal.ofReal |((N : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
            rieszPotential s ((Z p.1).1 - (Z p.2).1) -
          ((interactionPos s fc).toReal - (interactionNeg s fc).toReal) / 2| ∂P₀ ≤
        ENNReal.ofReal (γN N) ∧
      ∫⁻ Z, ENNReal.ofReal
          |particleEnergy s Z - vlasovEnergy s (pushDens (phaseScale d ha.ne' ha.ne') fc)| ∂(μ N) ≤
        ∫⁻ Z, ENNReal.ofReal
            |particleEnergy s Z - vlasovEnergy s (pushDens (phaseScale d ha.ne' ha.ne') fc)|
          ∂(restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
            (ENNReal.ofReal (1 - γN N) • P₀.map (scaleMap a a)) (γN N)) +
          ENNReal.ofReal (δN N)) :
    Tendsto (fun N => ∫⁻ Z, ENNReal.ofReal
      |particleEnergy s Z - vlasovEnergy s (pushDens (phaseScale d ha.ne' ha.ne') fc)| ∂(μ N))
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨γ₀, hγ₀, hpipe⟩ := energy_pipeline hs hfc ha hrel hε2
  have hf₀ := isCcProbDensity_f₀ ha hfc
  have hf₀c : Continuous (pushDens (phaseScale d ha.ne' ha.ne') fc) := hf₀.1.continuous
  obtain ⟨Mρ, hMρ, hρ⟩ := spatialDensityL_bdd_of_cc hf₀c hf₀.2.1
  have hprod := (tendsto_energy_prodLaw hs (isProbDensity_of_isCcProbDensity hf₀)
    hf₀c.measurable hMρ (ae_of_all _ hρ) (kineticPart_ne_top_of_cc hf₀c hf₀.2.1)
    (logMoment_ne_top_of_cc hf₀c hf₀.2.1 hf₀.2.2.1)).2
  have hb := ENNReal.tendsto_ofReal (tendsto_energy_bound hγ hδ (a ^ 2) (a ^ 2 * |lam|)
    |Real.log a|)
  rw [ENNReal.ofReal_zero] at hb
  filter_upwards [hγ (Iio_mem_nhds hγ₀), ENNReal.tendsto_nhds_zero.1 hb (ε / 2) hε2,
    ENNReal.tendsto_nhds_zero.1 hprod ε hε] with N h1N h2N h3N
  by_cases hg : good N
  · obtain ⟨h1, P₀, hP, hcoll, hdom, hX, hY, hq⟩ := hgood N hg
    have hnc : ∀ᵐ Z ∂P₀, s = 0 → NoCollision Z := by
      filter_upwards [ae_noCollision_of_null hcoll] with Z hZ _ using hZ
    have hR := hpipe (γN N) (hγ0 N) h1N (hγ1 N) N h1 P₀ hnc hdom
    refine hq.trans ((add_le_add_left (hR.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hX zero_le)
        (add_le_add_left (mul_le_mul_of_nonneg_left hY zero_le) _)) zero_le) _)) _).trans ?_)
    rw [add_right_comm, ofReal_energy_alg (hγ0 N).le (hγ1 N).le (sq_nonneg a)
      (mul_nonneg (sq_nonneg a) (abs_nonneg lam))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hδ0 N)]
    calc _ ≤ ε / 2 + ε / 2 := add_le_add_left h2N _
      _ = ε := ENNReal.add_halves ε
  · rw [hbad N hg]; exact h3N

/-! ### eq:init (KL of marginals) -/

theorem marg_limit {fc : Phase d → ℝ} (hfc : IsCcProbDensity fc) {a : ℝ} (ha : 0 < a)
    {μ : (N : ℕ) → Measure (Config d N)} {good : ℕ → Prop} {γN δN : ℕ → ℝ} {KN : ℕ → ℕ}
    (hKN : Tendsto KN atTop atTop) (hγ : Tendsto γN atTop (𝓝 0)) (hγ0 : ∀ N, 0 < γN N)
    (hγ1 : ∀ N, γN N < 1) (hδ : Tendsto δN atTop (𝓝 0)) (hδ0 : ∀ N, 0 ≤ δN N)
    (hbad : ∀ N, ¬ good N → μ N = prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N)
    (hgood : ∀ N, good N → ∃ (h1 : 1 ≤ N) (P₀ : Measure (Config d N)) (_ : IsProbabilityMeasure P₀),
      (ENNReal.ofReal (1 - γN N) • P₀).map (fun Z => Z ⟨0, h1⟩) ≤ densMeas fc ∧
      (∀ k (hk : k ≤ N), 1 ≤ k → k ≤ KN N →
        InformationTheory.klDiv (margLE k hk P₀) (prodLaw fc k) ≤ ENNReal.ofReal (γN N)) ∧
      ∀ k n (e : k + n = N),
        InformationTheory.klDiv (marg k n (e ▸ μ N))
            (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k) ≤
          InformationTheory.klDiv (marg k n (e ▸ restoreQ h1
              (pushDens (phaseScale d ha.ne' ha.ne') fc)
              (ENNReal.ofReal (1 - γN N) • P₀.map (scaleMap a a)) (γN N)))
            (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k) + ENNReal.ofReal (δN N))
    (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n => InformationTheory.klDiv (marg k n (μ (k + n)))
      (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hb := ENNReal.tendsto_ofReal (tendsto_marg_bound hγ hδ (k : ℝ))
  rw [ENNReal.ofReal_zero] at hb
  have evN : ∀ᶠ N in atTop, ENNReal.ofReal ((1 - γN N) * γN N +
      (k : ℝ) * (γN N * Real.log (1 / γN N)) + δN N) ≤ ε ∧ k ≤ KN N :=
    (ENNReal.tendsto_nhds_zero.1 hb ε hε).and (hKN.eventually_ge_atTop k)
  filter_upwards [eventually_add_of_eventually (k := k) evN] with n ⟨hbn, hkK⟩
  by_cases hg : good (k + n)
  · obtain ⟨h1, P₀, hP, hdom, hK, hq⟩ := hgood _ hg
    have hKP := hK k (Nat.le_add_right k n) hk hkK
    have hch := (kl_marg_chain ha hfc h1 P₀ (hγ0 _) (hγ1 _) hdom k n rfl (Nat.le_add_right k n)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKP)).1
    refine ((hq k n rfl).trans (add_le_add_left (hch.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left hKP zero_le) _)) _)).trans ?_
    rw [ofReal_marg_alg (hγ0 _) (hγ1 _).le (Nat.cast_nonneg k) (hδ0 _)]
    exact hbn
  · rw [hbad _ hg, klDiv_marg_prodLaw (isProbDensity_of_isCcProbDensity (isCcProbDensity_f₀ ha hfc))]
    exact zero_le

/-! ### C9 -/

theorem c9_limit {s : ℝ} (hs0 : 0 ≤ s) {lam a : ℝ} (ha : 0 < a) (hrel : lam * 1 ^ 2 * a ^ (s + 2) = 1)
    {φ₀ : Pos d → ℝ} (hφc : Continuous φ₀) (hφb : ∀ x, 0 ≤ φ₀ x ∧ φ₀ x ≤ 1)
    {f₀ : Phase d → ℝ} {m : ℕ} (hm : 0 < m)
    {μ : (N : ℕ) → Measure (Config d N)} {good : ℕ → Prop} {γN δN : ℕ → ℝ}
    (hγ : Tendsto γN atTop (𝓝 0)) (hγ0 : ∀ N, 0 < γN N) (hγ1 : ∀ N, γN N < 1)
    (hδ : Tendsto δN atTop (𝓝 0)) (hδ0 : ∀ N, 0 ≤ δN N)
    (hcoll : ∀ N, μ N {Z | ¬ NoCollision Z} = 0)
    (hev : ∀ᶠ n in atTop, good (m * (n + 1)))
    (hgood : ∀ N, good N → ∃ (h1 : 1 ≤ N) (P₀ : Measure (Config d N)) (_ : IsProbabilityMeasure P₀),
      P₀ {Z | ¬ NoCollision Z} = 0 ∧
      (∀ᵐ Z ∂P₀, SurvivesUniquelyOn (odeField s lam) 1 Z) ∧
      AEMeasurable (fun Z => particlePath (odeField s lam) 1 Z timeOne) P₀ ∧
      ∫ Z, φ₀ ((particlePath (odeField s lam) 1 Z timeOne) ⟨0, h1⟩).1 ∂P₀ ≤ 1 / 2 + γN N ∧
      IsProbabilityMeasure (restoreQ h1 f₀ (ENNReal.ofReal (1 - γN N) • P₀.map (scaleMap a a))
        (γN N)) ∧
      ∫⁻ Z, ENNReal.ofReal (c9Test s (fun x => φ₀ (a⁻¹ • x)) ⟨0, h1⟩ Z) ∂(μ N) ≤
        ∫⁻ Z, ENNReal.ofReal (c9Test s (fun x => φ₀ (a⁻¹ • x)) ⟨0, h1⟩ Z)
          ∂(restoreQ h1 f₀ (ENNReal.ofReal (1 - γN N) • P₀.map (scaleMap a a)) (γN N)) +
          ENNReal.ofReal (δN N)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      expectFirstAtOne s (fun x => φ₀ (a⁻¹ • x)) (μ (m * (n + 1) - 1 + 1)) ≤ 1 / 2 + ε := by
  intro ε hε
  have hb := tendsto_c9_bound hγ hδ
  have evN : ∀ᶠ N in atTop, (1 - γN N) * (1 / 2 + γN N) + γN N + δN N < 1 / 2 + ε :=
    hb (Iio_mem_nhds (by linarith))
  have hmt : Tendsto (fun n : ℕ => m * (n + 1)) atTop atTop :=
    (tendsto_add_atTop_nat 1).const_mul_atTop' hm
  have hφc' : Continuous fun x : Pos d => φ₀ (a⁻¹ • x) := hφc.comp (continuous_const_smul _)
  have hφb' : ∀ x : Pos d, 0 ≤ φ₀ (a⁻¹ • x) ∧ φ₀ (a⁻¹ • x) ≤ 1 := fun x => hφb _
  filter_upwards [hev, hmt.eventually evN] with n hg hbn
  obtain ⟨h1, P₀, hP, hcollP, hsurv, hmeas, hT, hRp, hq⟩ := hgood _ hg
  have hch := c9_chain hs0 ha hrel h1 P₀ hcollP hsurv hmeas hφc hφb (hγ1 _) hRp
  have hL : ∫⁻ Z, ENNReal.ofReal (c9Test s (fun x => φ₀ (a⁻¹ • x)) ⟨0, h1⟩ Z) ∂(μ (m * (n + 1))) ≤
      ENNReal.ofReal ((1 - γN (m * (n + 1))) * (1 / 2 + γN (m * (n + 1))) + γN (m * (n + 1)) +
        δN (m * (n + 1))) := by
    refine (hq.trans (add_le_add_left (hch.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hT) zero_le) _)) _)).trans (le_of_eq ?_)
    exact ofReal_c9_alg (hγ0 _).le (hγ1 _).le (by linarith [hγ0 (m * (n + 1))]) (hδ0 _)
  have e1 : expectFirstAtOne s (fun x => φ₀ (a⁻¹ • x)) (μ (m * (n + 1) - 1 + 1)) =
      ∫ Z, c9Test s (fun x => φ₀ (a⁻¹ • x)) ⟨0, h1⟩ Z ∂(μ (m * (n + 1))) :=
    (expectFirstAtOne_index s _ μ (c9_index hm n)).trans
      (integral_c9Test (s := s) (fun x => φ₀ (a⁻¹ • x)) (⟨0, h1⟩ : Fin (m * (n + 1)))
        (hcoll (m * (n + 1))))
  rw [e1, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun Z => (c9Test_mem hφb' _ Z).1)
    (measurable_c9Test hs0 hφc' _).aestronglyMeasurable]
  have hnn : 0 ≤ (1 - γN (m * (n + 1))) * (1 / 2 + γN (m * (n + 1))) + γN (m * (n + 1)) +
      δN (m * (n + 1)) := by
    have := hγ0 (m * (n + 1)); have := hγ1 (m * (n + 1)); have := hδ0 (m * (n + 1))
    nlinarith
  exact (ENNReal.toReal_le_of_le_ofReal hnn hL).trans hbn.le

end KineticRiesz.Impl.LaneG.Failure
