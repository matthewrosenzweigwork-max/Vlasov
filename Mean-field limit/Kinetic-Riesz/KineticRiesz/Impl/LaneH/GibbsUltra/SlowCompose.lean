module

public import KineticRiesz.Impl.LaneH.GibbsUltra.SlowStatements
public import KineticRiesz.Impl.LaneH.GibbsUltra.SchwartzDensity
public import KineticRiesz.Impl.LaneH.GibbsUltra.MeanAssembly
public import KineticRiesz.Impl.LaneH.GibbsUltra.Budget

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory Filter Topology InformationTheory KineticRiesz KineticRiesz.LaneH
open KineticRiesz.LaneG (densLaw)
open scoped ENNReal NNReal ContDiff

private theorem lawSeq_prob {d : ℕ} {Q : (N : ℕ) → Config d N → ℝ}
    (hQ : ∀ N, IsSmoothSymCompactLaw (Q N)) (N : ℕ) :
    IsProbabilityMeasure (lawSeq Q N) := by
  obtain ⟨hnn, hi, h1⟩ := (hQ N).2.2.1
  constructor
  rw [lawSeq, densLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnn), h1, ENNReal.ofReal_one]

private theorem eqGibbs_of_exact_marg {d : ℕ} {s : ℝ} (hs : 0 < s) (hsd : s < d)
    {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀) (hfc : Continuous f₀) (hcs : HasCompactSupport f₀)
    {Q : (N : ℕ) → Config d N → ℝ} (hQ : ∀ N, IsSmoothSymCompactLaw (Q N))
    (hi : InitCond f₀ (lawSeq Q)) (he : EnergyCond s f₀ (lawSeq Q))
    (hKL : ∀ᶠ N in atTop, klDiv (lawSeq Q N) (prodLaw f₀ N) ≠ ⊤) :
    ∀ B, EqGibbs s f₀ (lawSeq Q) B := by
  have : ∀ N, IsProbabilityMeasure (lawSeq Q N) := lawSeq_prob hQ
  obtain ⟨M, hM⟩ := spatialDensity_bounded hfc hcs
  exact eqGibbs_of_initCond hs hsd hf hfc.measurable hM
    (modEnergyWellDefined_of_bounded hs hsd hf hfc.measurable hM)
    (lawSeq Q) (fun N => (hQ N).2.2.2) hi he hKL

private theorem eqGibbs_of_entropy_marg {d : ℕ} {s : ℝ} (hs : 0 < s) (hsd : s < d)
    {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀) (hfc : Continuous f₀)
    (hB : ∃ M, ∀ x, spatialDensity f₀ x ≤ M)
    {Q : (N : ℕ) → Config d N → ℝ} (hQ : ∀ N, IsSmoothSymCompactLaw (Q N))
    (hi : InitEntropyCond f₀ (lawSeq Q)) (he : EnergyCond s f₀ (lawSeq Q))
    (hKL : ∀ᶠ N in atTop, klDiv (lawSeq Q N) (prodLaw f₀ N) ≠ ⊤) :
    ∀ B, EqGibbs s f₀ (lawSeq Q) B := by
  have : ∀ N, IsProbabilityMeasure (lawSeq Q N) := lawSeq_prob hQ
  obtain ⟨M,hM⟩ := hB
  exact eqGibbs_of_initEntropyCond hs hsd hf hfc.measurable hM
    (lawSeq Q) (fun N => (hQ N).2.2.2) hi he hKL

private theorem budget_finite {d : ℕ} {f₀ : Phase d → ℝ}
    {Q : (N : ℕ) → Config d N → ℝ} {b : ℕ → ℝ}
    (hKL : ∀ᶠ N in atTop, klDiv (lawSeq Q N) (prodLaw f₀ N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) :
    ∀ᶠ N in atTop, klDiv (lawSeq Q N) (prodLaw f₀ N) ≠ ⊤ :=
  hKL.mono fun _ h => ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

/-- Exact th:slow(1) yields its Gibbs clause using the identical selected laws. -/
theorem part1_of_slow {d : ℕ} {hd : 2 ≤ d} {s : ℝ} {hs : 0 < s} {hsd : s < d}
    {hcase : EqRange d s ∨ (3 ≤ d ∧ EqLifeRange d s)}
    (h : th_slow_part1_stmt d hd s hs hsd hcase) : pr_gibbs_slow_part1_stmt d hd s hs hsd hcase := by
  rcases h with ⟨f0,f,φ,hsm,hcs,hp,hsu,hφ,hφ01,hspace,H⟩
  refine ⟨f0,f,φ,hsm,hcs,hp,hsu,hφ,hφ01,hspace,?_⟩
  intro b hb
  rcases H b hb with ⟨Q,hQ,hi,he,hKL,hm,hgap⟩
  exact ⟨Q,hQ,hi,he,hKL,eqGibbs_of_exact_marg hs hsd hp hsm.continuous hcs hQ hi he
    (budget_finite hKL),hm,hgap⟩

/-- The two alternatives keep the original product laws or original Schwartz-based laws. -/
theorem part2_of_slow {d : ℕ} {hd : 2 ≤ d} {s : ℝ} {hs : 0 < s} {hsd : s < d}
    {hcase : ¬ (EqRange d s ∨ (3 ≤ d ∧ EqLifeRange d s))}
    (h : th_slow_part2_stmt d hd s hs hsd hcase) : pr_gibbs_slow_part2_stmt d hd s hs hsd hcase := by
  rcases h with h | h
  · refine Or.inl ?_
    rcases h with ⟨f0,f,φ,hsm,hcs,hp,hsu,hφ,hφ01,H⟩
    refine ⟨f0,f,φ,hsm,hcs,hp,hsu,hφ,hφ01,?_⟩
    intro b hb
    rcases H b hb with ⟨Q,hprod,hQ,hi,he,hKL,hm,hgap⟩
    exact ⟨Q,hprod,hQ,hi,he,hKL,eqGibbs_of_entropy_marg hs hsd hp hsm.continuous
      (spatialDensity_bounded hsm.continuous hcs) hQ hi he (budget_finite hKL),hm,hgap⟩
  · refine Or.inr ?_
    rcases h with ⟨f0,f,φ,hsm,hSch,hpos,hp,hsu,hφ,hφ01,hspace,H⟩
    have hR : ∃ M, ∀ x, spatialDensity f0 x ≤ M := by
      obtain ⟨F, rfl⟩ := hSch
      exact spatialDensity_bounded_of_schwartz F
    refine ⟨f0,f,φ,hsm,hSch,hpos,hp,hsu,hφ,hφ01,hspace,?_⟩
    intro b hb
    rcases H b hb with ⟨Q,hQ,hi,he,hKL,hm,hgap⟩
    exact ⟨Q,hQ,hi,he,hKL,eqGibbs_of_entropy_marg hs hsd hp hsm.continuous hR hQ hi he
      (budget_finite hKL),hm,hgap⟩

/-- Forget only branch-specific restrictions, preserving every field of the headline. -/
theorem slow_from_parts {d : ℕ} {hd : 2 ≤ d} {s : ℝ} {hs : 0 < s} {hsd : s < d}
    (h1 : ∀ hcase : EqRange d s ∨ (3 ≤ d ∧ EqLifeRange d s), pr_gibbs_slow_part1_stmt d hd s hs hsd hcase)
    (h2 : ∀ hcase : ¬ (EqRange d s ∨ (3 ≤ d ∧ EqLifeRange d s)), pr_gibbs_slow_part2_stmt d hd s hs hsd hcase) :
    pr_gibbs_slow_stmt d hd s hs hsd := by
  by_cases hc : EqRange d s ∨ (3 ≤ d ∧ EqLifeRange d s)
  · rcases h1 hc with ⟨f0,f,φ,hsm,_,hp,hsu,hφ,hφ01,_,H⟩
    refine ⟨f0,f,φ,hsm,hp,hsu,hφ,hφ01,?_⟩
    intro b hb
    rcases H b hb with ⟨Q,hQ,hi,he,hKL,hG,hm,hgap⟩
    exact ⟨Q,hQ,hi.2,he,hKL,hG,hm,hgap⟩
  · rcases h2 hc with h | h
    · rcases h with ⟨f0,f,φ,hsm,_,hp,hsu,hφ,hφ01,H⟩
      refine ⟨f0,f,φ,hsm,hp,hsu,hφ,hφ01,?_⟩
      intro b hb
      rcases H b hb with ⟨Q,_,hQ,hi,he,hKL,hG,hm,hgap⟩
      exact ⟨Q,hQ,hi,he,hKL,hG,hm,hgap⟩
    · rcases h with ⟨f0,f,φ,hsm,_,_,hp,hsu,hφ,hφ01,_,H⟩
      exact ⟨f0,f,φ,hsm,hp,hsu,hφ,hφ01,H⟩

theorem budget_of_slow {d : ℕ} {hd : 2 ≤ d} {s : ℝ} {hs : 0 < s} {hsd : s < d}
    (h : pr_gibbs_slow_stmt d hd s hs hsd) : pr_gibbs_slow_budget_stmt d hd s hs hsd := by
  rcases h with ⟨f0,f,φ,hsm,hp,hsu,hφ,hφ01,H⟩
  refine ⟨f0,f,φ,hsm,hp,hsu,hφ,hφ01,?_⟩
  intro B b hb
  rcases H (fun n => b n / 2) (half_budget_diverges hb) with ⟨Q,hQ,hi,he,hKL,hG,hm,hgap⟩
  exact ⟨Q,hQ,hi,he,(simultaneous_budget (hG B) hb hKL).1,(simultaneous_budget (hG B) hb hKL).2,hm,hgap⟩

theorem budget_part1_of_slow {d : ℕ} {hd : 2 ≤ d} {s : ℝ} {hs : 0 < s} {hsd : s < d}
    {hcase : EqRange d s ∨ (3 ≤ d ∧ EqLifeRange d s)}
    (h : pr_gibbs_slow_part1_stmt d hd s hs hsd hcase) : pr_gibbs_slow_budget_part1_stmt d hd s hs hsd hcase := by
  rcases h with ⟨f0,f,φ,hsm,hcs,hp,hsu,hφ,hφ01,hspace,H⟩
  refine ⟨f0,f,φ,hsm,hcs,hp,hsu,hφ,hφ01,hspace,?_⟩
  intro B b hb
  rcases H (fun n => b n / 2) (half_budget_diverges hb) with ⟨Q,hQ,hi,he,hKL,hG,hm,hgap⟩
  exact ⟨Q,hQ,hi,he,(simultaneous_budget (hG B) hb hKL).1,(simultaneous_budget (hG B) hb hKL).2,hm,hgap⟩

theorem budget_part2_of_slow {d : ℕ} {hd : 2 ≤ d} {s : ℝ} {hs : 0 < s} {hsd : s < d}
    {hcase : ¬ (EqRange d s ∨ (3 ≤ d ∧ EqLifeRange d s))}
    (h : pr_gibbs_slow_part2_stmt d hd s hs hsd hcase) : pr_gibbs_slow_budget_part2_stmt d hd s hs hsd hcase := by
  rcases h with h | h
  · refine Or.inl ?_
    rcases h with ⟨f0,f,φ,hsm,hcs,hp,hsu,hφ,hφ01,H⟩
    refine ⟨f0,f,φ,hsm,hcs,hp,hsu,hφ,hφ01,?_⟩
    intro B b hb
    rcases H (fun n => b n / 2) (half_budget_diverges hb) with ⟨Q,hprod,hQ,hi,he,hKL,hG,hm,hgap⟩
    exact ⟨Q,hprod,hQ,hi,he,(simultaneous_budget (hG B) hb hKL).1,(simultaneous_budget (hG B) hb hKL).2,hm,hgap⟩
  · refine Or.inr ?_
    rcases h with ⟨f0,f,φ,hsm,hSch,hpos,hp,hsu,hφ,hφ01,hspace,H⟩
    refine ⟨f0,f,φ,hsm,hSch,hpos,hp,hsu,hφ,hφ01,hspace,?_⟩
    intro B b hb
    rcases H (fun n => b n / 2) (half_budget_diverges hb) with ⟨Q,hQ,hi,he,hKL,hG,hm,hgap⟩
    exact ⟨Q,hQ,hi,he,(simultaneous_budget (hG B) hb hKL).1,(simultaneous_budget (hG B) hb hKL).2,hm,hgap⟩

end KineticRiesz.Impl.LaneH.GibbsUltra
