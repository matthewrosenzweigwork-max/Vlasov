module
public import KineticRiesz.Pro.ThMainSelect
public import KineticRiesz.Frozen.LaneH.IsSmoothSymCompactLaw
public import KineticRiesz.Frozen.LaneH.InitEntropyCond
public import KineticRiesz.Frozen.LaneH.LawSeq
public import KineticRiesz.Frozen.LaneH.PhaseAtOne
public import KineticRiesz.Frozen.Shared.EnergyCond

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneH.SlowUltra

open Set MeasureTheory Topology Filter InformationTheory KineticRiesz.LaneH
open scoped ENNReal NNReal

variable {d : ℕ}

@[expose] def Families (d : ℕ) := (j N : ℕ) → Config d N → ℝ
@[expose] noncomputable def fLaw (Q : Families d) (j N : ℕ) : Measure (Config d N) := lawSeq (Q j) N

/-- At column j and population N, test the first j + 1 fixed marginals with their own exact indexing. -/
@[expose] def entropyErrors (f₀ : Phase d → ℝ) (Q : Families d) (j N : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ k, 1 ≤ k → k ≤ j + 1 → ∀ n, k+n = N →
    klDiv (marg k n (fLaw Q j (k+n))) (prodLaw f₀ k) ≤ ε

/-- A single sequence of absolute errors, with fixed-size paths made explicit. -/
@[expose] def ApproxSchedule (d : ℕ) (s : ℝ) (f₀ : Phase d → ℝ) (Q : Families d)
    (more : ℕ → ℕ → Prop) : Prop :=
  (∀ j N, IsSmoothSymCompactLaw (Q j N)) ∧
  (∀ j N, fLaw Q j N {Z | ¬ NoCollision Z} = 0) ∧
  (∀ j N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (fLaw Q j N)) ∧
  (∀ j, ∃ C : ℝ, ∀ᶠ N in atTop, klDiv (fLaw Q j N) (prodLaw f₀ N) ≤ ENNReal.ofReal ((N : ℝ) * C)) ∧
  (∀ j, ∀ᶠ N in atTop, entropyErrors f₀ Q j N (1 / (((j : ℕ) + 1 : ℕ) : ℝ≥0∞))) ∧
  (∀ j, ∀ᶠ N in atTop, ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f₀| ∂(fLaw Q j N)
      ≤ 1 / (((j : ℕ) + 1 : ℕ) : ℝ≥0∞)) ∧
  (∀ j, ∀ᶠ N in atTop, more j N)

theorem error_rate_tendsto_zero :
    Tendsto (fun j : ℕ => (1 : ℝ≥0∞) / (((j : ℕ) + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) at h
  simpa only [one_div] using h

/-- Diagonal selection for any divergent entropy budget. The family and all estimates
are fixed before the budget; only the column selected at each population depends on it. -/
theorem choose_budget_diagonal {s : ℝ} {f₀ : Phase d → ℝ} {Q : Families d}
    {more : ℕ → ℕ → Prop} (h : ApproxSchedule d s f₀ Q more)
    (hfin : VlasovEnergyFinite s f₀) {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      (∀ N, IsSmoothSymCompactLaw (Q (m N) N)) ∧
      InitEntropyCond f₀ (fun N => fLaw Q (m N) N) ∧ EnergyCond s f₀ (fun N => fLaw Q (m N) N) ∧
      (∀ᶠ N in atTop, klDiv (fLaw Q (m N) N) (prodLaw f₀ N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
      (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (fLaw Q (m N) N)) ∧
      ∀ᶠ N in atTop, more (m N) N := by
  obtain ⟨hsm,hcol,hmeas,hC,hkl,hen,hW⟩ := h
  let rate := fun j : ℕ => (1 : ℝ≥0∞) / (((j : ℕ)+1 : ℕ) : ℝ≥0∞)
  have hAll : ∀ j : ℕ, ∀ᶠ N in atTop,
      entropyErrors f₀ Q j N (rate j) ∧
      (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f₀| ∂(fLaw Q j N)) ≤ rate j ∧
      klDiv (fLaw Q j N) (prodLaw f₀ N) ≤ ENNReal.ofReal ((N : ℝ)*b N) ∧ more j N := by
    intro j
    obtain ⟨C,hCJ⟩ := hC j
    filter_upwards [hkl j, hen j, hW j, hCJ, hb.eventually (eventually_ge_atTop C)] with N h1 h2 h3 h4 h5
    exact ⟨h1,h2,h4.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg N))),h3⟩
  obtain ⟨m,hm,hsel⟩ := KineticRiesz.Pro.ThMain.select hAll
  have hrate : Tendsto (fun N => rate (m N)) atTop (𝓝 0) := error_rate_tendsto_zero.comp hm
  refine ⟨m,hm,fun N => hsm _ N,?_,⟨hfin,fun N => hcol _ N,?_⟩,
    hsel.mono (fun N hN => hN.2.2.1),fun N => hmeas _ N,hsel.mono (fun N hN => hN.2.2.2)⟩
  · intro k hk
    have hsize : Tendsto (fun n : ℕ => k+n) atTop atTop := by
      simpa only [Nat.add_comm] using tendsto_add_atTop_nat k
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hrate.comp hsize) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hsize.eventually hsel, (hm.comp hsize).eventually (eventually_ge_atTop k)]
      with n hn hkn
    exact hn.1 k hk (hkn.trans (Nat.le_succ _)) n rfl
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate
      (Eventually.of_forall fun _ => zero_le) (hsel.mono fun N hN => hN.2.1)

end KineticRiesz.Impl.LaneH.SlowUltra
