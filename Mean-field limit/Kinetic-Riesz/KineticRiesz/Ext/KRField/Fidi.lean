module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Analysis.LocallyConvex.PointwiseConvergence
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.MeasureTheory.Function.Holder

public import KineticRiesz.Frozen.LaneE.Hq
public import KineticRiesz.Frozen.LaneE.Pairing

/-! Adapted from LaneE/Fidi.lean c9385129. Use frozen objects and separate namespace. -/
set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory BesselPotentialSpace Set SchwartzMap
open scoped ENNReal NNReal

namespace KineticRiesz.Pro.Fluct

theorem measure_eq_of_finiteDim_laws {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] (ℓ : ℕ → E → ℝ) (hℓ : ∀ n, Continuous (ℓ n))
    (hsep : ∀ x y, (∀ n, ℓ n x = ℓ n y) → x = y)
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, μ.map (fun x (i : Fin n) => ℓ i x) = ν.map (fun x (i : Fin n) => ℓ i x)) :
    μ = ν := by
  set Φ : E → ℕ → ℝ := fun x n => ℓ n x with hΦ_def
  have hΦc : Continuous Φ := continuous_pi hℓ
  have hΦ : MeasurableEmbedding Φ :=
    hΦc.measurableEmbedding fun x y hxy => hsep x y fun n => congrFun hxy n
  have hpre : ∀ n, Continuous fun x (i : Fin n) => ℓ i x := fun n => continuous_pi fun i => hℓ i
  have key : ∀ I : Finset ℕ, (μ.map Φ).map I.restrict = (ν.map Φ).map I.restrict := by
    intro I
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i ∈ I, i < n :=
      ⟨I.sup id + 1, fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
    let π : (Fin n → ℝ) → (I → ℝ) := fun y i => y ⟨i, hn i i.2⟩
    have hπ : Continuous π := continuous_pi fun i => continuous_apply _
    have hfac : I.restrict ∘ Φ = π ∘ fun x (i : Fin n) => ℓ i x := by
      funext x i
      rfl
    have hr : Measurable (I.restrict : (ℕ → ℝ) → (I → ℝ)) := Finset.measurable_restrict I
    rw [Measure.map_map hr hΦc.measurable, Measure.map_map hr hΦc.measurable, hfac,
      ← Measure.map_map hπ.measurable (hpre n).measurable,
      ← Measure.map_map hπ.measurable (hpre n).measurable, h n]
  have hlim : (μ.map Φ) = (ν.map Φ) :=
    IsProjectiveLimit.unique (P := fun I => (μ.map Φ).map I.restrict) (fun _ => rfl)
      (fun I => (key I).symm)
  exact hΦ.map_injective hlim

end KineticRiesz.Pro.Fluct

namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct
instance fact_one_ne_top : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
instance fact_two_ne_top : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
instance isSeparable_volume_phaseE (d : ℕ) :
    MeasureTheory.IsSeparable (volume : Measure (PhaseE d)) := by
  have : MeasurableSpace.CountablyGenerated (PhaseE d) := inferInstance
  have : SFinite (volume : Measure (PhaseE d)) := inferInstance
  infer_instance
instance secondCountable_Hq (d : ℕ) (q : ℝ) : SecondCountableTopology (Hq d q) :=
  (BesselPotentialSpace.toLpₗᵢ (PhaseE d) ℂ (-q) 2).isometry.isEmbedding.secondCountableTopology

open FourierTransform ContinuousLinearMap

/-- `m_s(x) = (1 + ‖x‖²)^{s/2}` as a complex multiplier. -/
def besselMult (d : ℕ) (s : ℝ) (x : PhaseE d) : ℂ := (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)

theorem besselMult_temperate (d : ℕ) (s : ℝ) : (besselMult d s).HasTemperateGrowth := by
  unfold besselMult
  fun_prop

/-- The transpose inverse `𝓕 (m_{-q} · 𝓕⁻ ψ)`. -/
def testInv (d : ℕ) (q : ℝ) (ψ : 𝓢(PhaseE d, ℂ)) : 𝓢(PhaseE d, ℂ) :=
  𝓕 (SchwartzMap.smulLeftCLM ℂ (besselMult d (-q)) (𝓕⁻ ψ))

theorem toDistr_eq (d : ℕ) (q : ℝ) (f : Hq d q) :
    (f : 𝓢'(PhaseE d, ℂ)) = TemperedDistribution.besselPotential (PhaseE d) ℂ q (f.toLp : 𝓢'(PhaseE d, ℂ)) := by
  simpa using (BesselPotentialSpace.besselPotential_neg_toLp_eq (f := f)).symm

theorem toDistr_testInv (d : ℕ) (q : ℝ) (f : Hq d q) (ψ : 𝓢(PhaseE d, ℂ)) :
    (f : 𝓢'(PhaseE d, ℂ)) (testInv d q ψ) = (f.toLp : 𝓢'(PhaseE d, ℂ)) ψ := by
  rw [toDistr_eq, TemperedDistribution.besselPotential, TemperedDistribution.fourierMultiplierCLM_apply_apply]
  congr 1
  have h1 : (fun x : PhaseE d => (((1 + ‖x‖ ^ 2) ^ (q / 2) : ℝ) : ℂ)) * besselMult d (-q) =
      fun _ => (1 : ℂ) := by
    funext x
    simp only [Pi.mul_apply, besselMult]
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity), show q / 2 + -q / 2 = 0 by ring,
      Real.rpow_zero, Complex.ofReal_one]
  have hm : (fun x : PhaseE d => (((1 + ‖x‖ ^ 2) ^ (q / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
    besselMult_temperate d q
  rw [testInv, fourierInv_fourier_eq,
    SchwartzMap.smulLeftCLM_smulLeftCLM_apply hm (besselMult_temperate d (-q)), h1]
  simp

theorem lp_eq_zero_of_dense {d : ℕ} (h : Lp ℂ 2 (volume : Measure (PhaseE d)))
    (ψ : ℕ → 𝓢(PhaseE d, ℂ)) (hψ : DenseRange fun k => (ψ k).toLp 2 (volume : Measure (PhaseE d)))
    (h0 : ∀ k, (h : 𝓢'(PhaseE d, ℂ)) (ψ k) = 0) : h = 0 := by
  let Λ : Lp ℂ 2 (volume : Measure (PhaseE d)) →L[ℂ] ℂ :=
    (lsmul ℂ ℂ).flip.lpPairing (volume : Measure (PhaseE d)) 2 2 h
  have hΛ : ∀ g : 𝓢(PhaseE d, ℂ), Λ (g.toLp 2 volume) = (h : 𝓢'(PhaseE d, ℂ)) g := by
    intro g
    simp only [Λ, lpPairing_eq_integral, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [g.coeFn_toLp 2 (volume : Measure (PhaseE d))] with x hx
    simp [hx]
  have hΛ0 : ∀ g, Λ g = 0 := fun g =>
    hψ.induction_on (p := fun g => Λ g = 0) g (isClosed_eq Λ.continuous continuous_const)
      fun k => (hΛ _).trans (h0 k)
  have hD : (h : 𝓢'(PhaseE d, ℂ)) = 0 := by
    ext g
    rw [← hΛ, hΛ0]
    rfl
  have hinj := LinearMap.ker_eq_bot.mp
    (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := (volume : Measure (PhaseE d))) (p := 2))
  refine hinj ?_
  rw [map_zero]
  exact hD

theorem exists_dense_schwartz (d : ℕ) :
    ∃ ψ : ℕ → 𝓢(PhaseE d, ℂ), DenseRange fun k => (ψ k).toLp 2 (volume : Measure (PhaseE d)) := by
  have hd := SchwartzMap.denseRange_toLpCLM (F := ℂ) (E := PhaseE d) (p := 2)
    ENNReal.ofNat_ne_top (μ := (volume : Measure (PhaseE d)))
  obtain ⟨t, hts, htc, htd⟩ := Dense.exists_countable_dense_subset hd
  obtain ⟨u, rfl⟩ := htc.exists_eq_range htd.nonempty
  choose ψ hψ using fun k => hts ⟨k, rfl⟩
  refine ⟨ψ, ?_⟩
  have : (fun k => (ψ k).toLp 2 (volume : Measure (PhaseE d))) = u := funext fun k => by
    rw [← hψ k]
    rfl
  rw [this]
  exact htd

/-- The test sequence: `testInv ψ_k` and `i • testInv ψ_k`, indexed through `Nat.unpair`. -/
def testSeq (d : ℕ) (q : ℝ) (ψ : ℕ → 𝓢(PhaseE d, ℂ)) (n : ℕ) : 𝓢(PhaseE d, ℂ) :=
  (if (Nat.unpair n).2 = 0 then (1 : ℂ) else Complex.I) • testInv d q (ψ (Nat.unpair n).1)

theorem hq_eq_of_pairing {d : ℕ} {q : ℝ} (ψ : ℕ → 𝓢(PhaseE d, ℂ))
    (hψ : DenseRange fun k => (ψ k).toLp 2 (volume : Measure (PhaseE d))) (f g : Hq d q)
    (h : ∀ n, pairing (f : 𝓢'(PhaseE d, ℂ)) (testSeq d q ψ n) =
      pairing (g : 𝓢'(PhaseE d, ℂ)) (testSeq d q ψ n)) : f = g := by
  have hk : ∀ k, ((f - g).toLp : 𝓢'(PhaseE d, ℂ)) (ψ k) = 0 := by
    intro k
    have h1 := h (Nat.pair k 0)
    have h2 := h (Nat.pair k 1)
    simp only [testSeq, Nat.unpair_pair, ite_true, one_ne_zero, ite_false, one_smul, map_smul,
      KineticRiesz.Fluct.pairing, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, neg_inj] at h1 h2
    rw [← toDistr_testInv, BesselPotentialSpace.toDistr_sub]
    apply Complex.ext
    · simp [h1]
    · simp [h2]
  have h0 := lp_eq_zero_of_dense _ ψ hψ hk
  rw [BesselPotentialSpace.toLp_sub, sub_eq_zero] at h0
  exact BesselPotentialSpace.injective_toLp _ _ _ _ h0

theorem exists_rational_times (T : ℝ≥0) :
    ∃ t : ℕ → Icc (0 : ℝ) T, (∀ j, ∃ r : ℚ, (t j : ℝ) = r) ∧ Dense (range t) := by
  let S : Set (Icc (0 : ℝ) T) := {y | ∃ r : ℚ, (y : ℝ) = r}
  have hSc : S.Countable := by
    refine (Set.countable_range fun r : {r : ℚ // (r : ℝ) ∈ Icc (0 : ℝ) T} =>
      (⟨r.1, r.2⟩ : Icc (0 : ℝ) T)).mono ?_
    rintro y ⟨r, hr⟩
    exact ⟨⟨r, hr ▸ y.2⟩, Subtype.ext hr.symm⟩
  have hS0 : (⟨0, le_rfl, T.2⟩ : Icc (0 : ℝ) T) ∈ S := ⟨0, by simp⟩
  have hSd : Dense S := by
    intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases x.2.1.eq_or_lt with hx | hx
    · refine ⟨⟨0, le_rfl, T.2⟩, hS0, ?_⟩
      rw [Subtype.dist_eq, ← hx, dist_self]
      exact hε
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt hx (sub_lt_self (x : ℝ) hε))
      have hr0 : (0 : ℝ) < r := (le_max_left _ _).trans_lt hr1
      refine ⟨⟨r, hr0.le, hr2.le.trans x.2.2⟩, ⟨r, rfl⟩, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.2 hr2)]
      have := (le_max_right _ _).trans_lt hr1
      linarith
  obtain ⟨t, ht⟩ := hSc.exists_eq_range ⟨_, hS0⟩
  refine ⟨t, fun j => ?_, ht ▸ hSd⟩
  have : t j ∈ S := ht ▸ mem_range_self j
  exact this

/-- The path space of thm:fluct is Polish. -/
theorem polishSpace_pathHq (d : ℕ) (q : ℝ) (T : ℝ≥0) : PolishSpace C(Icc (0 : ℝ) T, Hq d q) :=
  inferInstance

/-- Rational times and a countable family of tests separate paths through `pairing`. -/
theorem exists_separating_rational_tests (d : ℕ) (q : ℝ) (T : ℝ≥0) :
    ∃ (t : ℕ → Icc (0 : ℝ) T) (φ : ℕ → 𝓢(PhaseE d, ℂ)), (∀ j, ∃ r : ℚ, (t j : ℝ) = r) ∧
      ∀ ζ ζ' : C(Icc (0 : ℝ) T, Hq d q),
        (∀ j k, pairing ((ζ (t j) : Hq d q) : 𝓢'(PhaseE d, ℂ)) (φ k) =
          pairing ((ζ' (t j) : Hq d q) : 𝓢'(PhaseE d, ℂ)) (φ k)) → ζ = ζ' := by
  obtain ⟨ψ, hψ⟩ := exists_dense_schwartz d
  obtain ⟨t, htr, htd⟩ := exists_rational_times T
  refine ⟨t, testSeq d q ψ, htr, fun ζ ζ' h => ?_⟩
  have heq : EqOn ζ ζ' (range t) := by
    rintro _ ⟨j, rfl⟩
    exact hq_eq_of_pairing ψ hψ _ _ (h j)
  exact ContinuousMap.ext (congrFun (Continuous.ext_on htd ζ.continuous ζ'.continuous heq))

theorem continuous_toDistr_apply (d : ℕ) (q : ℝ) (φ : 𝓢(PhaseE d, ℂ)) :
    Continuous fun f : Hq d q => (f : 𝓢'(PhaseE d, ℂ)) φ := by
  have hT : (fun f : Hq d q => (f : 𝓢'(PhaseE d, ℂ))) = fun f =>
      TemperedDistribution.besselPotential (PhaseE d) ℂ q
        (Lp.toTemperedDistributionCLM ℂ (volume : Measure (PhaseE d)) 2
          (BesselPotentialSpace.toLpₗᵢ (PhaseE d) ℂ (-q) 2 f)) :=
    funext fun f => by rw [toDistr_eq, Lp.toTemperedDistributionCLM_apply, BesselPotentialSpace.toLpₗᵢ_apply]
  have hc : Continuous fun f : Hq d q => (f : 𝓢'(PhaseE d, ℂ)) := by
    rw [hT]
    exact (ContinuousLinearMap.continuous _).comp ((ContinuousLinearMap.continuous _).comp
      (LinearIsometryEquiv.continuous _))
  exact ((continuous_apply φ).comp
    (PointwiseConvergenceCLM.isInducing_inducingFn _ _ _).continuous).comp hc

/-- thm:fluct#fidi (l.3418): finite measures on `C([0,T]; H^{-q})` with the same laws of
finitely many pairings at rational times and tests from the family are equal. -/
theorem measure_eq_of_fidi_rational_tests (d : ℕ) (q : ℝ) (T : ℝ≥0) :
    ∃ (t : ℕ → Icc (0 : ℝ) T) (φ : ℕ → 𝓢(PhaseE d, ℂ)), (∀ j, ∃ r : ℚ, (t j : ℝ) = r) ∧
      ∀ (μ ν : Measure C(Icc (0 : ℝ) T, Hq d q)), IsFiniteMeasure μ → IsFiniteMeasure ν →
        (∀ (n : ℕ) (j k : Fin n → ℕ),
          μ.map (fun ζ i => pairing ((ζ (t (j i)) : Hq d q) : 𝓢'(PhaseE d, ℂ)) (φ (k i))) =
            ν.map (fun ζ i => pairing ((ζ (t (j i)) : Hq d q) : 𝓢'(PhaseE d, ℂ)) (φ (k i)))) →
        μ = ν := by
  obtain ⟨t, φ, htr, hsep⟩ := exists_separating_rational_tests d q T
  refine ⟨t, φ, htr, fun μ ν hμ hν h => ?_⟩
  let ℓ : ℕ → C(Icc (0 : ℝ) T, Hq d q) → ℝ := fun n ζ =>
    pairing ((ζ (t (Nat.unpair n).1) : Hq d q) : 𝓢'(PhaseE d, ℂ)) (φ (Nat.unpair n).2)
  have hℓ : ∀ n, Continuous (ℓ n) := fun n =>
    Complex.continuous_re.comp ((continuous_toDistr_apply d q _).comp
      (continuous_eval_const _))
  exact KineticRiesz.Pro.Fluct.measure_eq_of_finiteDim_laws ℓ hℓ
    (fun ζ ζ' hζ => hsep ζ ζ' fun j k => by simpa [ℓ] using hζ (Nat.pair j k))
    (fun n => h n (fun i => (Nat.unpair i).1) (fun i => (Nat.unpair i).2))

#print axioms continuous_toDistr_apply
#print axioms measure_eq_of_fidi_rational_tests
end KineticRiesz.Pro.Fluct
