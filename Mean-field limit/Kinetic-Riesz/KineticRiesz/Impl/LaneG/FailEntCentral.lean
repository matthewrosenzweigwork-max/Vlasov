module

public import KineticRiesz.LaneG.FailureLawGen

/-!
# th:failure (iv), node Fiv2 (part d1): Lebesgue bound for the central law (lane F)

Source: sec:jointentropy, l.6434-6440: "the joint density at the central time before permutation
is at most `exp(O(N)) N^{d(m-1)n/s}`. Indeed each group has `m-1` relative positions at scale
`N^{-1/s}` and the remaining density and the linear changes of variables cost bounded factors per
group. Conditioning costs `exp(O(N))`."

Generic form, over G's `centralLaw cp θ allowed W` (staged `LaneG.FailureLawGen`): if one group's
central phase `(C + y_a(0), P + y'_a(0))_a` has Lebesgue density at most `K₁` on a carrier `T₁`,
and the allowed event has probability at least `p > 0`, then the central law has Lebesgue density
at most `p⁻¹ K₁^n` on the set `T` of configurations whose every group lies in `T₁`.

* `grpBlocks`: the `n` groups of a configuration of `m * n` particles (member `a` of group `i` is
  particle `finProdFinEquiv (a, i)`, as in the frozen `grpConfig`);
* `map_grpBlocks_volume`: `grpBlocks` carries Lebesgue measure to the product of Lebesgue measures;
* `pi_mono_fin`: monotonicity of finite product measures;
* `centralLaw_le`: the bound above.

Proof-internal helpers for th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set ProbabilityTheory KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X]

/-- The `n` groups of `m` members of a configuration of `m * n` particles. -/
@[expose] def grpBlocks {m n : ℕ} (Z : Fin (m * n) → X) : Fin n → Fin m → X :=
  fun i a => Z (finProdFinEquiv (a, i))

theorem measurable_grpBlocks {m n : ℕ} : Measurable (grpBlocks (X := X) (m := m) (n := n)) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _

theorem map_grpBlocks_volume {Y : Type*} [MeasureSpace Y] [SigmaFinite (volume : Measure Y)]
    (m n : ℕ) :
    (volume : Measure (Fin (m * n) → Y)).map grpBlocks =
      Measure.pi fun _ : Fin n => (volume : Measure (Fin m → Y)) := by
  symm
  refine Measure.pi_eq_generateFrom
    (C := fun _ => Set.pi univ '' Set.pi univ fun _ : Fin m => {s : Set Y | MeasurableSet s})
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun _ => Measure.FiniteSpanningSetsIn.pi fun _ => (volume : Measure Y).toFiniteSpanningSetsIn)
    fun S hS => ?_
  choose t ht hSt using hS
  have hpre : grpBlocks ⁻¹' Set.pi univ S =
      Set.pi univ fun j : Fin (m * n) => t (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1 := by
    ext Z
    simp only [mem_preimage, mem_univ_pi, grpBlocks, ← hSt]
    constructor
    · intro h j
      have := h (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1
      rwa [Prod.mk.eta, Equiv.apply_symm_apply] at this
    · intro h i a
      simpa using h (finProdFinEquiv (a, i))
  have hmeas : MeasurableSet (Set.pi univ fun j : Fin (m * n) =>
      t (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1) :=
    MeasurableSet.univ_pi fun j => ht _ _ (mem_univ _)
  have hSm : MeasurableSet (Set.pi univ S) := MeasurableSet.univ_pi fun i => by
    rw [← hSt i]; exact MeasurableSet.univ_pi fun a => ht i a (mem_univ a)
  rw [Measure.map_apply measurable_grpBlocks hSm, hpre, volume_pi_pi]
  simp only [← hSt, Measure.pi_pi]
  rw [← Fintype.prod_equiv finProdFinEquiv (fun p : Fin m × Fin n => volume (t p.2 p.1)) _
    (fun p => by simp), Fintype.prod_prod_type, Finset.prod_comm]

/-- Monotonicity of finite product measures. -/
theorem pi_mono_fin {n : ℕ} (μ ν : Fin n → Measure X) [∀ i, SigmaFinite (μ i)]
    [∀ i, SigmaFinite (ν i)] (h : ∀ i, μ i ≤ ν i) : Measure.pi μ ≤ Measure.pi ν := by
  induction n with
  | zero => exact le_of_eq (by rw [Measure.pi_of_empty, Measure.pi_of_empty])
  | succ n ih =>
    rw [← (measurePreserving_piFinSuccAbove (α := fun _ => X) μ 0).symm.map_eq,
      ← (measurePreserving_piFinSuccAbove (α := fun _ => X) ν 0).symm.map_eq]
    exact Measure.map_mono (Measure.prod_mono (h 0) (ih _ _ fun i => h _))
      (MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm.measurable

theorem pi_smul_restrict {Y : Type*} [MeasureSpace Y] [SigmaFinite (volume : Measure Y)] {n : ℕ}
    (c : ℝ≥0) (T₁ : Set Y) :
    Measure.pi (fun _ : Fin n => c • (volume : Measure Y).restrict T₁) =
      (c ^ n) • (volume : Measure (Fin n → Y)).restrict (Set.pi univ fun _ => T₁) := by
  refine Measure.pi_eq (μ := fun _ : Fin n => c • (volume : Measure Y).restrict T₁) fun s hs => ?_
  rw [Measure.smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib,
    volume_pi_pi]
  simp only [Measure.smul_apply, Measure.restrict_apply (hs _), ENNReal.smul_def, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.coe_pow]

/-- Rejoin `n` groups of `m` members into one configuration (inverse of `grpBlocks`). -/
@[expose] def grpJoin {m n : ℕ} (Y : Fin n → Fin m → X) : Fin (m * n) → X :=
  fun j => Y (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1

theorem measurable_grpJoin {m n : ℕ} : Measurable (grpJoin (X := X) (m := m) (n := n)) :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).comp (measurable_pi_apply _)

omit [MeasurableSpace X] in
theorem grpJoin_grpBlocks {m n : ℕ} (Z : Fin (m * n) → X) : grpJoin (grpBlocks Z) = Z := by
  funext j; simp only [grpJoin, grpBlocks, Prod.mk.eta, Equiv.apply_symm_apply]

variable {d : ℕ}

/-- One group's central phase: centre `C`, boost `P`, internal phase `W θ 0`. -/
@[expose] def grpPhase {m : ℕ} {Θ : Type*} (W : Θ → ℝ → Config d m) (ω : (Pos d × Pos d) × Θ) :
    Config d m :=
  fun a => (ω.1.1 + (W ω.2 0 a).1, ω.1.2 + (W ω.2 0 a).2)

theorem grpConfig_zero_eq {m n : ℕ} {Θ : Type*} (W : Θ → ℝ → Config d m)
    (ω : Fin n → (Pos d × Pos d) × Θ) :
    grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => W (ω i).2) 0 =
      grpJoin fun i => grpPhase W (ω i) := by
  funext j; simp [grpConfig, grpJoin, grpPhase]

/-- Fiv2d1 (l.6434-6440): Lebesgue bound for the central law before permutation. -/
theorem centralLaw_le {m n : ℕ} {Θ : Type*} [MeasurableSpace Θ] (cp : Measure (Pos d × Pos d))
    [IsFiniteMeasure cp] (θ : Measure Θ) [IsFiniteMeasure θ]
    (allowed : (Fin n → Pos d) → (Fin n → Pos d) → Prop) (W : Θ → ℝ → Config d m)
    {T₁ : Set (Config d m)} (hT₁ : MeasurableSet T₁) {K₁ p : ℝ} (hK₁ : 0 ≤ K₁) (hp : 0 < p)
    (hW : AEMeasurable (grpPhase W) (cp.prod θ))
    (hK : ∀ A, MeasurableSet A → ((cp.prod θ).map (grpPhase W)) A ≤ ENNReal.ofReal K₁ * volume (A ∩ T₁))
    (hpA : ENNReal.ofReal p ≤ Measure.pi (fun _ : Fin n => cp.prod θ)
      {ω | allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)}) :
    ∀ A, MeasurableSet A → centralLaw cp θ allowed W A ≤
      ENNReal.ofReal (p⁻¹ * K₁ ^ n) * volume (A ∩ grpBlocks ⁻¹' Set.pi univ fun _ => T₁) := by
  intro A hA
  have : SigmaFinite (volume : Measure (Phase d)) := Measure.prod.instSigmaFinite
  unfold centralLaw
  set ν := cp.prod θ
  set μ := Measure.pi fun _ : Fin n => ν
  set Aω := {ω : Fin n → (Pos d × Pos d) × Θ | allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)}
  set Φ : (Fin n → (Pos d × Pos d) × Θ) → Fin n → Config d m := fun ω i => grpPhase W (ω i)
  have hG : (fun ω : Fin n → (Pos d × Pos d) × Θ =>
      grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => W (ω i).2) 0) = grpJoin ∘ Φ := by
    funext ω; exact grpConfig_zero_eq W ω
  have hΦ : AEMeasurable Φ μ :=
    AEMeasurable.of_eval fun i => hW.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)
  have hmapΦ : μ.map Φ = Measure.pi fun _ : Fin n => ν.map (grpPhase W) :=
    Measure.pi_map_pi (f := fun _ => grpPhase W) fun _ => hW
  set c : ℝ≥0 := K₁.toNNReal
  have hle1 : ν.map (grpPhase W) ≤ c • (volume : Measure (Config d m)).restrict T₁ := by
    refine Measure.le_iff.2 fun B hB => ?_
    rw [Measure.smul_apply, Measure.restrict_apply hB, ENNReal.smul_def, smul_eq_mul]
    exact hK B hB
  -- the unconditioned law of the central configuration
  have hstep : μ (Φ ⁻¹' (grpJoin ⁻¹' A)) ≤
      ENNReal.ofReal K₁ ^ n * volume (A ∩ grpBlocks ⁻¹' Set.pi univ fun _ => T₁) := by
    have hJA : MeasurableSet (grpJoin ⁻¹' A : Set (Fin n → Config d m)) := measurable_grpJoin hA
    rw [← Measure.map_apply_of_aemeasurable hΦ hJA, hmapΦ]
    calc (Measure.pi fun _ : Fin n => ν.map (grpPhase W)) (grpJoin ⁻¹' A)
        ≤ (Measure.pi fun _ : Fin n => c • (volume : Measure (Config d m)).restrict T₁)
            (grpJoin ⁻¹' A) := pi_mono_fin _ _ (fun _ => hle1) _
      _ = ENNReal.ofReal K₁ ^ n * volume (A ∩ grpBlocks ⁻¹' Set.pi univ fun _ => T₁) := by
        rw [pi_smul_restrict, Measure.smul_apply, Measure.restrict_apply hJA, ENNReal.smul_def,
          smul_eq_mul, ENNReal.coe_pow]
        congr 1
        have hv := map_grpBlocks_volume (Y := Phase d) m n
        rw [← volume_pi] at hv
        rw [← hv, Measure.map_apply measurable_grpBlocks
          (hJA.inter (MeasurableSet.univ_pi fun _ => ?_))]
        · congr 1
          ext Z
          simp [grpJoin_grpBlocks]
        · exact hT₁
  have hinv : (μ Aω)⁻¹ ≤ ENNReal.ofReal p⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hp]; exact ENNReal.inv_le_inv.2 hpA
  rw [hG]
  have hGm : AEMeasurable (grpJoin ∘ Φ) (μ[|Aω]) :=
    measurable_grpJoin.comp_aemeasurable (hΦ.mono_ac cond_absolutelyContinuous)
  rw [Measure.map_apply_of_aemeasurable hGm hA, ProbabilityTheory.cond, Measure.smul_apply,
    smul_eq_mul]
  calc (μ Aω)⁻¹ * μ.restrict Aω ((grpJoin ∘ Φ) ⁻¹' A)
      ≤ ENNReal.ofReal p⁻¹ *
          (ENNReal.ofReal K₁ ^ n * volume (A ∩ grpBlocks ⁻¹' Set.pi univ fun _ => T₁)) :=
        mul_le_mul' hinv ((Measure.le_iff'.1 Measure.restrict_le_self _).trans hstep)
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_pow hK₁, ← ENNReal.ofReal_mul (inv_nonneg.2 hp.le)]

end KineticRiesz.Impl.LaneG.FailEnt
