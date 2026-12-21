module

public import KineticRiesz.Frozen.LaneF.RestoreQ
public import KineticRiesz.Frozen.LaneF.RestoreR
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.margLE
public import KineticRiesz.Frozen.Shared.prodLaw
public import Mathlib.Probability.Independence.Basic

/-!
# lem:restore, nodes R1-R2: the restoring measure and product marginals

R1 (first clause of lem:restore, l.4961): `r = (f - P_1)/γ` is a probability measure with
`γ r ≤ f`, and `Q = P + γ r^{⊗N}` has first marginal `f`.
R2 (entropy clause, l.4962-4974; energy clause, l.4994-4999): marginals of `r^{⊗N}`:
`(r^{⊗N})_k = r^{⊗k}`, the pair law is `r ⊗ r`, `r^{⊗k} ≤ c^k f^{⊗k}` when `r ≤ c f`.
-/

set_option autoImplicit false

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneF

open KineticRiesz KineticRiesz.LaneF

variable {d : ℕ}

/-- `f dz` is a probability measure. -/
theorem restore_densMeas_isProb {f : Phase d → ℝ} (hf : IsProbDensity f) :
    IsProbabilityMeasure (densMeas f) := by
  constructor
  rw [densMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.2.1 (Filter.Eventually.of_forall hf.1), hf.2.2,
    ENNReal.ofReal_one]

theorem restore_measurable_eval0 {N : ℕ} (h1 : 1 ≤ N) :
    Measurable (fun Z : Config d N => Z ⟨0, h1⟩) := measurable_pi_apply _

/-- `γ r = f - P_1`. -/
theorem restore_smul_restoreR {N : ℕ} (h1 : 1 ≤ N) (f : Phase d → ℝ) (P : Measure (Config d N))
    {γ : ℝ} (hγ : 0 < γ) :
    ENNReal.ofReal γ • restoreR h1 f P γ = densMeas f - P.map (fun Z => Z ⟨0, h1⟩) := by
  rw [restoreR, smul_smul, ENNReal.mul_inv_cancel (by simpa using hγ) ENNReal.ofReal_ne_top,
    one_smul]

/-- `γ r ≤ f`. -/
theorem restore_smul_restoreR_le {N : ℕ} (h1 : 1 ≤ N) (f : Phase d → ℝ) (P : Measure (Config d N))
    {γ : ℝ} (hγ : 0 < γ) :
    ENNReal.ofReal γ • restoreR h1 f P γ ≤ densMeas f := by
  rw [restore_smul_restoreR h1 f P hγ]
  exact Measure.sub_le

/-- `r ≤ γ⁻¹ f`. -/
theorem restore_restoreR_le {N : ℕ} (h1 : 1 ≤ N) (f : Phase d → ℝ) (P : Measure (Config d N))
    (γ : ℝ) : restoreR h1 f P γ ≤ (ENNReal.ofReal γ)⁻¹ • densMeas f := by
  rw [restoreR]
  intro s
  simp only [Measure.smul_apply, smul_eq_mul]
  gcongr
  exact Measure.sub_le

theorem restore_isFinite_of_univ {N : ℕ} {P : Measure (Config d N)} {γ : ℝ}
    (hP : P univ = ENNReal.ofReal (1 - γ)) : IsFiniteMeasure P :=
  ⟨by rw [hP]; exact ENNReal.ofReal_lt_top⟩

/-- `r` is a probability measure. -/
theorem restore_restoreR_isProb {N : ℕ} (h1 : 1 ≤ N) {f : Phase d → ℝ} (hf : IsProbDensity f)
    {P : Measure (Config d N)} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hP : P univ = ENNReal.ofReal (1 - γ)) (hle : P.map (fun Z => Z ⟨0, h1⟩) ≤ densMeas f) :
    IsProbabilityMeasure (restoreR h1 f P γ) := by
  have := restore_densMeas_isProb hf
  have := restore_isFinite_of_univ hP
  constructor
  have hP1 : P.map (fun Z => Z ⟨0, h1⟩) univ = ENNReal.ofReal (1 - γ) := by
    rw [Measure.map_apply (restore_measurable_eval0 h1) MeasurableSet.univ, preimage_univ, hP]
  have hsub : (densMeas f - P.map (fun Z => Z ⟨0, h1⟩)) univ = ENNReal.ofReal γ := by
    rw [Measure.sub_apply MeasurableSet.univ hle, measure_univ, hP1, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by linarith)]
    congr 1; ring
  rw [restoreR, Measure.smul_apply, hsub, smul_eq_mul,
    ENNReal.inv_mul_cancel (by simpa using hγ0) ENNReal.ofReal_ne_top]

/-- Clause 1 of lem:restore: `Q_1 = f`. -/
theorem restore_map_restoreQ {N : ℕ} (h1 : 1 ≤ N) {f : Phase d → ℝ} (hf : IsProbDensity f)
    {P : Measure (Config d N)} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hP : P univ = ENNReal.ofReal (1 - γ)) (hle : P.map (fun Z => Z ⟨0, h1⟩) ≤ densMeas f) :
    (restoreQ h1 f P γ).map (fun Z => Z ⟨0, h1⟩) = densMeas f := by
  have := restore_restoreR_isProb h1 hf hγ0 hγ1 hP hle
  have := restore_isFinite_of_univ hP
  have hev : (Measure.pi fun _ : Fin N => restoreR h1 f P γ).map (fun Z => Z ⟨0, h1⟩) =
      restoreR h1 f P γ :=
    (measurePreserving_eval (fun _ : Fin N => restoreR h1 f P γ) ⟨0, h1⟩).map_eq
  rw [restoreQ, Measure.map_add _ _ (restore_measurable_eval0 h1),
    Measure.map_smul, hev, restore_smul_restoreR h1 f P hγ0, add_comm,
    Measure.sub_add_cancel_of_le hle]
  exact (restore_measurable_eval0 h1).aemeasurable

/-- Coordinates of `r^{⊗N}` are independent. -/
theorem restore_iIndep_pi {α : Type*} [MeasurableSpace α] (r : Measure α) [IsProbabilityMeasure r]
    (N : ℕ) : iIndepFun (fun (i : Fin N) (Z : Fin N → α) => Z i) (Measure.pi fun _ => r) :=
  iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)

/-- `(r^{⊗N})_k = r^{⊗k}`. -/
theorem restore_margLE_pi (r : Measure (Phase d)) [IsProbabilityMeasure r] {N k : ℕ}
    (hk : k ≤ N) :
    margLE k hk (Measure.pi fun _ : Fin N => r) = Measure.pi fun _ : Fin k => r := by
  have h := (restore_iIndep_pi r N).precomp (Fin.castLE_injective hk)
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply _).aemeasurable)] at h
  rw [margLE, h]
  congr 1
  funext i
  exact (measurePreserving_eval (fun _ : Fin N => r) _).map_eq

/-- Pair law of `r^{⊗N}`. -/
theorem restore_map_pair_pi {α : Type*} [MeasurableSpace α] (r : Measure α)
    [IsProbabilityMeasure r] {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin N => r).map (fun Z => (Z i, Z j)) = r.prod r := by
  have h := (restore_iIndep_pi r N).indepFun hij
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
    (measurable_pi_apply _).aemeasurable] at h
  rw [h, (measurePreserving_eval (fun _ : Fin N => r) i).map_eq,
    (measurePreserving_eval (fun _ : Fin N => r) j).map_eq]

/-- Monotonicity of `μ ↦ μ^{⊗n}`. -/
theorem restore_pi_mono {α : Type*} [MeasurableSpace α] {μ ν : Measure α} [SigmaFinite μ]
    [SigmaFinite ν] (h : μ ≤ ν) :
    ∀ n : ℕ, Measure.pi (fun _ : Fin n => μ) ≤ Measure.pi (fun _ : Fin n => ν)
  | 0 => by rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | n + 1 => by
    have eμ := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).map_eq
    have eν := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).map_eq
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0
    rw [← e.map_symm_map (μ := Measure.pi fun _ : Fin (n + 1) => μ),
      ← e.map_symm_map (μ := Measure.pi fun _ : Fin (n + 1) => ν), eμ, eν]
    exact Measure.map_mono (Measure.prod_mono h (restore_pi_mono h n)) e.symm.measurable

/-- `(c μ)^{⊗n} = c^n μ^{⊗n}`. -/
theorem restore_pi_smul {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (n : ℕ) :
    Measure.pi (fun _ : Fin n => c • μ) = c ^ n • Measure.pi (fun _ : Fin n => μ) := by
  have : IsFiniteMeasure (c • μ) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

end KineticRiesz.Impl.LaneF
