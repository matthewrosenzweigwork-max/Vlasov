module

public import KineticRiesz.Pro.ThMainTail
public import KineticRiesz.Impl.LaneA.LemEstSelf
public import KineticRiesz.Pro.ClassLaw
public import KineticRiesz.Pro.ThMainCompare
public import KineticRiesz.Pro.ThMainTrack
public import KineticRiesz.LaneG.FailureInteractE5b
public import KineticRiesz.LaneG.FailureSmoothN
public import KineticRiesz.Frozen.Shared.ContiguousTo
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

open KineticRiesz.Impl.LaneG.Failure
variable {r L R ε : ℝ} {Φ : ℝ → Phase d → Phase d}

variable {P : (N : ℕ) → Measure (Config d N)} [∀ N, IsProbabilityMeasure (P N)]

open KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneA.LemEstSelf
open KineticRiesz.Impl.LaneA.ThClass KineticRiesz.Impl.LaneA.ThClassWithinGrid
open KineticRiesz.Impl.LaneA.ThClassStab KineticRiesz.Impl.LaneA.ThClassSubmult
variable {β η lam A A' A'' θ : ℝ} {nG m : ℕ → ℕ}
    {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}

variable {n : ℕ} {sd : Fin n → Fin q → ℕ}
  {Ξ : Measure (DataSp d q n sd)} [IsProbabilityMeasure Ξ]
  {ν : Measure (Phase d × Phase d)} {e : ℝ}

def within_cap (s : ℝ) (hq : 2*q ≤ d) (N : ℕ) (e : ℝ)
    (Ξ : Measure (DataSp d q n sd)) :=
  ∀ᵐ ξ ∂Ξ, ∀ (i : Fin n) (γ : GridIdx (sd i)),
    (N:ℝ)⁻¹ * ∑ α, rieszPotential s
      ((arrayMap hq ξ ⟨i,γ⟩).1 - (arrayMap hq ξ ⟨i,α⟩).1) ≤ e

def between_cap (hq : 2*q ≤ d) (ν : Measure (Phase d × Phase d))
    (Ξ : Measure (DataSp d q n sd)) :=
  ∀ a b : Σ i, GridIdx (sd i), a.1 ≠ b.1 →
    Ξ.map (fun ξ => (arrayMap hq ξ a, arrayMap hq ξ b)) ≤ ν

omit [IsProbabilityMeasure Ξ] in
theorem array_vertex_meas (hq : 2*q ≤ d) (a : Σ i, GridIdx (sd i)) :
    Measurable (fun ξ : DataSp d q n sd => arrayMap hq ξ a) := by
  let U := LemEst.phRot q hq (gridAngle a.2)
  exact U.continuous.measurable.comp (show Measurable (fun ξ : DataSp d q n sd =>
    ((ξ.1 a.1).1 + ξ.2.1 a.1 a.2, (ξ.1 a.1).2 + ξ.2.2 a.1 a.2)) from
    by fun_prop)

theorem own_tail (hs : 0 < s) (hN : 0 < N) (hi : within_cap s hq N e Ξ)
    (i : Fin n) (γ : GridIdx (sd i)) :
    (N:ℝ≥0∞)⁻¹ * ∑ α, ∫⁻ ξ, tailK s r
      (arrayMap hq ξ ⟨i,γ⟩, arrayMap hq ξ ⟨i,α⟩) ∂Ξ ≤ ENNReal.ofReal e := by
  have hn : (0:ℝ) < N := by positivity
  have hm (α) : Measurable (fun ξ : DataSp d q n sd => tailK s r
      (arrayMap hq ξ ⟨i, γ⟩, arrayMap hq ξ ⟨i,α⟩)) :=
    (tailK_meas s r).comp ((array_vertex_meas hq _).prodMk (array_vertex_meas hq _))
  rw [← lintegral_finsetSum _ (fun α _ => hm α),
    ← lintegral_const_mul _ (Finset.measurable_sum _ (fun α _ => hm α))]
  have hh : (∫⁻ _ξ, ENNReal.ofReal e ∂Ξ) = ENNReal.ofReal e := by
    rw [lintegral_const, measure_univ,mul_one]
  rw [← hh]
  refine lintegral_mono_ae ?_
  filter_upwards [hi] with ξ hξ
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hξ i γ))
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hn,
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun _ _ => LaneG.rieszPotential_nonneg_of_pos hs _)]
  exact mul_le_mul_right (Finset.sum_le_sum fun α _ => by
    unfold tailK; split <;> simp) _

omit [IsProbabilityMeasure Ξ] in
theorem other_tail (h : between_cap hq ν Ξ)
    (a b : Σ i, GridIdx (sd i)) (hab : a.1 ≠ b.1) :
    ∫⁻ ξ, tailK s r (arrayMap hq ξ a, arrayMap hq ξ b) ∂Ξ ≤ ∫⁻ p, tailK s r p ∂ν := by
  rw [← lintegral_map (tailK_meas s r) ((array_vertex_meas hq a).prodMk (array_vertex_meas hq b))]
  exact lintegral_mono' (h a b hab) le_rfl


theorem one_vertex_tail (hs : 0 < s) (hN : 0 < N) (hi : within_cap s hq N e Ξ)
    (ho : between_cap hq ν Ξ) (σ : Fin N ≃ Σ i, GridIdx (sd i))
    (a : Σ i, GridIdx (sd i)) :
    (N:ℝ≥0∞)⁻¹ * ∑ j, ∫⁻ ξ, tailK s r
      (arrayMap hq ξ a, arrayMap hq ξ (σ j)) ∂Ξ ≤
      ENNReal.ofReal e + ∫⁻ p, tailK s r p ∂ν := by
  obtain ⟨i,γ⟩ := a
  let J := fun b => ∫⁻ ξ, tailK s r (arrayMap hq ξ ⟨i,γ⟩, arrayMap hq ξ b) ∂Ξ
  let D := ∫⁻ p, tailK s r p ∂ν
  rw [Equiv.sum_comp σ J, Fintype.sum_sigma J, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    mul_add]
  refine add_le_add (own_tail hs hN hi i γ) ?_
  have hb : (∑ j ∈ Finset.univ.erase i, ∑ α : GridIdx (sd j), J ⟨j,α⟩) ≤
      ∑ _b : Σ j, GridIdx (sd j), D := by
    rw [Fintype.sum_sigma]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (Finset.univ.erase i)) (fun _ _ _ => zero_le))
    exact Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun α _ =>
      other_tail ho ⟨i,γ⟩ ⟨j,α⟩ (Finset.mem_erase.mp hj).1.symm
  refine le_trans (mul_le_mul_right hb _) ?_
  rw [Finset.sum_const, Finset.card_univ, ← Fintype.card_congr σ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc]
  exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _)

#print axioms one_vertex_tail


theorem labelled_tail (hs : 0 < s) (hN : 0 < N) (hi : within_cap s hq N e Ξ)
    (ho : between_cap hq ν Ξ) (σ : Fin N ≃ Σ i, GridIdx (sd i)) :
    ∫⁻ Z, tailCost s r Z ∂(Ξ.map (fun ξ => fun i => arrayMap hq ξ (σ i))) ≤
      ENNReal.ofReal e + ∫⁻ p, tailK s r p ∂ν := by
  let H := fun i j => fun ξ : DataSp d q n sd =>
    tailK s r (arrayMap hq ξ (σ i), arrayMap hq ξ (σ j))
  have hm (i j) : Measurable (H i j) :=
    (tailK_meas s r).comp ((array_vertex_meas hq _).prodMk (array_vertex_meas hq _))
  have hm' (i) : Measurable (fun ξ => ∑ j, H i j ξ) := Finset.measurable_sum _ (fun j _ => hm i j)
  rw [lintegral_map (tailCost_meas s r) (Class.labelled_measurable hq σ)]
  change ∫⁻ ξ, (N:ℝ≥0∞)⁻¹ * ((N:ℝ≥0∞)⁻¹ * ∑ i, ∑ j, H i j ξ) ∂Ξ ≤ _
  have hnt : (N:ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  rw [lintegral_const_mul' _ _ hnt, lintegral_const_mul' _ _ hnt,
    lintegral_finsetSum _ (fun i _ => hm' i), Finset.mul_sum]
  let D := ENNReal.ofReal e + ∫⁻ p, tailK s r p ∂ν
  refine le_trans (mul_le_mul_right (Finset.sum_le_sum (g := fun _ => D) fun i _ => ?_) _) ?_
  · rw [lintegral_finsetSum _ (fun j _ => hm i j)]
    exact one_vertex_tail hs hN hi ho σ (σ i)
  rw [Finset.sum_const, Finset.card_univ,Fintype.card_fin, nsmul_eq_mul,← mul_assoc]
  exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _)

theorem array_tail (hs : 0 < s) (hN : 0 < N) (hi : within_cap s hq N e Ξ)
    (ho : between_cap hq ν Ξ) :
    ∫⁻ Z, tailCost s r Z ∂(arrayLaw hq N Ξ) ≤
      ENNReal.ofReal e + ∫⁻ p, tailK s r p ∂ν := by
  rw [arrayLaw, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  refine le_trans (mul_le_mul_right (Finset.sum_le_sum fun σ _ => labelled_tail hs hN hi ho σ) _) ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
  exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _)

#print axioms array_tail

