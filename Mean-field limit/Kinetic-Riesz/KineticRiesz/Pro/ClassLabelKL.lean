module
public import KineticRiesz.Pro.ThMainKL
public import KineticRiesz.Impl.LaneG.FailEntLabelMix
public import KineticRiesz.Impl.LaneG.FailEntLabelCount

/-! Entropy of a marginal of the uniform relabelling. Use the cheap
density bound on distinct representative labels and the full projection
bound only on the collisions. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology InformationTheory
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
variable {d n N k m : ℕ}

theorem entropy_of_le {α : Type*} [MeasurableSpace α] {P μ : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] {C : ℝ≥0∞} (hc : C ≠ ⊤) (h : P ≤ C • μ) :
    klDiv P μ ≤ ENNReal.ofReal (Real.log C.toReal) := by
  have hC0 : C ≠ 0 := by
    have := h univ
    simp at this
    exact one_pos.trans_le this |>.ne'
  simpa using (ThMain.ref_shift (P := P) hC0 hc h)

theorem avg_label_bound {ι : Type*} [Fintype ι] [Nonempty ι] (B : Finset ι)
    (P : ι → Measure (Config d k)) [∀ i, IsProbabilityMeasure (P i)]
    (ν : Measure (Config d k)) [IsProbabilityMeasure ν]
    {C D : ℝ≥0∞} (hc : C ≠ ⊤) (hd : D ≠ ⊤)
    (hgood : ∀ i, i ∉ B → P i ≤ C • ν)
    (hbad : ∀ i, P i ≤ D • ν) :
    klDiv ((Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, P i) ν ≤
      ENNReal.ofReal (Real.log C.toReal) +
        ((Fintype.card ι : ℝ≥0∞)⁻¹ * B.card) * ENNReal.ofReal (Real.log D.toReal) := by
  classical
  let c := ENNReal.ofReal (Real.log C.toReal)
  let b := ENNReal.ofReal (Real.log D.toReal)
  have h := klDiv_avg_le ν P Finset.univ Finset.univ_nonempty
  rw [Finset.card_univ] at h
  refine h.trans ?_
  have hh (i) : klDiv (P i) ν ≤ c + (if i ∈ B then b else 0) := by
    split
    · exact (entropy_of_le hd (hbad i)).trans le_add_self
    · rename_i hi
      rw [add_zero]
      exact entropy_of_le hc (hgood i hi)
  refine (mul_le_mul_right (Finset.sum_le_sum (fun i _ => hh i)) _).trans_eq ?_
  have hcard : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, show Finset.univ.filter (fun i => i ∈ B) = B by ext; simp,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul,nsmul_eq_mul, Finset.card_univ, mul_add,
    ← mul_assoc, ENNReal.inv_mul_cancel hcard (ENNReal.natCast_ne_top _), one_mul, ← mul_assoc]

theorem label_entropy (g : Fin N → Fin n) (hk : k ≤ N) (m : ℕ)
    (hfib : ∀ x, (Finset.univ.filter fun y => g y = g x).card ≤ m)
    (P : Measure (Config d N)) [IsProbabilityMeasure P] (ν : Measure (Config d k))
    [IsProbabilityMeasure ν] {C D : ℝ≥0∞} (hc : C ≠ ⊤) (hd : D ≠ ⊤)
    (hgood : ∀ b : Fin k ↪ Fin N, Function.Injective (fun i => g (b i)) →
      P.map (fun Z i => Z (b i)) ≤ C • ν)
    (hbad : ∀ b : Fin k ↪ Fin N, P.map (fun Z i => Z (b i)) ≤ D • ν) :
    ∃ β : ℝ≥0∞, β * ↑(N - 1) ≤ (k:ℝ≥0∞) * k * m ∧
      klDiv (margLE k hk (symmLaw P)) ν ≤ ENNReal.ofReal (Real.log C.toReal) +
        β * ENNReal.ofReal (Real.log D.toReal) := by
  classical
  let ι := Equiv.Perm (Fin N)
  let b (σ : ι) : Fin k ↪ Fin N := ⟨fun i => σ (Fin.castLE hk i),
    σ.injective.comp (Fin.castLE_injective hk)⟩
  let B := Finset.univ.filter fun σ : Equiv.Perm (Fin N) =>
    ∃ a b : Fin k, a ≠ b ∧ g (σ (Fin.castLE hk a)) = g (σ (Fin.castLE hk b))
  refine ⟨(Fintype.card ι : ℝ≥0∞)⁻¹ * B.card, ?_, ?_⟩
  · have hc₁ : B.card * (N-1) ≤ k*k*m*Fintype.card ι := by
      refine (card_repeated_mul_le g m hfib k hk).trans ?_
      simp only [ι,Fintype.card_perm,Fintype.card_fin]
      gcongr; omega
    have hcast : (B.card:ℝ≥0∞) * ↑(N-1) ≤ k*k*m*(Fintype.card ι : ℝ≥0∞) := by exact_mod_cast hc₁
    have hcard : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [mul_assoc]
    refine (mul_le_mul_right hcast _).trans_eq ?_
    rw [mul_comm _ (Fintype.card ι : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel hcard
      (ENNReal.natCast_ne_top _),one_mul]
  · let P' (σ : ι) := P.map (fun Z i => Z (b σ i))
    have hP' (σ) : IsProbabilityMeasure (P' σ) :=
      (Measure.isProbabilityMeasure_map_iff (show Measurable (fun Z : Config d N => fun j => Z (b σ j)) from measurable_pi_iff.mpr fun _ => measurable_pi_apply _).aemeasurable).2 inferInstance
    rw [margLE_symmLaw, Finset.card_univ]
    refine avg_label_bound B P' ν hc hd (fun σ hσ => hgood (b σ) ?_) (fun σ => hbad (b σ))
    intro i j hij
    exact of_not_not fun h => hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,j,h,hij⟩)

end KineticRiesz.Pro.Class
