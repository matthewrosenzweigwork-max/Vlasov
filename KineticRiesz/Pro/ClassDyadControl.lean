module

public import KineticRiesz.Pro.ClassPairControl

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class


variable {E : Type*} [MeasurableSpace E] {n : ℕ} {b p a C ξ ζ : ℝ}

theorem statSum_split (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (U : ℕ → Fin n → Fin n → E → E → ℝ) (x : Fin n → E) :
    statSum S U x = statSum (S.filter P) U x + statSum (S.filter (fun k => ¬ P k)) U x := by
  unfold statSum ustatNonident
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun p _ =>
    (Finset.sum_filter_add_sum_filter_not S P (fun k => U k p.1 p.2 (x p.1) (x p.2))).symm)

/-- The retained part is clipped using lem:mom. The omitted part uses
orthogonality, without needing any supremum estimate at the small scales. -/
theorem dyad_control (E : Type*) [MeasurableSpace E] (hb : 0 < b)
    (hp : 0 < p) (ha : 0 ≤ a) (hζ : 0 < ζ) (hζa : ζ*a < 1)
    (hC : 0 < C) (hξ : ξ ≤ ζ*(p/2)) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
      ∀ᶠ n : ℕ in atTop, ∀ (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
      (U : ℕ → Fin n → Fin n → E → E → ℝ), DyadData μ U b p a C →
      ∀ (S : Finset ℕ), Controlled (Measure.pi μ) (fun x => |statSum S U x|) c A ((n:ℝ)^(-ξ)) := by
  obtain ⟨D,L,ε,hD,_,hε,h⟩ := retained_data E hb hp ha hζ hζa hC
  obtain ⟨c,A,hc,hA,hpair⟩ := pair_control E (L := L) ξ (mul_pos hD (Real.rpow_pos_of_pos hb (p/2))) hε
  obtain ⟨G,hG,hsmall⟩ := small_dyad_control E (a := a) hb hp hC
  refine ⟨min c c / 2, A+G,by positivity,by positivity,?_⟩
  filter_upwards [h,hpair,eventually_ge_atTop 1] with n hn hp' hn'
  intro μ _ U hU S
  let P : ℕ → Prop := fun k => (n:ℝ)^(-ζ) ≤ b / 2 ^ k
  classical
  have h1 : Controlled (Measure.pi μ) (fun x => |statSum (S.filter P) U x|) c A ((n:ℝ)^(-ξ)) := by
    apply hp' μ _
    exact hn μ U hU (S.filter P) b hb.le fun k hk => ⟨(Finset.mem_filter.mp hk).2,
      div_le_self hb.le (one_le_pow₀ (by norm_num))⟩
  have h2 := hsmall n hn' μ U hU (S.filter (fun k => ¬ P k)) ζ ξ c hξ
    (fun k hk => le_of_not_ge (Finset.mem_filter.mp hk).2)
  refine (h1.add h2 hA.le hG.le (by positivity)).mono ?_ le_rfl le_rfl (by positivity)
  intro x
  rw [statSum_split S P U x]
  exact abs_add_le _ _

end KineticRiesz.Pro.Class
