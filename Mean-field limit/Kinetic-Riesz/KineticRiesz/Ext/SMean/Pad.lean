module
public import KineticRiesz.Ext.KRFluct.Transfer
public import KineticRiesz.Ext.KRField.CLT
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct

variable {d k : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
local notation "I" => Icc (0:ℝ) T

theorem extend_cost (G : (n : ℕ) → I → Config d (k+n) → ℝ)
    (hm : ∀ n, Measurable (Function.uncurry (G n))) (hp : ∀ n t Z, 0 ≤ G n t Z) :
    ∃ H : (N : ℕ) → I → Config d N → ℝ, (∀ n, H (k+n) = G n) ∧
      (∀ N, Measurable (Function.uncurry (H N))) ∧ (∀ N t Z, 0 ≤ H N t Z) := by
  have hx (N : ℕ) : ∃ X : I → Config d N → ℝ,
      (∀ n, k+n = N → HEq X (G n)) ∧ Measurable (Function.uncurry X) ∧ (∀ t Z, 0 ≤ X t Z) := by
    by_cases h : k ≤ N
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨G n,fun m hmn => ?_,hm n,hp n⟩
      rw [Nat.add_left_cancel hmn]
    · exact ⟨fun _ _ => 0,fun n hn => (h (by omega)).elim,measurable_const,fun _ _ => le_rfl⟩
  choose H hH hm' hp' using hx
  exact ⟨H,fun n => eq_of_heq (hH (k+n) n rfl),hm',hp'⟩

theorem padded_limit {α : Type*} [TopologicalSpace α] {L : α} {X : ℕ → α} :
    Tendsto X atTop (𝓝 L) ↔ Tendsto (fun n => X (k+n)) atTop (𝓝 L) := by
  simp only [Nat.add_comm k]
  exact (tendsto_add_atTop_iff_nat k).symm

theorem cost_first {μ : Measure (Config d k)} {G : Config d k → ℝ}
    (hm : Measurable G) (hp : ∀ Z, 0 ≤ G Z) :
    ∫⁻ Z, ENNReal.ofReal (G Z) ∂μ = eLpNorm G 1 μ := by
  rw [eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable]
  exact lintegral_congr fun Z => (Real.enorm_eq_ofReal (hp Z)).symm
end KineticRiesz.Pro.Tagged
