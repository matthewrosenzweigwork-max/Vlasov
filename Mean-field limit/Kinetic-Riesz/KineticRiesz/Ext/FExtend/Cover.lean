module
public import KineticRiesz.Ext.FExtend.Algebra

/-! A countable cover by product cutoffs. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped BoundedContinuousFunction
namespace KineticRiesz.Pro.Fluct.Ext
variable {m : ℕ} {H : Type} [PseudoMetricSpace H] [SecondCountableTopology H]
local notation "X" => (Fin m → H)
local notation "Tests" => (Fin m → H →ᵇ ℝ)

theorem bump (a : H) {r : ℝ} (hr : 0 < r) :
    ∃ f : H →ᵇ ℝ, (∀ x, f x ∈ Icc 0 1) ∧ (∀ x, dist x a < r/2 → f x = 1) ∧
      (∀ x, r ≤ dist x a → f x = 0) := by
  let g : C(H, ℝ) := ⟨fun x => max 0 (min 1 (2 - 2 * dist x a / r)), by fun_prop⟩
  have hg (x : H) : g x ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have hb (x y : H) : dist (g x) (g y) ≤ 1 := by
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [(hg x).1,(hg x).2,(hg y).1,(hg y).2]
  refine ⟨BoundedContinuousFunction.mkOfBound g 1 hb,hg,?_,?_⟩
  · intro x hx
    change max 0 (min 1 (2 - 2 * dist x a / r)) = (1:ℝ)
    have hl : 2 * dist x a / r ≤ 1 := (div_le_iff₀ hr).mpr (by linarith)
    rw [min_eq_left (by linarith),max_eq_right zero_le_one]
  intro x hx
  change max 0 (min 1 (2 - 2 * dist x a / r)) = (0:ℝ)
  have hl : 2 ≤ 2 * dist x a / r := (le_div_iff₀ hr).mpr (by linarith)
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem prod_bump (a : X) {r : ℝ} (hr : 0 < r) :
    ∃ w : Tests, (∀ x, eval w x ∈ Icc 0 1) ∧ (∀ x ∈ ball a (r/2), eval w x = 1) ∧
      (∀ x, eval w x ≠ 0 → dist x a < r) := by
  choose w hw ho hz using fun i => bump (a i) hr
  refine ⟨w,fun x => ?_,fun x hx => ?_,fun x hx => ?_⟩
  · exact ⟨Finset.prod_nonneg fun i _ => (hw i _).1,
      Finset.prod_le_one₀ (fun i _ => (hw i _).1) (fun i _ => (hw i _).2)⟩
  · exact Finset.prod_eq_one fun i _ => ho i _ ((dist_pi_lt_iff (half_pos hr)).mp hx i)
  refine (dist_pi_lt_iff hr).mpr fun i => ?_
  by_contra! hi
  exact hx (Finset.prod_eq_zero (Finset.mem_univ i) (hz i _ hi))

theorem countable_cutoffs [Nonempty X] (φ : X →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : ℕ → Tests) (c : ℕ → ℝ),
      (∀ n x, eval (w n) x ∈ Icc 0 1) ∧
      (∀ n x, eval (w n) x ≠ 0 → |φ x - c n| ≤ ε) ∧
      (∀ x, ∃ n, eval (w n) x = 1) := by
  have hr (a : X) : ∃ r : ℝ, 0 < r ∧ ∀ x : X, dist x a < r → dist (φ x) (φ a) < ε :=
    Metric.continuousAt_iff.mp (φ.continuous.continuousAt (x := a)) ε hε
  choose r hr1 hosc using hr
  choose W hW hW1 hW2 using fun a => prod_bump a (hr1 a)
  let U := fun a : X => ball a (r a/2)
  have hcv : univ ⊆ ⋃ a, U a := fun x _ =>
    mem_iUnion.mpr ⟨x,mem_ball_self (half_pos (hr1 x))⟩
  obtain ⟨s,hs,hcover⟩ := isLindelof_univ.elim_countable_subcover U (fun _ => isOpen_ball) hcv
  have hne : s.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨a,ha,_⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
    exact ⟨a,ha⟩
  obtain ⟨a,ha⟩ := hs.exists_eq_range hne
  refine ⟨fun n => W (a n),fun n => φ (a n),fun n => hW _,?_,?_⟩
  · intro n x h
    rw [← Real.dist_eq]
    exact (hosc _ x (hW2 _ x h)).le
  intro x
  obtain ⟨y,hy,hx⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
  rw [ha] at hy
  obtain ⟨n,rfl⟩ := hy
  exact ⟨n,hW1 _ _ hx⟩

#print axioms countable_cutoffs
end KineticRiesz.Pro.Fluct.Ext
