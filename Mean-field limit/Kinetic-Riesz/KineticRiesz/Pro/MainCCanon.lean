module
public import KineticRiesz.Pro.MainCScoreSum
public import KineticRiesz.Pro.MainCFixedPath
public import KineticRiesz.Pro.MainCBounded
public import KineticRiesz.Pro.MainCJActual
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.Normed.Group.Tannery


set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneC.PairFlow
open Metric

variable {s CK e a' c₀ c₁ c₂ κ p ξ γ : ℝ}

noncomputable def canon (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (e c₀ κ a' h₀ : ℝ) (f a : ℝ → Phase d → ℝ) (T : ℝ≥0)
    (Q : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d)
    (N n : ℕ) (t : ℝ) (z y : Phase d) : ℝ :=
  let r := (2 : ℝ) ^ (-(n : ℝ))
  let b := bb d e κ N r
  let l := lam d e κ N r
  let h := h₀ * r ^ a'
  let cut := inRange1 N c₀ r
  let μ := fun t => densMeas (f t)
  let P := project μ (B K χ ψ f a r b l h cut (Q N n))
  scoreA K χ ψ e r f a T t z y + project μ (A K χ ψ f a r b l h cut (Q N n)) (t,z,y) -
    (((N:ℝ)-2)/((N:ℝ)-1)) * weakJ K f P t z y

noncomputable def activeCanon (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (e c₀ c₁ κ a' h₀ : ℝ) (f a : ℝ → Phase d → ℝ) (T : ℝ≥0)
    (Q : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d)
    (i N₀ N n : ℕ) : ℝ → Phase d → Phase d → ℝ :=
  if n ∈ kept i N₀ N c₁ then canon K χ ψ e c₀ κ a' h₀ f a T Q N n else 0

section
variable {μ : Measure (Phase d)} [IsProbabilityMeasure μ] {X Y : Phase d → Phase d → ℝ}

theorem center_zero : IsCentered μ μ (fun _ _ => (0:ℝ)) := by
  refine ⟨integrable_const 0, ?_, ?_⟩ <;> simp

theorem center_add (hx : IsCentered μ μ X) (hy : IsCentered μ μ Y) :
    IsCentered μ μ (fun z y => X z y + Y z y) := by
  refine ⟨hx.1.add hy.1, ?_, ?_⟩
  · filter_upwards [hx.2.1,hy.2.1,hx.1.prod_right_ae,hy.1.prod_right_ae] with x h1 h2 h3 h4
    have h3' : Integrable (X x) μ := h3
    have h4' : Integrable (Y x) μ := h4
    rw [integral_add h3' h4',h1,h2,add_zero]
  · filter_upwards [hx.2.2,hy.2.2,hx.1.prod_left_ae,hy.1.prod_left_ae] with y h1 h2 h3 h4
    have h3' : Integrable (fun x => X x y) μ := h3
    have h4' : Integrable (fun x => Y x y) μ := h4
    rw [integral_add h3' h4',h1,h2,add_zero]

omit [IsProbabilityMeasure μ] in
theorem center_mul (a : ℝ) (hx : IsCentered μ μ X) :
    IsCentered μ μ (fun z y => a * X z y) := by
  refine ⟨hx.1.const_mul a, ?_, ?_⟩
  · filter_upwards [hx.2.1] with x h
    rw [integral_const_mul,h,mul_zero]
  · filter_upwards [hx.2.2] with y h
    rw [integral_const_mul,h,mul_zero]

theorem center_sum {S : Finset ℕ} {W : ℕ → Phase d → Phase d → ℝ}
    (hW : ∀ j ∈ S, IsCentered μ μ (W j)) :
    IsCentered μ μ (fun x y => ∑ j ∈ S, W j x y) := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (center_zero (μ := μ))
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact center_add (hW j (Finset.mem_insert_self _ _))
      (ih (fun i hi => hW i (Finset.mem_insert_of_mem hi)))

end

theorem canon_ratio (hN : 2 ≤ N) : (((N:ℝ)-2)/((N:ℝ)-1)) ∈ Icc (0:ℝ) 1 := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨div_nonneg (by linarith) (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩

theorem canon_ratio_tendsto : Tendsto (fun N : ℕ => ((N:ℝ)-2)/((N:ℝ)-1)) atTop (𝓝 1) := by
  have h : Tendsto (fun N : ℕ => 1 - ((N:ℝ)-1)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub n_inv_tendsto
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (N:ℝ)-1 ≠ 0 := by linarith
  field_simp
  ring

#print axioms center_sum
#print axioms canon_ratio_tendsto
end KineticRiesz.Pro.MainC
