module
public import KineticRiesz.Impl.LaneA.WeakControl
public import KineticRiesz.Impl.LaneA.LemEstPicClass
public import KineticRiesz.Impl.LaneA.LemEstPicFix
public import KineticRiesz.Impl.LaneA.CharFlow
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import KineticRiesz.Impl.LaneA.KernelGradBound
public import KineticRiesz.Impl.LaneA.WeightedConsequencesTypes
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal ContDiff
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
open KineticRiesz.Impl.LaneA.Attractive
variable {d : ℕ} {T : ℝ}

variable {μ ν : ℝ → ProbabilityMeasure (Z d)} {G F : ℝ → E d → E d}
variable {t L : ℝ}

open KineticRiesz.LaneA
open scoped NNReal

variable {s CK : ℝ} {K : E d → E d} {w f₀ : Z d → ℝ}
variable {f : ℝ → Z d → ℝ} {Φ : ℝ → Z d → Z d}

variable {R : ℝ} {e : Z d → Z d}

variable {S : ℝ} {b a₁ : ℝ → ℝ}


open LemEstPicClass
variable {B M : ℝ}


structure Trial (T B M : ℝ) (F : ℝ → E d → E d) : Prop where
  cont : ∀ x, ContinuousOn (fun t => F t x) (Icc 0 T)
  reg : ∀ t, ContDiff ℝ 1 (F t)
  size : ∀ t x, ‖F t x‖ ≤ B
  grad : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ B
  lip : ∀ t x y, ‖fderiv ℝ (F t) x - fderiv ℝ (F t) y‖ ≤ M * ‖x-y‖

theorem trial_zero (hB : 0 ≤ B) (hM : 0 ≤ M) : Trial (d:=d) T B M (fun _ _ => 0) :=
  ⟨fun _ => continuousOn_const,fun _ => contDiff_const,fun _ _ => by simpa using hB,
    fun _ _ => by simpa using hB,fun _ x y => by simpa using mul_nonneg hM (norm_nonneg (x-y))⟩

theorem Trial.dif (h : Trial T B M F) (t : ℝ) :
    Differentiable ℝ (F t) := (h.reg _).differentiable one_ne_zero

theorem Trial.lipschitz (h : Trial T B M F) (t : ℝ) : LipschitzWith (Real.toNNReal B) (F t) := by
  apply lipschitzWith_of_nnnorm_fderiv_le (h.dif t)
  intro x
  exact_mod_cast (h.grad t x).trans (Real.le_coe_toNNReal _)

theorem trial_limit {Fn : ℕ → ℝ → E d → E d} (hM : 0 ≤ M)
    (hFn : ∀ n,Trial T B M (Fn n)) (t : ℝ)
    (hconv : ∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, ∀ x, ‖Fn n t x-F t x‖ ≤ ε) :
    ContDiff ℝ 1 (F t) ∧ (∀ x, ‖F t x‖ ≤ B) ∧ (∀ x, ‖fderiv ℝ (F t) x‖ ≤ B) ∧
    ∀ x y, ‖fderiv ℝ (F t) x - fderiv ℝ (F t) y‖ ≤ M * ‖x-y‖ := by
  have huv : TendstoUniformly (fun n => Fn n t) (F t) atTop := by
    rw [← tendstoUniformlyOn_univ]
    apply tendstoUniformlyOn_of_eps
    intro ε hε
    obtain ⟨k,hk⟩ := hconv ε hε
    exact ⟨k,fun n hn x _ => hk n hn x⟩
  have hcau : ∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, ∀ m ≥ k, ∀ x ∈ (univ : Set (E d)),
      ‖fderiv ℝ (Fn n t) x - fderiv ℝ (Fn m t) x‖ ≤ ε := by
    intro ε hε
    obtain ⟨δ,hδ,hint⟩ := interp_small (X := E d) (Y := E d) (M := M+M) (by linarith) hε
    obtain ⟨k,hk⟩ := hconv (δ/2) (half_pos hδ)
    refine ⟨k,fun n hn m hm x _ => ?_⟩
    refine hint (fun y => Fn n t y - Fn m t y)
      (fun y => fderiv ℝ (Fn n t) y - fderiv ℝ (Fn m t) y)
      (fun y => ((hFn n).dif t y).hasFDerivAt.sub ((hFn m).dif t y).hasFDerivAt) ?_ ?_ x
    · intro y
      have h := norm_sub_le_norm_sub_add_norm_sub (Fn n t y) (F t y) (Fn m t y)
      rw [norm_sub_rev (F t y)] at h
      linarith [hk n hn y,hk m hm y]
    · intro z y
      rw [add_mul]
      exact (norm_sub_sub_le _ _ z y).trans (add_le_add ((hFn n).lip t z y) ((hFn m).lip t z y))
  obtain ⟨D,hD,hDu⟩ := unif_lim univ (fun n => fderiv ℝ (Fn n t)) hcau
  have hf (x) : HasFDerivAt (F t) (D x) x :=
    hasFDerivAt_of_tendstoUniformly (f := fun n => Fn n t) (f' := fun n => fderiv ℝ (Fn n t))
      (l := atTop) (tendstoUniformlyOn_univ.mp (tendstoUniformlyOn_of_eps hDu))
      (fun n y => ((hFn n).dif t y).hasFDerivAt) (fun y => huv.tendsto_at y) x
  have he : fderiv ℝ (F t) = D := funext fun x => (hf x).fderiv
  have hl (x y) : ‖D x-D y‖ ≤ M * ‖x-y‖ :=
    lim_norm_sub_le (hD x (mem_univ x)) (hD y (mem_univ y)) (fun n => (hFn n).lip t x y)
  have hl' : LipschitzWith (Real.toNNReal M) D := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm_sub,dist_eq_norm_sub,Real.coe_toNNReal _ hM]
    exact hl x y
  rw [he,contDiff_one_iff_fderiv,he]
  exact ⟨⟨fun x => (hf x).differentiableAt,hl'.continuous⟩,
    fun x => lim_norm_le (huv.tendsto_at x) (fun n => (hFn n).size t x),
    fun x => lim_norm_le (hD x (mem_univ x)) (fun n => (hFn n).grad t x),hl⟩

theorem trial_closed (hT : 0 ≤ T) (hM : 0 ≤ M)
    (Fn : ℕ → ℝ → E d → E d) (F : ℝ → E d → E d) (hFn : ∀ n,Trial T B M (Fn n))
    (hconv : ∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, ∀ t ∈ Icc 0 T, ∀ x, ‖Fn n t x-F t x‖ ≤ ε) :
    ∃ G,Trial T B M G ∧ ∀ t ∈ Icc 0 T, ∀ x, G t x = F t x := by
  have hr (t) := trial_limit (F:=F) hM hFn (clampT T t) (fun ε hε => by
    obtain ⟨k,hk⟩ := hconv ε hε
    exact ⟨k,fun n hn => hk n hn _ (clampT_mem hT _)⟩)
  refine ⟨fun t => F (clampT T t),⟨?_,fun t => (hr t).1,fun t => (hr t).2.1,
    fun t => (hr t).2.2.1,fun t => (hr t).2.2.2⟩,fun t ht x => by simp only [clampT_of_mem ht]⟩
  intro x
  have hco : TendstoUniformlyOn (fun n t => Fn n t x) (fun t => F t x) atTop (Icc 0 T) := by
    apply tendstoUniformlyOn_of_eps
    intro ε hε
    obtain ⟨k,hk⟩ := hconv ε hε
    exact ⟨k,fun n hn t ht => hk n hn t ht x⟩
  exact (hco.continuousOn (Frequently.of_forall fun n => (hFn n).cont x)).congr
    (fun t ht => by simp only [clampT_of_mem ht])

theorem trial_fixed (hT : 0 ≤ T) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (A : (ℝ → E d → E d) → ℝ → E d → E d)
    (ha : ∀ F,Trial T B M F → Trial T B M (A F))
    (hb : ∀ F,Trial T B M F → ∀ G,Trial T B M G → ∀ δ : ℝ, 0 ≤ δ →
      (∀ t ∈ Icc 0 T, ∀ x, ‖F t x-G t x‖ ≤ δ) →
      ∀ t ∈ Icc 0 T, ∀ x, ‖A F t x - A G t x‖ ≤ δ/2) :
    ∃ F,Trial T B M F ∧ ∀ t ∈ Icc 0 T, ∀ x, A F t x = F t x := by
  have hz := trial_zero (d:=d) (T:=T) hB hM
  refine LemEstPicFix.pic_fixed (T:=T) (b:=0) {F | Trial T B M F} A
    (κ := 1/2) (D0:=B) (by norm_num) (by norm_num) hB hz ha ?_ ?_ (trial_closed hT hM)
  · intro F hF G hG δ hδ h t ht x
    simp only [zero_mul, Real.exp_zero, mul_one] at h ⊢
    rw [one_div,inv_mul_eq_div]
    exact hb F hF G hG δ hδ h t ht x
  · intro t _ x
    simpa using (ha _ hz).size t x

end KineticRiesz.Impl.LaneA.WeakEnvelope
