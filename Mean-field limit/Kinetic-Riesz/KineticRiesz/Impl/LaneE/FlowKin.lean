module

public import KineticRiesz.Impl.LaneE.FlowFinLip

/-!
# B2 / O1 (kinetic field): the field `V(t, (x, v)) = (v, E_t(x))` inherits order, bounds and top Lipschitz

For a force field `E : ℝ → P → P` (`P` any normed space; in B2, `P = Pos d`, and `P × P = Phase d` with the max
norm), set `kinV E t (x, v) = (v, E t x)`. Then:
- `IsJCn n E → IsJCn n (kinV E)`;
- `HasDBn n Cs E → HasDBn n (fun j => 1 + Cs j) (kinV E)`;
- `TopLip n L E → TopLip n L (kinV E)` when `2 ≤ n` and `0 ≤ L`.

So `flow_contDiff_fin` and `flow_topLip` apply to the characteristic flow of `E`. The backward flow is the
same statement for the reversed field.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.FlowFin

open Set KineticRiesz.LaneA.LocalFlow
open scoped ContDiff

section Kin

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The kinetic (characteristic) field of a force field `E`. -/
def kinV (E : ℝ → P → P) (t : ℝ) (p : P × P) : P × P := (p.2, E t p.1)

/-- The free-streaming part `(x, v) ↦ (v, 0)`. -/
noncomputable def kinL0 : P × P →L[ℝ] P × P :=
  (ContinuousLinearMap.inl ℝ P P).comp (ContinuousLinearMap.snd ℝ P P)

theorem kinV_eq (E : ℝ → P → P) :
    kinV E = fun t p => kinL0 p +
      ContinuousLinearMap.inr ℝ P P (E t (ContinuousLinearMap.fst ℝ P P p)) := by
  funext t p
  simp [kinV, kinL0]

theorem norm_kinL0_le : ‖(kinL0 : P × P →L[ℝ] P × P)‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (ContinuousLinearMap.norm_inl_le_one ℝ _ _) (ContinuousLinearMap.norm_snd_le ℝ _ _)
      (norm_nonneg _) zero_le_one).trans (by norm_num))

theorem iteratedFDeriv_kinL0_eq_zero {j : ℕ} (hj : 2 ≤ j) (p : P × P) :
    iteratedFDeriv ℝ j (kinL0 : P × P →L[ℝ] P × P) p = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 + 1 := ⟨j - 2, by omega⟩
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
  have hfd : fderiv ℝ (kinL0 : P × P →L[ℝ] P × P) = fun _ => kinL0 := by
    funext y; exact ContinuousLinearMap.fderiv _
  rw [show (fun y => fderiv ℝ (kinL0 : P × P →L[ℝ] P × P) y) =
    fderiv ℝ (kinL0 : P × P →L[ℝ] P × P) from rfl, hfd, iteratedFDeriv_const_of_ne (by omega)]
  simp

theorem norm_iteratedFDeriv_kinL0_le {j : ℕ} (hj : 1 ≤ j) (p : P × P) :
    ‖iteratedFDeriv ℝ j (kinL0 : P × P →L[ℝ] P × P) p‖ ≤ 1 := by
  rcases Nat.lt_or_ge j 2 with h | h
  · obtain rfl : j = 1 := by omega
    rw [← norm_fderiv_eq_norm_iteratedFDeriv_one', ContinuousLinearMap.fderiv]
    exact norm_kinL0_le
  · rw [iteratedFDeriv_kinL0_eq_zero h, norm_zero]; exact zero_le_one

theorem isJCn_kinV {n : ℕ} {E : ℝ → P → P} (hE : IsJCn n E) : IsJCn n (kinV E) := by
  rw [kinV_eq]
  exact isJCn_add (isJCn_const (kinL0 : P × P →L[ℝ] P × P).contDiff)
    (isJCn_clm_comp _ (isJCn_comp_clm _ hE))

theorem iteratedFDeriv_kinV {n : ℕ} {E : ℝ → P → P} (hE : IsJCn n E) {j : ℕ} (hj : j ≤ n)
    (t : ℝ) (p : P × P) :
    iteratedFDeriv ℝ j (kinV E t) p = iteratedFDeriv ℝ j (kinL0 : P × P →L[ℝ] P × P) p +
      iteratedFDeriv ℝ j (fun q => ContinuousLinearMap.inr ℝ P P
        (E t (ContinuousLinearMap.fst ℝ P P q))) p := by
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hj
  have h2 : ContDiff ℝ n (fun q : P × P => ContinuousLinearMap.inr ℝ P P
      (E t (ContinuousLinearMap.fst ℝ P P q))) :=
    (ContinuousLinearMap.inr ℝ P P).contDiff.comp ((hE.1 t).comp (ContinuousLinearMap.fst ℝ P P).contDiff)
  have hadd := iteratedFDeriv_add_apply (x := p) (i := j)
    (((kinL0 : P × P →L[ℝ] P × P).contDiff (n := j)).contDiffAt) (h2.contDiffAt.of_le hj')
  simp only [Pi.add_def] at hadd
  rw [show kinV E t = fun q => kinL0 q + ContinuousLinearMap.inr ℝ P P
    (E t (ContinuousLinearMap.fst ℝ P P q)) by rw [kinV_eq], hadd]

theorem norm_iteratedFDeriv_inr_fst_le {n : ℕ} {E : ℝ → P → P} (hE : IsJCn n E) {j : ℕ}
    (hj : j ≤ n) (t : ℝ) (p : P × P) :
    ‖iteratedFDeriv ℝ j (fun q => ContinuousLinearMap.inr ℝ P P
      (E t (ContinuousLinearMap.fst ℝ P P q))) p‖ ≤
      ‖iteratedFDeriv ℝ j (E t) (ContinuousLinearMap.fst ℝ P P p)‖ := by
  set fs := ContinuousLinearMap.fst ℝ P P
  set ir := ContinuousLinearMap.inr ℝ P P
  have hg : ContDiff ℝ n (fun q => E t (fs q)) := (hE.1 t).comp fs.contDiff
  have h1 := norm_iteratedFDeriv_clm_comp_le (g := fun q => E t (fs q)) ir
    (ContinuousLinearMap.norm_inr_le_one ℝ _ _) hg hj p
  have h2 := norm_iteratedFDeriv_comp_clm_le (g := E t) fs (ContinuousLinearMap.norm_fst_le ℝ _ _)
    (hE.1 t) hj p
  exact h1.trans h2

theorem hasDBn_kinV {n : ℕ} {E : ℝ → P → P} (hE : IsJCn n E) {Cs : ℕ → ℝ} (hb : HasDBn n Cs E) :
    HasDBn n (fun j => 1 + Cs j) (kinV E) := by
  intro j hj hjn t p
  rw [iteratedFDeriv_kinV hE hjn]
  refine (norm_add_le _ _).trans (add_le_add (norm_iteratedFDeriv_kinL0_le hj p) ?_)
  exact (norm_iteratedFDeriv_inr_fst_le hE hjn t p).trans (hb j hj hjn t _)

theorem topLip_kinV {n : ℕ} (hn : 2 ≤ n) {E : ℝ → P → P} (hE : IsJCn n E) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : TopLip n L E) : TopLip n L (kinV E) := by
  intro t p p'
  rw [iteratedFDeriv_kinV hE le_rfl, iteratedFDeriv_kinV hE le_rfl,
    iteratedFDeriv_kinL0_eq_zero hn, iteratedFDeriv_kinL0_eq_zero hn, zero_add, zero_add]
  set fs := ContinuousLinearMap.fst ℝ P P
  set ir := ContinuousLinearMap.inr ℝ P P
  set e := p - p' with he
  have hF : ContDiff ℝ n (fun q => ir (E t (fs q))) := ir.contDiff.comp ((hE.1 t).comp fs.contDiff)
  have hpp : p = p' + e := by rw [he]; abel
  rw [hpp, ← iteratedFDeriv_shift_sub hF e p']
  have hfun : (fun y => ir (E t (fs (y + e))) - ir (E t (fs y))) =
      fun y => ir ((fun w => E t (w + fs e) - E t w) (fs y)) := by
    funext y; simp [map_add, map_sub]
  rw [hfun]
  have hg : ContDiff ℝ n (fun w => E t (w + fs e) - E t w) :=
    ((hE.1 t).comp (contDiff_id.add contDiff_const)).sub (hE.1 t)
  have h1 := norm_iteratedFDeriv_clm_comp_le (g := fun y => (fun w => E t (w + fs e) - E t w) (fs y))
    ir (ContinuousLinearMap.norm_inr_le_one ℝ _ _) (hg.comp fs.contDiff) le_rfl p'
  have h2 := norm_iteratedFDeriv_comp_clm_le (g := fun w => E t (w + fs e) - E t w) fs
    (ContinuousLinearMap.norm_fst_le ℝ _ _) hg le_rfl p'
  refine h1.trans (h2.trans ?_)
  rw [iteratedFDeriv_shift_sub (hE.1 t)]
  refine (hL t _ _).trans ?_
  rw [add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left ((fs.le_opNorm e).trans
    (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ _ _))) hL0

end Kin

end KineticRiesz.Impl.LaneE.FlowFin
