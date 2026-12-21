module

public import KineticRiesz.Impl.LaneZ.Packet.ParamIntFin
public import KineticRiesz.Impl.LaneN.Packet.Section0c
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The causal Neumann series for the packet propagator
We integrate on the full time square. The kernel vanishes above the diagonal,
so the phase derivatives can be estimated with the same scalar majorant at
every Picard step. The factor max (t - u) 0 is retained through the series. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Propagator
open MeasureTheory Set Filter KineticRiesz.Impl.LaneN.Packet KineticRiesz.Impl.LaneZ.Packet
open scoped ContDiff

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Type} [NormedRing A] [NormedAlgebra ℝ A]

theorem reparam {f : X → P → A} (hf : JCn 2 f) {g : Y → X} (hg : Continuous g) :
    JCn 2 (fun y => f (g y)) :=
  ⟨fun _ => hf.1 _, fun j hj => (hf.2 j hj).comp ((hg.comp continuous_fst).prodMk continuous_snd)⟩

theorem jcProd {f g : X → P → A} (hf : JCn 2 f) (hg : JCn 2 g) :
    JCn 2 (fun x p => f x p * g x p) := by
  have hm : JCn 2 (fun _ : X => fun q : A × A => q.1 * q.2) := by
    have hc : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) (fun q : A × A => q.1 * q.2) :=
      contDiff_fst.mul contDiff_snd
    exact ⟨fun _ => hc, fun j hj =>
      (hc.continuous_iteratedFDeriv (by exact_mod_cast hj)).comp continuous_snd⟩
  have hh : JCn 2 (fun x p => (f x p, g x p)) := by
    refine ⟨fun x => (hf.1 x).prodMk (hg.1 x), fun j hj => ?_⟩
    refine ((ContinuousMultilinearMap.prodL ℝ (fun _ : Fin j => P) A A).continuous.comp
      ((hf.2 j hj).prodMk (hg.2 j hj))).congr fun p => ?_
    simp only [Function.comp_apply]
    rw [iteratedFDeriv_prodMk (hf.1 p.1).contDiffAt (hg.1 p.1).contDiffAt (by exact_mod_cast hj)]
    rfl
  exact hm.comp hh

theorem jcScale {f : X → P → A} (hf : JCn 2 f) {w : X → ℝ} (hw : Continuous w) :
    JCn 2 (fun x p => w x • f x p) := by
  refine ⟨fun x => (hf.1 x).const_smul _, fun j hj => ?_⟩
  refine ((hw.comp continuous_fst).smul (hf.2 j hj)).congr fun q => ?_
  exact (iteratedFDeriv_const_smul_apply' ((hf.1 q.1).of_le
    (by exact_mod_cast hj : (j : WithTop ℕ∞) ≤ ((2 : ℕ) : WithTop ℕ∞))).contDiffAt).symm

theorem jcIntegral [ProperSpace P] [CompleteSpace A] {f : X × ℝ → P → A}
    (hf : JCn 2 f) (T : ℝ) :
    JCn 2 (fun x p => ∫ v in (0 : ℝ)..T, f (x,v) p) ∧
    ∀ x (j : ℕ), j ≤ 2 → ∀ p, iteratedFDeriv ℝ j (fun y => ∫ v in (0 : ℝ)..T, f (x,v) y) p =
      ∫ v in (0 : ℝ)..T, iteratedFDeriv ℝ j (f (x,v)) p := by
  have h (x : X) (j : ℕ) (hj : j ≤ 2) :=
    iteratedFDeriv_integral_param_fin (E := P) 0 T j (G := fun v => f (x,v))
      (fun v => (hf.1 _).of_le (by exact_mod_cast hj)) (fun i hi => (hf.2 i (hi.trans hj)).comp
        ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
  refine ⟨⟨fun x => (h x 2 le_rfl).1, fun j hj => ?_⟩, fun x j hj p => congrFun (h x j hj).2 p⟩
  have hc : Continuous (fun q : (X × P) × ℝ => iteratedFDeriv ℝ j (f (q.1.1,q.2)) q.1.2) :=
    (hf.2 j hj).comp ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd)
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun (q : X × P) (v : ℝ) => iteratedFDeriv ℝ j (f (q.1,v)) q.2) hc 0 T).congr fun q => ?_
  exact (congrFun (h q.1 j hj).2 q.2).symm

theorem product_bound {a b : ℝ} {f g : P → A} (hf : CkBOn 2 a f) (hg : CkBOn 2 b g)
    (j : ℕ) (hj : j ≤ 2) (p : P) :
    ‖iteratedFDeriv ℝ j (fun y => f y * g y) p‖ ≤ 4 * a * b := by
  have ha := (norm_nonneg _).trans (hf.2 0 (by decide) p)
  have hb := (norm_nonneg _).trans (hg.2 0 (by decide) p)
  refine (norm_iteratedFDeriv_mul_le hf.1 hg.1 p (by exact_mod_cast hj
    : (j : WithTop ℕ∞) ≤ ((2 : ℕ) : WithTop ℕ∞))).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * a * b := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.2 i (by omega) p) (Nat.cast_nonneg _))
        (hg.2 _ (by omega) p) (norm_nonneg _) (by positivity)
    _ ≤ 4 * a * b := by
      interval_cases j <;> norm_num [Finset.sum_range_succ, Nat.choose] <;> nlinarith

end

def delay (T t u : ℝ) := max (clampI T t - clampI T u) 0

theorem delay_nonneg (T t u : ℝ) : 0 ≤ delay T t u := le_max_right _ _

theorem delay_le {T : ℝ} (hT : 0 ≤ T) (h1 : T ≤ 1) (t u : ℝ) : delay T t u ≤ 1 :=
  max_le ((sub_le_self _ (clampI_mem hT u).1).trans ((clampI_mem hT t).2.trans h1)) zero_le_one

theorem delay_cont (T : ℝ) : Continuous (fun q : ℝ × ℝ => delay T q.1 q.2) :=
  (((continuous_clampI T).comp continuous_fst).sub
    ((continuous_clampI T).comp continuous_snd)).max continuous_const

abbrev Kernel (P V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ℝ × ℝ → P → (V →L[ℝ] V)

def term (T : ℝ) (K : Kernel P V) : ℕ → Kernel P V
  | 0 => fun q _ => delay T q.1 q.2 • (1 : V →L[ℝ] V)
  | n+1 => fun q p => ∫ v in (0 : ℝ)..T, K (q.1,v) p * term T K n (v,q.2) p

structure Control (T : ℝ) (K : Kernel P V) (b : ℝ → ℝ) : Prop where
  lo : 0 ≤ T
  hi : T ≤ 1
  reg : JCn 2 K
  maj : ∀ t v, v ∈ Icc (0 : ℝ) T → CkBOn 2 (b v) (K (t,v))
  causal : ∀ t v, clampI T t ≤ clampI T v → ∀ p, K (t,v) p = 0
  int : IntervalIntegrable b volume 0 T
  small : (∫ v in (0 : ℝ)..T, b v) ≤ 1 / 8

variable [ProperSpace P] {T : ℝ} {K : Kernel P V} {b : ℝ → ℝ}

omit [CompleteSpace V] [ProperSpace P] in
theorem term_base (T : ℝ) (K : Kernel P V) :
    JCn 2 (term T K 0) := by
  have hc : JCn 2 (fun _ : ℝ × ℝ => fun _ : P => (1 : V →L[ℝ] V)) := by
    have hd : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) (fun _ : P => (1 : V →L[ℝ] V)) := contDiff_const
    exact ⟨fun _ => hd, fun j hj =>
      (hd.continuous_iteratedFDeriv (by exact_mod_cast hj)).comp continuous_snd⟩
  rw [term]
  exact jcScale hc (delay_cont T)

theorem term_estimate (h : Control T K b) (n : ℕ) :
    JCn 2 (term T K n) ∧ ∀ t u, CkBOn 2 ((1/2 : ℝ)^n * delay T t u) (term T K n (t,u)) := by
  induction n with
  | zero =>
    refine ⟨term_base T K, fun t u => ⟨(term_base T K).1 _, fun j hj p => ?_⟩⟩
    rw [pow_zero, one_mul, term]
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (delay_nonneg _ _ _)]
      exact mul_le_of_le_one_right (delay_nonneg _ _ _) (ContinuousLinearMap.opNorm_le_bound _
        zero_le_one (fun x => by simp))
    | succ j => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; exact delay_nonneg _ _ _
  | succ n ih =>
    have hh : JCn 2 (fun r : (ℝ × ℝ) × ℝ => fun p : P => K (r.1.1,r.2) p * term T K n (r.2,r.1.2) p) :=
      jcProd (reparam h.reg (continuous_fst.fst.prodMk continuous_snd))
        (reparam ih.1 (continuous_snd.prodMk continuous_fst.snd))
    obtain ⟨hc, he⟩ := jcIntegral hh T
    rw [term]
    refine ⟨hc, fun t u => ⟨hc.1 _, fun j hj p => ?_⟩⟩
    rw [he (t,u) j hj p]
    let c : ℝ := (1/2 : ℝ)^n * delay T t u
    have hcn : 0 ≤ c := mul_nonneg (by positivity) (delay_nonneg _ _ _)
    have est (v : ℝ) (hv : v ∈ Icc (0 : ℝ) T) :
        ‖iteratedFDeriv ℝ j (fun y => K (t,v) y * term T K n (v,u) y) p‖ ≤ b v * (4*c) := by
      have hn := (norm_nonneg _).trans ((h.maj t v hv).2 0 (by decide) p)
      rcases le_total (clampI T t) (clampI T v) with htv|hvt
      · simp only [h.causal t v htv, zero_mul]
        cases j with
        | zero => rw [norm_iteratedFDeriv_zero, norm_zero]; positivity
        | succ j => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; positivity
      · refine (product_bound (h.maj t v hv) (ih.2 v u) j hj p).trans ?_
        rw [show b v * (4*c) = 4 * b v * c by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (max_le_max (sub_le_sub hvt le_rfl) le_rfl) (by positivity)) (by positivity)
    refine (intervalIntegral.norm_integral_le_of_norm_le h.lo
      (g := fun v => b v * (4*c)) (μ := volume)
      (Eventually.of_forall fun v hv => est v ⟨hv.1.le,hv.2⟩) (h.int.mul_const _)).trans ?_
    rw [intervalIntegral.integral_mul_const, pow_succ]
    refine (mul_le_mul_of_nonneg_right h.small (by positivity : 0 ≤ 4*c)).trans ?_
    unfold c
    exact le_of_eq (by ring)

def resolvent (T : ℝ) (K : Kernel P V) : Kernel P V :=
  fun q p => ∑' n, term T K n q p

theorem sum_d (h : Control T K b) (t u : ℝ) :
    CkBOn 2 (2 * delay T t u) (resolvent T K (t,u)) ∧
    ∀ j ≤ 2, ∀ p, iteratedFDeriv ℝ j (resolvent T K (t,u)) p =
      ∑' n, iteratedFDeriv ℝ j (term T K n (t,u)) p := by
  have hs : ∀ n, ContDiff ℝ ((2 : ℕ∞) : WithTop ℕ∞) (term T K n (t,u)) := by
    intro n
    simpa using ((term_estimate h n).2 t u).1
  let w : ℕ → ℕ → ℝ := fun _ n => (1/2 : ℝ)^n * delay T t u
  have hw : ∀ j : ℕ, (j : ℕ∞) ≤ 2 → Summable (w j) := fun _ _ =>
    summable_geometric_two.mul_right _
  have hb (j n : ℕ) (p : P) (hj : (j : ℕ∞) ≤ 2) :
      ‖iteratedFDeriv ℝ j (term T K n (t,u)) p‖ ≤ w j n :=
    ((term_estimate h n).2 t u).2 j (by exact_mod_cast hj) p
  refine ⟨⟨?_, fun j hj p => ?_⟩, fun j hj p =>
    iteratedFDeriv_tsum_apply hs hw hb (by exact_mod_cast hj) p⟩
  · unfold resolvent
    simpa only [Nat.cast_ofNat, WithTop.coe_ofNat] using contDiff_tsum hs hw hb
  · have hj' : (j : ℕ∞) ≤ 2 := by exact_mod_cast hj
    unfold resolvent
    rw [iteratedFDeriv_tsum_apply hs hw hb hj' p]
    have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => hb j n p hj') (hw j hj')
    refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum (fun n => hb j n p hj') (hw j hj')).trans ?_)
    exact le_of_eq (by unfold w; rw [tsum_mul_right, tsum_geometric_two])

theorem resolvent_jc (h : Control T K b) : JCn 2 (resolvent T K) := by
  refine ⟨fun q => (sum_d h q.1 q.2).1.1, fun j hj => ?_⟩
  have hbd (n : ℕ) (q : (ℝ × ℝ) × P) :
      ‖iteratedFDeriv ℝ j (term T K n q.1) q.2‖ ≤ (1/2 : ℝ)^n :=
    (((term_estimate h n).2 q.1.1 q.1.2).2 j hj q.2).trans
      (mul_le_of_le_one_right (by positivity) (delay_le h.lo h.hi _ _))
  refine (continuous_tsum (fun n => (term_estimate h n).1.2 j hj) summable_geometric_two hbd).congr fun q => ?_
  exact ((sum_d h _ _).2 j hj q.2).symm

theorem norm_inst {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {c : ℝ}
    (h : CkBOn 2 c f) (x : E) : ‖f x‖ ≤ c := by
  simpa only [norm_iteratedFDeriv_zero] using h.2 0 (by decide) x

theorem resolvent_eq (h : Control T K b) (t u : ℝ) (p : P) :
    resolvent T K (t,u) p = delay T t u • (1 : V →L[ℝ] V) +
      ∫ v in (0 : ℝ)..T, K (t,v) p * resolvent T K (v,u) p := by
  have hb (n : ℕ) (v : ℝ) : ‖term T K n (v,u) p‖ ≤ (1/2 : ℝ)^n :=
    (norm_inst ((term_estimate h n).2 v u) p).trans
      (mul_le_of_le_one_right (by positivity) (delay_le h.lo h.hi _ _))
  have hs (v : ℝ) : Summable (fun n => term T K n (v,u) p) :=
    .of_norm_bounded summable_geometric_two (fun n => hb n v)
  let F : ℕ → ℝ → (V →L[ℝ] V) := fun n v => K (t,v) p * term T K n (v,u) p
  have hc (n : ℕ) : Continuous (F n) :=
    (h.reg.continuous.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)).mul
      ((term_estimate h n).1.continuous.comp
        ((continuous_id.prodMk continuous_const).prodMk continuous_const))
  have hi (n : ℕ) : IntervalIntegrable (F n) volume 0 T := (hc n).intervalIntegrable _ _
  have hsum : Summable (fun n => ∫ v in (0 : ℝ)..T, ‖F n v‖) := by
    refine Summable.of_nonneg_of_le (fun n => intervalIntegral.integral_nonneg h.lo
      (fun v _ => norm_nonneg _)) ?_ (summable_geometric_two.mul_left (∫ v in (0 : ℝ)..T, b v))
    intro n
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on h.lo (hi n).norm (h.int.mul_const _) fun v hv => ?_
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_inst (h.maj t v hv) p) (hb n v)
      (norm_nonneg _) ((norm_nonneg _).trans (norm_inst (h.maj t v hv) p)))
  have hcmt : (∑' n, ∫ v in (0 : ℝ)..T, F n v) = ∫ v in (0 : ℝ)..T, ∑' n, F n v := by
    simp only [intervalIntegral.integral_of_le h.lo] at hsum ⊢
    exact integral_tsum_of_summable_integral_norm (fun n => (hi n).1) hsum
  unfold resolvent
  rw [(hs t).tsum_eq_zero_add]
  simp only [term]
  congr 1
  exact hcmt.trans (intervalIntegral.integral_congr fun v _ => (hs v).tsum_mul_left _)

#print axioms resolvent_eq
#print axioms resolvent_jc
end KineticRiesz.Pro.Propagator
end
