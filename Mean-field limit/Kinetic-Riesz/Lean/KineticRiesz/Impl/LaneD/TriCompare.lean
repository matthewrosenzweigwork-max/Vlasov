module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# th:failure (i), node Fi6 part b: the comparison lemma (integrated Gronwall form)

Author: worker-D. Reviewer: worker-B. Route PRD-48 (accepted), binding note N1: the bound is run in
integrated form, so a forcing term `β (1+t)^{-s-1}` with `β > 0` is allowed (Fi7 needs `β = C|ε|`).

Source: l.6054-6067 (`|Z(t)|/(1+t) ≤ exp(C ∫₀ᵗ (1+v)^{-s-1})`, `sup_{u ≥ t} |Z'(u) - Z'(t)| ≤ C (1+t)^{-s}`).

For `p' = q`, `q' = f` with `‖f t‖ ≤ L (1+t)^{-(s+2)} ‖p t‖ + β (1+t)^{-(s+1)}` on `t ≥ 0`:
* `cmp_bound`: `‖q t‖ ≤ Λ` and `‖p t‖ ≤ (1+t) Λ`, `Λ = (‖p 0‖ + ‖q 0‖ + β/s) e^{L/s}`;
* `cauchy_tail`: `‖q' t‖ ≤ K (1+t)^{-(s+1)}` gives a limit `q∞` with tail `K (1+t)^{-s}/s`;
* `cmp_tendsto`: both together.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.FailTriple

open Set Filter Topology MeasureTheory

/-- the primitive `g(t) = (1 - (1+t)^{-s})/s` of `(1+t)^{-(s+1)}` -/
theorem hasDerivAt_tcG {s t : ℝ} (hs : 0 < s) (ht : -1 < t) :
    HasDerivAt (fun v => (1 - (1 + v) ^ (-s)) / s) ((1 + t) ^ (-(s + 1))) t := by
  have h1 : HasDerivAt (fun v : ℝ => 1 + v) 1 t := (hasDerivAt_id t).const_add 1
  have h2 := h1.rpow_const (p := -s) (Or.inl (by linarith))
  have h3 := (h2.const_sub 1).div_const s
  convert h3 using 1
  rw [show -s - 1 = -(s + 1) by ring]
  field_simp

theorem tcG_le {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) : (1 - (1 + t) ^ (-s)) / s ≤ 1 / s :=
  div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (by linarith) _)) hs.le

theorem rpow_mul_self {s x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ (-(s + 2)) * (1 + x) = (1 + x) ^ (-(s + 1)) := by
  rw [← Real.rpow_add_one (by linarith : (1 + x) ≠ 0)]
  congr 1; ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- increments of `q` under `‖q'‖ ≤ K (1+t)^{-(s+1)}` -/
theorem norm_sub_le_tail {s K : ℝ} (hs : 0 < s) {q f : ℝ → E} (hq : ∀ t, HasDerivAt q (f t) t)
    (hf : ∀ t, 0 ≤ t → ‖f t‖ ≤ K * (1 + t) ^ (-(s + 1))) {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') :
    ‖q t' - q t‖ ≤ K * ((1 - (1 + t') ^ (-s)) / s - (1 - (1 + t) ^ (-s)) / s) := by
  have hB : ∀ x ∈ Icc t t', HasDerivAt
      (fun v => K * ((1 - (1 + v) ^ (-s)) / s - (1 - (1 + t) ^ (-s)) / s))
      (K * (1 + x) ^ (-(s + 1))) x := fun x hx => by
    have := ((hasDerivAt_tcG hs (by linarith [hx.1] : -1 < x)).sub_const
      ((1 - (1 + t) ^ (-s)) / s)).const_mul K
    simpa using this
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun v => q v - q t)
    (f' := f) (fun x _ => ((hq x).sub_const _).continuousAt.continuousWithinAt)
    (fun x _ => ((hq x).sub_const _).hasDerivWithinAt) (by simp)
    (fun x hx => (hB x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hB x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (fun x hx => hf x (ht.trans hx.1)) ⟨htt, le_rfl⟩

/-- `‖q'‖ ≤ K (1+t)^{-(s+1)}` on `t ≥ 0`: `q` converges at `+∞`, with tail `K (1+t)^{-s}/s` -/
theorem cauchy_tail [CompleteSpace E] {s K : ℝ} (hs : 0 < s) {q f : ℝ → E}
    (hq : ∀ t, HasDerivAt q (f t) t) (hf : ∀ t, 0 ≤ t → ‖f t‖ ≤ K * (1 + t) ^ (-(s + 1))) :
    ∃ qi : E, Tendsto q atTop (𝓝 qi) ∧ ∀ t, 0 ≤ t → ‖q t - qi‖ ≤ K * (1 + t) ^ (-s) / s := by
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hf 0 le_rfl); simpa using this
  have htail : ∀ t t', 0 ≤ t → t ≤ t' → ‖q t' - q t‖ ≤ K * (1 + t) ^ (-s) / s := by
    intro t t' ht htt
    refine (norm_sub_le_tail hs hq hf ht htt).trans ?_
    have h0 : 0 ≤ (1 + t') ^ (-s) := Real.rpow_nonneg (by linarith) _
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK
    rw [div_sub_div_same]
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  have hlim0 : Tendsto (fun t : ℝ => K * (1 + t) ^ (-s) / s) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (1 + t) ^ (-s)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hs).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
    simpa using (h1.const_mul K).div_const s
  have hcau : CauchySeq q := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hlim0.eventually (gt_mem_nhds hε))
    refine ⟨max N0 0, fun n hn => ?_⟩
    rw [dist_eq_norm]
    exact (htail _ _ (le_max_right _ _) hn).trans_lt (hN0 _ (le_max_left _ _))
  obtain ⟨qi, hqi⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨qi, hqi, fun t ht => ?_⟩
  have hT : Tendsto (fun t' => ‖q t' - q t‖) atTop (𝓝 ‖qi - q t‖) :=
    (hqi.sub tendsto_const_nhds).norm
  rw [norm_sub_rev]
  exact le_of_tendsto hT (eventually_atTop.2 ⟨t, fun t' ht' => htail t t' ht ht'⟩)

/-- the comparison lemma, integrated (Gronwall) form (PRD-48, note N1) -/
theorem cmp_bound {s L β : ℝ} (hs : 0 < s) (hL : 0 ≤ L) (hβ : 0 ≤ β) {p q f : ℝ → E}
    (hp : ∀ t, HasDerivAt p (q t) t) (hq : ∀ t, HasDerivAt q (f t) t)
    (hf : ∀ t, 0 ≤ t → ‖f t‖ ≤ L * (1 + t) ^ (-(s + 2)) * ‖p t‖ + β * (1 + t) ^ (-(s + 1))) :
    ∀ t, 0 ≤ t → ‖q t‖ ≤ (‖p 0‖ + ‖q 0‖ + β / s) * Real.exp (L / s) ∧
      ‖p t‖ ≤ (1 + t) * ((‖p 0‖ + ‖q 0‖ + β / s) * Real.exp (L / s)) := by
  set C0 := ‖p 0‖ + ‖q 0‖ + β / s with hC0
  have hC0n : 0 ≤ C0 := by positivity
  set h : ℝ → ℝ := fun v => (1 + v) ^ (-(s + 2)) * ‖p v‖ with hh
  set g : ℝ → ℝ := fun v => (1 - (1 + v) ^ (-s)) / s with hg
  have hhc : ContinuousOn h (Ioi (-1)) := fun v hv =>
    ((((continuous_const.add continuous_id).continuousAt).rpow_const
      (Or.inl (ne_of_gt (by simp only [Pi.add_apply, id]; linarith [mem_Ioi.1 hv])))).mul
      (hp v).continuousAt.norm).continuousWithinAt
  have hh0 : ∀ v, 0 ≤ v → 0 ≤ h v := fun v hv =>
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (norm_nonneg _)
  have hint : ∀ a b, 0 ≤ a → 0 ≤ b → IntervalIntegrable h volume a b := fun a b ha hb =>
    (hhc.mono fun v hv => by
      rw [mem_Ioi]
      rcases le_total a b with hab | hab
      · rw [uIcc_of_le hab] at hv; linarith [hv.1]
      · rw [uIcc_of_ge hab] at hv; linarith [hv.1]).intervalIntegrable
  set I : ℝ → ℝ := fun t => ∫ v in (0 : ℝ)..t, h v with hI
  have hI' : ∀ t, 0 ≤ t → HasDerivAt I (h t) t := fun t ht =>
    intervalIntegral.integral_hasDerivAt_right (hint 0 t le_rfl ht)
      (hhc.stronglyMeasurableAtFilter isOpen_Ioi t (by rw [mem_Ioi]; linarith))
      (hhc.continuousAt (Ioi_mem_nhds (by linarith)))
  have hg' : ∀ t, 0 ≤ t → HasDerivAt g ((1 + t) ^ (-(s + 1))) t := fun t ht =>
    hasDerivAt_tcG hs (by linarith)
  have hgle : ∀ t, 0 ≤ t → g t ≤ 1 / s := fun t ht => tcG_le hs ht
  have hg0 : g 0 = 0 := by simp [hg]
  have hI0 : I 0 = 0 := by simp [hI]
  have hImono : ∀ x t, 0 ≤ x → x ≤ t → I x ≤ I t := by
    intro x t hx hxt
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint 0 x le_rfl hx)
      (hint x t hx (hx.trans hxt))
    have hnn : 0 ≤ ∫ v in x..t, h v :=
      intervalIntegral.integral_nonneg hxt fun v hv => hh0 v (hx.trans hv.1)
    simp only [hI]; linarith
  set y : ℝ → ℝ := fun t => C0 + L * I t with hy
  -- step 1
  have hq1 : ∀ t, 0 ≤ t → ‖q t‖ ≤ y t - ‖p 0‖ := by
    intro t ht
    have hB : ∀ x ∈ Icc (0 : ℝ) t, HasDerivAt (fun v => L * I v + β * g v)
        (L * h x + β * (1 + x) ^ (-(s + 1))) x := fun x hx =>
      ((hI' x hx.1).const_mul L).add ((hg' x hx.1).const_mul β)
    have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun v => q v - q 0)
      (f' := f) (a := 0) (b := t)
      (fun x _ => ((hq x).sub_const _).continuousAt.continuousWithinAt)
      (fun x _ => ((hq x).sub_const _).hasDerivWithinAt) (by simp [hI0, hg0])
      (fun x hx => (hB x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hB x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      (fun x hx => by
        have := hf x hx.1
        simp only [hh]; linarith) ⟨ht, le_rfl⟩
    have h2 : β * g t ≤ β / s := by
      have := mul_le_mul_of_nonneg_left (hgle t ht) hβ
      rwa [mul_one_div] at this
    have h3 : ‖q t‖ ≤ ‖q 0‖ + ‖q t - q 0‖ := by
      have := norm_add_le (q 0) (q t - q 0); simpa using this
    simp only [hy, hC0]; linarith
  -- step 3
  have hp1 : ∀ t, 0 ≤ t → ‖p t‖ ≤ (1 + t) * y t := by
    intro t ht
    have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (f := p) (f' := q) (a := 0) (b := t)
      (C := y t - ‖p 0‖) (fun x _ => (hp x).hasDerivWithinAt)
      (fun x hx => by
        have := hq1 x hx.1
        have := hImono x t hx.1 hx.2.le
        have := mul_le_mul_of_nonneg_left this hL
        simp only [hy] at *; linarith) t ⟨ht, le_rfl⟩
    have h2 : ‖p t‖ ≤ ‖p 0‖ + ‖p t - p 0‖ := by
      have := norm_add_le (p 0) (p t - p 0); simpa using this
    have hy0 : ‖p 0‖ ≤ y t := by
      have := mul_nonneg hL ((hI0 ▸ hImono 0 t le_rfl ht : I 0 ≤ I t).trans' (le_of_eq hI0.symm))
      simp only [hy, hC0]; nlinarith [norm_nonneg (q 0), div_nonneg hβ hs.le]
    rw [sub_zero] at h1
    nlinarith [mul_nonneg (norm_nonneg (p 0)) ht]
  -- step 4: Gronwall through `z = y e^{-L g}`
  set z : ℝ → ℝ := fun t => y t * Real.exp (-L * g t) with hz
  have hz' : ∀ x, 0 ≤ x → HasDerivAt z (L * h x * Real.exp (-L * g x) +
      y x * (Real.exp (-L * g x) * (-L * (1 + x) ^ (-(s + 1))))) x := by
    intro x hx
    have hyd : HasDerivAt y (L * h x) x := ((hI' x hx).const_mul L).const_add C0
    have hed := ((hg' x hx).const_mul (-L)).exp
    exact hyd.mul hed
  have hzanti : AntitoneOn z (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => L * h x * Real.exp (-L * g x) +
      y x * (Real.exp (-L * g x) * (-L * (1 + x) ^ (-(s + 1))))) (convex_Ici 0)
      (fun x hx => (hz' x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Ici] at hx
      exact (hz' x (le_of_lt hx)).hasDerivWithinAt
    · rw [interior_Ici] at hx
      have hx0 : 0 ≤ x := le_of_lt hx
      have key : h x ≤ (1 + x) ^ (-(s + 1)) * y x := by
        have := mul_le_mul_of_nonneg_left (hp1 x hx0)
          (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 + x) (-(s + 2)))
        rw [← mul_assoc, rpow_mul_self hx0] at this
        exact this
      have e : L * h x * Real.exp (-L * g x) +
          y x * (Real.exp (-L * g x) * (-L * (1 + x) ^ (-(s + 1)))) =
          Real.exp (-L * g x) * (L * (h x - (1 + x) ^ (-(s + 1)) * y x)) := by ring
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (mul_nonpos_of_nonneg_of_nonpos hL (by linarith))
  have hyle : ∀ t, 0 ≤ t → y t ≤ C0 * Real.exp (L / s) := by
    intro t ht
    have h1 : z t ≤ z 0 := hzanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    have hz0 : z 0 = C0 := by simp [hz, hy, hI0, hg0]
    have h2 : y t = z t * Real.exp (L * g t) := by
      simp only [hz, mul_assoc, ← Real.exp_add]; simp
    have h3 : Real.exp (L * g t) ≤ Real.exp (L / s) := by
      rw [Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left (hgle t ht) hL
      rwa [mul_one_div] at this
    rw [h2]
    calc z t * Real.exp (L * g t) ≤ C0 * Real.exp (L * g t) :=
          mul_le_mul_of_nonneg_right (hz0 ▸ h1) (Real.exp_pos _).le
      _ ≤ C0 * Real.exp (L / s) := mul_le_mul_of_nonneg_left h3 hC0n
  intro t ht
  refine ⟨?_, ?_⟩
  · have := hq1 t ht; have := hyle t ht; linarith [norm_nonneg (p 0)]
  · exact (hp1 t ht).trans (mul_le_mul_of_nonneg_left (hyle t ht) (by linarith))

/-- comparison lemma with the limit of `q` at `+∞` (PRD-48; used by Fi6 with `β = 0` and by
Fi7 with `β = C|ε|`) -/
theorem cmp_tendsto [CompleteSpace E] {s L β : ℝ} (hs : 0 < s) (hL : 0 ≤ L) (hβ : 0 ≤ β)
    {p q f : ℝ → E} (hp : ∀ t, HasDerivAt p (q t) t) (hq : ∀ t, HasDerivAt q (f t) t)
    (hf : ∀ t, 0 ≤ t → ‖f t‖ ≤ L * (1 + t) ^ (-(s + 2)) * ‖p t‖ + β * (1 + t) ^ (-(s + 1))) :
    ∃ qi : E, Tendsto q atTop (𝓝 qi) ∧
      ‖qi‖ ≤ (‖p 0‖ + ‖q 0‖ + β / s) * Real.exp (L / s) ∧
      ∀ t, 0 ≤ t → ‖q t - qi‖ ≤
        (L * ((‖p 0‖ + ‖q 0‖ + β / s) * Real.exp (L / s)) + β) * (1 + t) ^ (-s) / s := by
  set Λ := (‖p 0‖ + ‖q 0‖ + β / s) * Real.exp (L / s) with hΛ
  have hb := cmp_bound hs hL hβ hp hq hf
  have hf' : ∀ t, 0 ≤ t → ‖f t‖ ≤ (L * Λ + β) * (1 + t) ^ (-(s + 1)) := by
    intro t ht
    have h1 := hf t ht
    have h2 := mul_le_mul_of_nonneg_left (hb t ht).2
      (mul_nonneg hL (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 + t) (-(s + 2))))
    have e : L * (1 + t) ^ (-(s + 2)) * ((1 + t) * Λ) = L * Λ * (1 + t) ^ (-(s + 1)) := by
      rw [← rpow_mul_self ht]; ring
    rw [e] at h2
    linarith
  obtain ⟨qi, hqi, htl⟩ := cauchy_tail hs hq hf'
  refine ⟨qi, hqi, ?_, htl⟩
  exact le_of_tendsto hqi.norm (eventually_atTop.2 ⟨0, fun t ht => (hb t ht).1⟩)

end KineticRiesz.Impl.LaneD.FailTriple
