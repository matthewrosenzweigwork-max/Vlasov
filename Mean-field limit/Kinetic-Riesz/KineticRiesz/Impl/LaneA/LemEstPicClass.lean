module

public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Impl.LaneJ.LemEst.LemEstInterp
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# lem:est LE-8h-2a (author A): the invariant class of the global Picard step, closed under uniform limits

The class `InPicClass T E σ a₂ a₃ b` of time-dependent position fields `F : ℝ → Pos d → Pos d` used by the LE-8 route
(Workers/A/notes/LE8H_PLAN.txt, class U; PRD-80). Its clauses:
(a) `F` is clamped to `[0,T]`;
(b) every `F r` is `C²`;
(c) U1: the gap to the reference field `E` and its Lipschitz gap are at most `σ e^{bt}`;
(d) U2 and U3: `‖D²F_t‖ ≤ a₂ e^{bt}` and `Lip D²F_t ≤ a₃ e^{2bt}`;
(e) U4: `F` is jointly continuous on `[0,T] × Pos d`. Joint measurability of `DF`, `D²F` (needed by `IsC1FieldM`,
`IsC2DerivM`) is derived from this by difference quotients in the Holtsmark builders `isC1FieldM_kin`, `isC2DerivM_kin`,
so the class needs no time continuity of the derivatives.

`picClass_closed` is condition C-4 of the PRD-80 review, stated content. If `Fs k` lie in the class and converge uniformly
to `F` on `[0,T]`, then the clamped limit `F ∘ clamp` lies in the class and agrees with `F` on `[0,T]`. The proof covers
each clause. The Lipschitz-gap form of U1 and the (2,1) bound U3 pass to pointwise limits. `DFs`, `D²Fs` converge
uniformly by the interpolation 8a (`le8a_interp_of_nonneg`, J; QB ACCEPT), so `C²` passes to the limit
(`hasFDerivAt_of_tendstoUniformly`) and the joint continuity of `F` passes to the limit (`TendstoUniformlyOn.continuousOn`).
`iter_to_fderiv` converts joint continuity of `iteratedFDeriv` into `fderiv` form (auxiliary, for consumers of 8e-t).
-/

set_option autoImplicit false

public section

open Set Filter Topology

namespace KineticRiesz.Impl.LaneA.LemEstPicClass

open KineticRiesz

variable {d : ℕ}

/-- The clamp `r ↦ max 0 (min T r)` onto `[0,T]`. -/
@[expose] def clampT (T r : ℝ) : ℝ := max 0 (min T r)

theorem clampT_mem {T : ℝ} (hT : 0 ≤ T) (r : ℝ) : clampT T r ∈ Icc (0 : ℝ) T :=
  ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩

theorem clampT_of_mem {T r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) : clampT T r = r := by
  simp only [clampT, min_eq_right hr.2, max_eq_right hr.1]

theorem continuous_clampT (T : ℝ) : Continuous (clampT T) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The invariant class U of the global Picard step (LE8H_PLAN.txt), with reference field `E` on `[0,T]`. -/
structure InPicClass (T : ℝ) (E : ℝ → Pos d → Pos d) (σ a₂ a₃ b : ℝ) (F : ℝ → Pos d → Pos d) : Prop where
  clamped : ∀ r, F r = F (clampT T r)
  c2 : ∀ r, ContDiff ℝ 2 (F r)
  gap0 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x - E t x‖ ≤ σ * Real.exp (b * t)
  gap1 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x x', ‖(F t x - E t x) - (F t x' - E t x')‖ ≤ σ * Real.exp (b * t) * ‖x - x'‖
  d2 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖fderiv ℝ (fderiv ℝ (F t)) x‖ ≤ a₂ * Real.exp (b * t)
  d2lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x x',
    ‖fderiv ℝ (fderiv ℝ (F t)) x - fderiv ℝ (fderiv ℝ (F t)) x'‖ ≤ a₃ * Real.exp (2 * b * t) * ‖x - x'‖
  cont0 : ContinuousOn (fun p : ℝ × Pos d => F p.1 p.2) (Icc 0 T ×ˢ univ)

/-! ### Conversion from `iteratedFDeriv` to `fderiv` (consumes the 8e-t output) -/

section Conv

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- `fderiv f x = E₁ (iteratedFDeriv 1 f x)` for a fixed continuous linear `E₁`. -/
theorem fderiv_eq_E1 (f : X → Y) (x : X) :
    fderiv ℝ f x = (continuousMultilinearCurryFin1 ℝ X Y).toContinuousLinearEquiv.toContinuousLinearMap
      (iteratedFDeriv ℝ 1 f x) := by
  ext m
  simp

/-- The fixed continuous linear map `E₂` with `fderiv (fderiv f) x = E₂ (iteratedFDeriv 2 f x)`. -/
noncomputable def E2 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) Y →L[ℝ] (X →L[ℝ] X →L[ℝ] Y) :=
  (ContinuousLinearMap.compL ℝ X _ _
      (continuousMultilinearCurryFin1 ℝ X Y).toContinuousLinearEquiv.toContinuousLinearMap).comp
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => X) Y).toContinuousLinearEquiv.toContinuousLinearMap

theorem fderiv_fderiv_eq_E2 (f : X → Y) (x : X) :
    fderiv ℝ (fderiv ℝ f) x = E2 (iteratedFDeriv ℝ 2 f x) := by
  ext m0 m1
  simp only [E2, ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    continuousMultilinearCurryFin1_apply, continuousMultilinearCurryLeftEquiv_apply]
  rw [iteratedFDeriv_two_apply]
  rfl

/-- Joint continuity of `iteratedFDeriv j`, `j ≤ 2`, gives the `fderiv` form of clause (e). -/
theorem iter_to_fderiv {Z : Type*} [TopologicalSpace Z] (F : Z → X → Y) (S : Set (Z × X))
    (h : ∀ j ≤ 2, ContinuousOn (fun p : Z × X => iteratedFDeriv ℝ j (F p.1) p.2) S) :
    ContinuousOn (fun p : Z × X => fderiv ℝ (F p.1) p.2) S ∧
      ContinuousOn (fun p : Z × X => fderiv ℝ (fderiv ℝ (F p.1)) p.2) S := by
  refine ⟨?_, ?_⟩
  · have h1 := ((continuousMultilinearCurryFin1 ℝ X Y).toContinuousLinearEquiv.toContinuousLinearMap.continuous
      ).comp_continuousOn (h 1 (by norm_num))
    refine h1.congr fun p _ => ?_
    exact fderiv_eq_E1 (F p.1) p.2
  · have h2 := (E2 (X := X) (Y := Y)).continuous.comp_continuousOn (h 2 le_rfl)
    refine h2.congr fun p _ => ?_
    exact fderiv_fderiv_eq_E2 (F p.1) p.2

end Conv

/-! ### Uniform limits -/

section Lim

/-- Usable form of 8a: small sup and Lipschitz derivative give a small derivative. -/
theorem interp_small {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {M : ℝ} (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f : X → Y) (Df : X → X →L[ℝ] Y), (∀ x, HasFDerivAt f (Df x) x) →
      (∀ x, ‖f x‖ ≤ δ) → (∀ x y, ‖Df x - Df y‖ ≤ M * ‖x - y‖) → ∀ x, ‖Df x‖ ≤ ε := by
  have hM1 : 0 < M + 1 := by linarith
  set h : ℝ := ε / (M + 1) with hh
  have hh0 : 0 < h := div_pos hε hM1
  refine ⟨ε * h / 4, by positivity, fun f Df hf hfb hDf x => ?_⟩
  have := KineticRiesz.Impl.LaneJ.LemEst.Interp.le8a_interp_of_nonneg f Df hf (ε * h / 4) M hM hfb hDf h hh0 x
  have e1 : 2 * (ε * h / 4) / h = ε / 2 := by field_simp; ring
  have e2 : M * h / 2 ≤ ε / 2 := by
    have : M * h ≤ ε := by
      rw [hh, mul_div_assoc', div_le_iff₀ hM1]; nlinarith
    linarith
  linarith

/-- A sequence that is uniformly Cauchy on `S` has a uniform limit on `S`. -/
theorem unif_lim {Z W : Type*} [NormedAddCommGroup W] [CompleteSpace W] (S : Set Z) (a : ℕ → Z → W)
    (h : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ m ≥ K, ∀ z ∈ S, ‖a k z - a m z‖ ≤ ε) :
    ∃ g : Z → W, (∀ z ∈ S, Tendsto (fun k => a k z) atTop (𝓝 (g z))) ∧
      ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ z ∈ S, ‖a k z - g z‖ ≤ ε := by
  have hc : ∀ z ∈ S, CauchySeq fun k => a k z := by
    intro z hz
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := h (ε / 2) (half_pos hε)
    exact ⟨K, fun m hm n hn => by
      rw [dist_eq_norm]; exact (hK m hm n hn z hz).trans_lt (half_lt_self hε)⟩
  refine ⟨fun z => limUnder atTop fun k => a k z, fun z hz => (hc z hz).tendsto_limUnder, ?_⟩
  intro ε hε
  obtain ⟨K, hK⟩ := h ε hε
  refine ⟨K, fun k hk z hz => ?_⟩
  have hl : Tendsto (fun m => ‖a k z - a m z‖) atTop
      (𝓝 ‖a k z - limUnder atTop fun k => a k z‖) :=
    (tendsto_const_nhds.sub (hc z hz).tendsto_limUnder).norm
  exact le_of_tendsto hl (eventually_atTop.2 ⟨K, fun m hm => hK k hk m hm z hz⟩)

theorem tendstoUniformlyOn_of_eps {Z W : Type*} [NormedAddCommGroup W] {S : Set Z} {a : ℕ → Z → W} {g : Z → W}
    (h : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ z ∈ S, ‖a k z - g z‖ ≤ ε) : TendstoUniformlyOn a g atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := h (ε / 2) (half_pos hε)
  exact eventually_atTop.2 ⟨K, fun k hk z hz => by
    rw [dist_eq_norm, norm_sub_rev]; exact (hK k hk z hz).trans_lt (half_lt_self hε)⟩

end Lim

variable {T σ a₂ a₃ b : ℝ} {E : ℝ → Pos d → Pos d}

theorem InPicClass.diff {F : ℝ → Pos d → Pos d} (hF : InPicClass T E σ a₂ a₃ b F) (r : ℝ) :
    Differentiable ℝ (F r) :=
  (hF.c2 r).differentiable (by norm_num)

theorem InPicClass.diff2 {F : ℝ → Pos d → Pos d} (hF : InPicClass T E σ a₂ a₃ b F) (r : ℝ) :
    Differentiable ℝ (fderiv ℝ (F r)) :=
  ((hF.c2 r).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

/-- `Lip DF_t ≤ a₂ e^{bT}` on `[0,T]` (mean value theorem from U2). -/
theorem InPicClass.d1lip {F : ℝ → Pos d → Pos d} (hF : InPicClass T E σ a₂ a₃ b F) (hb : 0 ≤ b) (ha₂ : 0 ≤ a₂)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x y : Pos d) :
    ‖fderiv ℝ (F t) x - fderiv ℝ (F t) y‖ ≤ a₂ * Real.exp (b * T) * ‖x - y‖ := by
  have hbd : ∀ z ∈ (univ : Set (Pos d)), ‖fderiv ℝ (fderiv ℝ (F t)) z‖ ≤ a₂ * Real.exp (b * T) := by
    intro z _
    refine (hF.d2 t ht z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ha₂)
    exact mul_le_mul_of_nonneg_left ht.2 hb
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => (hF.diff2 t) z) hbd (mem_univ y) (mem_univ x)

theorem lim_norm_le {W : Type*} [NormedAddCommGroup W] {u : ℕ → W} {v : W} {B : ℝ}
    (hu : Tendsto u atTop (𝓝 v)) (hB : ∀ k, ‖u k‖ ≤ B) : ‖v‖ ≤ B :=
  le_of_tendsto hu.norm (Eventually.of_forall hB)

theorem lim_norm_sub_le {W : Type*} [NormedAddCommGroup W] {u u' : ℕ → W} {v v' : W} {B : ℝ}
    (hu : Tendsto u atTop (𝓝 v)) (hu' : Tendsto u' atTop (𝓝 v')) (hB : ∀ k, ‖u k - u' k‖ ≤ B) :
    ‖v - v'‖ ≤ B :=
  le_of_tendsto (hu.sub hu').norm (Eventually.of_forall hB)

theorem norm_sub_sub_le {V W : Type*} [NormedAddCommGroup W] (g h : V → W) (z y : V) :
    ‖(g z - h z) - (g y - h y)‖ ≤ ‖g z - g y‖ + ‖h z - h y‖ := by
  rw [show (g z - h z) - (g y - h y) = (g z - g y) - (h z - h y) by abel]
  exact norm_sub_le _ _

/-- **LE-8h-2a (C-4).** The class U is closed under uniform limits on `[0,T]`, after clamping the limit. -/
theorem picClass_closed (hT : 0 ≤ T) (hb : 0 ≤ b) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (Fs : ℕ → ℝ → Pos d → Pos d) (F : ℝ → Pos d → Pos d) (hFs : ∀ k, InPicClass T E σ a₂ a₃ b (Fs k))
    (hconv : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖Fs k t x - F t x‖ ≤ ε) :
    InPicClass T E σ a₂ a₃ b (fun r => F (clampT T r)) ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x, F (clampT T t) x = F t x := by
  have hCS1 : CompleteSpace (Pos d →L[ℝ] Pos d) := ContinuousLinearMap.instCompleteSpace
  have hCS2 : CompleteSpace (Pos d →L[ℝ] Pos d →L[ℝ] Pos d) := ContinuousLinearMap.instCompleteSpace
  set S : Set (ℝ × Pos d) := Icc 0 T ×ˢ univ with hS
  set M2 : ℝ := a₂ * Real.exp (b * T) with hM2
  set M3 : ℝ := a₃ * Real.exp (2 * b * T) with hM3
  have hM2 : 0 ≤ M2 := mul_nonneg ha₂ (Real.exp_pos _).le
  have hM3 : 0 ≤ M3 := mul_nonneg ha₃ (Real.exp_pos _).le
  -- Lipschitz bound of D²Fs from U3, uniform on [0,T]
  have hlip2 : ∀ k, ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos d,
      ‖fderiv ℝ (fderiv ℝ (Fs k t)) x - fderiv ℝ (fderiv ℝ (Fs k t)) y‖ ≤ M3 * ‖x - y‖ := by
    intro k t ht x y
    refine ((hFs k).d2lip t ht x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ha₃) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left ht.2 (by linarith)
  -- uniform Cauchy property of the values
  have hcau0 : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ m ≥ K, ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      ‖Fs k t x - Fs m t x‖ ≤ ε := by
    intro ε hε
    obtain ⟨K, hK⟩ := hconv (ε / 2) (half_pos hε)
    refine ⟨K, fun k hk m hm t ht x => ?_⟩
    calc ‖Fs k t x - Fs m t x‖ = ‖(Fs k t x - F t x) - (Fs m t x - F t x)‖ := by congr 1; abel
      _ ≤ ‖Fs k t x - F t x‖ + ‖Fs m t x - F t x‖ := norm_sub_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hK k hk t ht x) (hK m hm t ht x)
      _ = ε := add_halves ε
  -- first derivatives: uniform Cauchy by 8a
  have hcau1 : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ m ≥ K, ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      ‖fderiv ℝ (Fs k t) x - fderiv ℝ (Fs m t) x‖ ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hint⟩ := interp_small (X := Pos d) (Y := Pos d) (M := M2 + M2) (by linarith) hε
    obtain ⟨K, hK⟩ := hcau0 δ hδ
    refine ⟨K, fun k hk m hm t ht x => ?_⟩
    have hd : ∀ z, HasFDerivAt (fun z => Fs k t z - Fs m t z)
        (fderiv ℝ (Fs k t) z - fderiv ℝ (Fs m t) z) z := fun z =>
      ((hFs k).diff t z).hasFDerivAt.sub ((hFs m).diff t z).hasFDerivAt
    refine hint _ _ hd (fun z => hK k hk m hm t ht z) (fun z y => ?_) x
    calc ‖(fderiv ℝ (Fs k t) z - fderiv ℝ (Fs m t) z) - (fderiv ℝ (Fs k t) y - fderiv ℝ (Fs m t) y)‖
        ≤ ‖fderiv ℝ (Fs k t) z - fderiv ℝ (Fs k t) y‖ + ‖fderiv ℝ (Fs m t) z - fderiv ℝ (Fs m t) y‖ :=
          norm_sub_sub_le (fderiv ℝ (Fs k t)) (fderiv ℝ (Fs m t)) z y
      _ ≤ M2 * ‖z - y‖ + M2 * ‖z - y‖ :=
          add_le_add ((hFs k).d1lip hb ha₂ ht z y) ((hFs m).d1lip hb ha₂ ht z y)
      _ = (M2 + M2) * ‖z - y‖ := by ring
  -- second derivatives: uniform Cauchy by 8a applied to the first derivatives
  have hcau2 : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ m ≥ K, ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      ‖fderiv ℝ (fderiv ℝ (Fs k t)) x - fderiv ℝ (fderiv ℝ (Fs m t)) x‖ ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hint⟩ := interp_small (X := Pos d) (Y := Pos d →L[ℝ] Pos d) (M := M3 + M3) (by linarith) hε
    obtain ⟨K, hK⟩ := hcau1 δ hδ
    refine ⟨K, fun k hk m hm t ht x => ?_⟩
    have hd : ∀ z, HasFDerivAt (fun z => fderiv ℝ (Fs k t) z - fderiv ℝ (Fs m t) z)
        (fderiv ℝ (fderiv ℝ (Fs k t)) z - fderiv ℝ (fderiv ℝ (Fs m t)) z) z := fun z =>
      ((hFs k).diff2 t z).hasFDerivAt.sub ((hFs m).diff2 t z).hasFDerivAt
    refine hint _ _ hd (fun z => hK k hk m hm t ht z) (fun z y => ?_) x
    calc ‖(fderiv ℝ (fderiv ℝ (Fs k t)) z - fderiv ℝ (fderiv ℝ (Fs m t)) z) -
          (fderiv ℝ (fderiv ℝ (Fs k t)) y - fderiv ℝ (fderiv ℝ (Fs m t)) y)‖
        ≤ ‖fderiv ℝ (fderiv ℝ (Fs k t)) z - fderiv ℝ (fderiv ℝ (Fs k t)) y‖ +
          ‖fderiv ℝ (fderiv ℝ (Fs m t)) z - fderiv ℝ (fderiv ℝ (Fs m t)) y‖ :=
          norm_sub_sub_le (fderiv ℝ (fderiv ℝ (Fs k t))) (fderiv ℝ (fderiv ℝ (Fs m t))) z y
      _ ≤ M3 * ‖z - y‖ + M3 * ‖z - y‖ := add_le_add (hlip2 k t ht z y) (hlip2 m t ht z y)
      _ = (M3 + M3) * ‖z - y‖ := by ring
  -- the uniform limits on S
  obtain ⟨D1, hD1t, hD1u⟩ := unif_lim S (fun k (p : ℝ × Pos d) => fderiv ℝ (Fs k p.1) p.2)
    (fun ε hε => by
      obtain ⟨K, hK⟩ := hcau1 ε hε
      exact ⟨K, fun k hk m hm p hp => hK k hk m hm p.1 (mem_prod.1 hp).1 p.2⟩)
  obtain ⟨D2, hD2t, hD2u⟩ := unif_lim S (fun k (p : ℝ × Pos d) => fderiv ℝ (fderiv ℝ (Fs k p.1)) p.2)
    (fun ε hε => by
      obtain ⟨K, hK⟩ := hcau2 ε hε
      exact ⟨K, fun k hk m hm p hp => hK k hk m hm p.1 (mem_prod.1 hp).1 p.2⟩)
  have hmemS : ∀ {t : ℝ} (x : Pos d), t ∈ Icc (0 : ℝ) T → (t, x) ∈ S := fun x ht => mem_prod.2 ⟨ht, mem_univ x⟩
  -- pointwise convergence of the values
  have hF0t : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, Tendsto (fun k => Fs k t x) atTop (𝓝 (F t x)) := by
    intro t ht x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun _ => le_rfl) ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := hconv (ε / 2) (half_pos hε)
    refine ⟨K, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (hK k hk t ht x).trans_lt (half_lt_self hε)
  -- derivatives of the limit at each time of [0,T]
  have hder1 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, HasFDerivAt (F t) (D1 (t, x)) x := by
    intro t ht
    refine hasFDerivAt_of_tendstoUniformly (f := fun k => Fs k t) (f' := fun k z => fderiv ℝ (Fs k t) z)
      (l := atTop) ?_ (fun k z => ((hFs k).diff t z).hasFDerivAt) (fun z => hF0t t ht z)
    rw [← tendstoUniformlyOn_univ]
    refine tendstoUniformlyOn_of_eps fun ε hε => ?_
    obtain ⟨K, hK⟩ := hD1u ε hε
    exact ⟨K, fun k hk z _ => hK k hk (t, z) (hmemS z ht)⟩
  have hder2 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, HasFDerivAt (fun z => D1 (t, z)) (D2 (t, x)) x := by
    intro t ht
    refine hasFDerivAt_of_tendstoUniformly (f := fun k z => fderiv ℝ (Fs k t) z)
      (f' := fun k z => fderiv ℝ (fderiv ℝ (Fs k t)) z) (l := atTop) ?_
      (fun k z => ((hFs k).diff2 t z).hasFDerivAt) (fun z => hD1t (t, z) (hmemS z ht))
    rw [← tendstoUniformlyOn_univ]
    refine tendstoUniformlyOn_of_eps fun ε hε => ?_
    obtain ⟨K, hK⟩ := hD2u ε hε
    exact ⟨K, fun k hk z _ => hK k hk (t, z) (hmemS z ht)⟩
  have hfd1 : ∀ t ∈ Icc (0 : ℝ) T, fderiv ℝ (F t) = fun z => D1 (t, z) := fun t ht =>
    funext fun z => (hder1 t ht z).fderiv
  have hfd2 : ∀ t ∈ Icc (0 : ℝ) T, fderiv ℝ (fderiv ℝ (F t)) = fun z => D2 (t, z) := fun t ht => by
    rw [hfd1 t ht]; exact funext fun z => (hder2 t ht z).fderiv
  -- joint continuity of the limits
  have hcF : ContinuousOn (fun p : ℝ × Pos d => F p.1 p.2) S := by
    refine (tendstoUniformlyOn_of_eps (a := fun k (p : ℝ × Pos d) => Fs k p.1 p.2) fun ε hε => ?_).continuousOn
      (Frequently.of_forall fun k => (hFs k).cont0)
    obtain ⟨K, hK⟩ := hconv ε hε
    exact ⟨K, fun k hk p hp => hK k hk p.1 (mem_prod.1 hp).1 p.2⟩
  -- C² at each time of [0,T]
  have hc2 : ∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (F t) := by
    intro t ht
    have hD2c : Continuous fun z => D2 (t, z) := by
      refine continuousOn_univ.1 ?_
      refine (tendstoUniformlyOn_of_eps (a := fun k z => fderiv ℝ (fderiv ℝ (Fs k t)) z) fun ε hε => ?_).continuousOn
        (Frequently.of_forall fun k => ?_)
      · obtain ⟨K, hK⟩ := hD2u ε hε
        exact ⟨K, fun k hk z _ => hK k hk (t, z) (hmemS z ht)⟩
      · exact ((((hFs k).c2 t).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).continuousOn
    have h1 : ContDiff ℝ 1 (fun z => D1 (t, z)) := by
      rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_hasFDerivAt]
      exact ⟨fun z => D2 (t, z), contDiff_zero.2 hD2c, hder2 t ht⟩
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_hasFDerivAt]
    exact ⟨fun z => D1 (t, z), h1, hder1 t ht⟩
  -- pointwise limits of the bounds
  have hlim_le : ∀ {u : ℕ → ℝ} {v B : ℝ}, Tendsto u atTop (𝓝 v) → (∀ k, u k ≤ B) → v ≤ B :=
    fun hu hB => le_of_tendsto hu (Eventually.of_forall hB)
  set Fc : ℝ → Pos d → Pos d := fun r => F (clampT T r) with hFc
  have hFcI : ∀ t ∈ Icc (0 : ℝ) T, Fc t = F t := fun t ht => by simp only [hFc, clampT_of_mem ht]
  refine ⟨⟨fun r => ?_, fun r => ?_, fun t ht x => ?_, fun t ht x x' => ?_, fun t ht x => ?_,
    fun t ht x x' => ?_, ?_⟩, fun t ht x => by rw [clampT_of_mem ht]⟩
  · simp only [hFc, clampT_of_mem (clampT_mem hT r)]
  · exact hc2 _ (clampT_mem hT r)
  · rw [hFcI t ht]
    exact hlim_le (((hF0t t ht x).sub tendsto_const_nhds).norm) fun k => (hFs k).gap0 t ht x
  · rw [hFcI t ht]
    exact hlim_le ((((hF0t t ht x).sub tendsto_const_nhds).sub ((hF0t t ht x').sub tendsto_const_nhds)).norm)
      fun k => (hFs k).gap1 t ht x x'
  · rw [hFcI t ht, hfd2 t ht]
    have hl : Tendsto (fun k => fderiv ℝ (fderiv ℝ (Fs k t)) x) atTop (𝓝 (D2 (t, x))) := hD2t (t, x) (hmemS x ht)
    show ‖D2 (t, x)‖ ≤ a₂ * Real.exp (b * t)
    exact lim_norm_le (W := Pos d →L[ℝ] Pos d →L[ℝ] Pos d) hl fun k => (hFs k).d2 t ht x
  · rw [hFcI t ht, hfd2 t ht]
    have hl : Tendsto (fun k => fderiv ℝ (fderiv ℝ (Fs k t)) x) atTop (𝓝 (D2 (t, x))) := hD2t (t, x) (hmemS x ht)
    have hl' : Tendsto (fun k => fderiv ℝ (fderiv ℝ (Fs k t)) x') atTop (𝓝 (D2 (t, x'))) :=
      hD2t (t, x') (hmemS x' ht)
    show ‖D2 (t, x) - D2 (t, x')‖ ≤ a₃ * Real.exp (2 * b * t) * ‖x - x'‖
    exact lim_norm_sub_le (W := Pos d →L[ℝ] Pos d →L[ℝ] Pos d) hl hl' fun k => (hFs k).d2lip t ht x x'
  · refine hcF.congr fun p hp => ?_
    simp only [hFcI p.1 (mem_prod.1 hp).1]

end KineticRiesz.Impl.LaneA.LemEstPicClass
