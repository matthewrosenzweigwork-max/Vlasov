module

public import KineticRiesz.Impl.LaneB.LemStatsA

/-!
# lem:stats, clause (c) (eq:tail), nodes S-c1 and S-c2 (lane B)

Source l.778-781, proof l.803-816.
* S-c1 (`tail_bounded`, l.803-809): for a bounded canonical `h` with `‖h‖₂ ≤ L'`, the explicit form
  `ustat_moment_le` of eq:moment gives `limsup_N ‖𝒰(h)‖_j ≤ 192 j L'`; with `j` the least even integer
  `≥ q` and `A = 576 e³`, `limsup_N E(|𝒰(h)| - A L' q)_+ ≤ A L' e^{-q}`.
* Approximation (`exists_bounded_centered_approx`, l.810-812): `h = (1-Π₁)(1-Π₂)(b 1_{|b| ≤ M})`
  (`recenter`), with `‖h - f‖₂ ≤ 4 ‖f 1_{|f| > M}‖₂` (each `Π` is an `L²` contraction).
* S-c2 (`lem_stats_c`, l.811-816): `C = 2A`; the comparison uses clause (a) and the 1-Lipschitz
  bound for `y ↦ (|y| - CLq)_+`; the case `L = 0` uses clause (a) directly.
Consumed by: lem:stats clause (c) only.
-/

set_option autoImplicit false

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneB.LemStats

lemma ennreal_le_of_sq_le_sq {x y : ℝ≥0∞} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  have hroot : ∀ x : ℝ≥0∞, (x ^ 2) ^ (1 / 2 : ℝ) = x := by
    intro x; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [← hroot x, ← hroot y]
  exact ENNReal.rpow_le_rpow h (by norm_num)

section recenter

variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]

/-- `(1 - Π₁)(1 - Π₂) T` (l.810). -/
@[expose] noncomputable def recenter (T : E → E → ℝ) : E → E → ℝ :=
  fun x y => T x y - ∫ x', T x' y ∂μ - ∫ y', T x y' ∂μ + ∫ x', ∫ y', T x' y' ∂μ ∂μ

variable {μ}

lemma abs_integral_le_of_bound {f : E → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M) :
    |∫ x, f x ∂μ| ≤ M := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := M)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hf x)
  simpa using h

lemma integrable_of_sm_bound {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f : α → ℝ} (hf : StronglyMeasurable f) (M : ℝ) (hM : ∀ x, |f x| ≤ M) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable M
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)

lemma recenter_props {T : E → E → ℝ} (hT : StronglyMeasurable (Function.uncurry T)) (M : ℝ)
    (hTb : ∀ x y, |T x y| ≤ M) :
    StronglyMeasurable (Function.uncurry (recenter μ T)) ∧
      (∀ x y, |recenter μ T x y| ≤ 4 * M) ∧ IsCentered μ μ (recenter μ T) := by
  set A : E → ℝ := fun y => ∫ x', T x' y ∂μ with hA
  set B : E → ℝ := fun x => ∫ y', T x y' ∂μ with hB
  set c : ℝ := ∫ x', ∫ y', T x' y' ∂μ ∂μ with hc
  have hAm : StronglyMeasurable A := hT.integral_prod_left
  have hBm : StronglyMeasurable B := hT.integral_prod_right
  have hAb : ∀ y, |A y| ≤ M := fun y => abs_integral_le_of_bound fun x => hTb x y
  have hBb : ∀ x, |B x| ≤ M := fun x => abs_integral_le_of_bound fun y => hTb x y
  have hcb : |c| ≤ M := abs_integral_le_of_bound hBb
  have hrc : Function.uncurry (recenter μ T) =
      fun q => Function.uncurry T q - A q.2 - B q.1 + c := by
    funext q; rfl
  have hsm : StronglyMeasurable (Function.uncurry (recenter μ T)) := by
    rw [hrc]
    exact ((hT.sub (hAm.comp_measurable measurable_snd)).sub
      (hBm.comp_measurable measurable_fst)).add stronglyMeasurable_const
  have hbd : ∀ x y, |recenter μ T x y| ≤ 4 * M := by
    intro x y
    have h1 := hTb x y; have h2 := hAb y; have h3 := hBb x
    show |T x y - A y - B x + c| ≤ 4 * M
    calc |T x y - A y - B x + c| ≤ |T x y| + |A y| + |B x| + |c| := by
          have := abs_add_le (T x y - A y - B x) c
          have := abs_sub (T x y - A y) (B x)
          have := abs_sub (T x y) (A y)
          linarith
      _ ≤ 4 * M := by linarith
  have hTi : Integrable (Function.uncurry T) (μ.prod μ) :=
    integrable_of_sm_bound hT M fun q => hTb q.1 q.2
  have hTx : ∀ x, Integrable (fun y => T x y) μ := fun x =>
    integrable_of_sm_bound (hT.comp_measurable measurable_prodMk_left) M fun y => hTb x y
  have hTy : ∀ y, Integrable (fun x => T x y) μ := fun y =>
    integrable_of_sm_bound (hT.comp_measurable measurable_prodMk_right) M fun x => hTb x y
  have hAi : Integrable A μ := integrable_of_sm_bound hAm M hAb
  have hBi : Integrable B μ := integrable_of_sm_bound hBm M hBb
  have hswap : ∫ y, A y ∂μ = c := (integral_integral_swap hTi).symm
  have hcx : ∀ x, ∫ y, recenter μ T x y ∂μ = 0 := by
    intro x
    show ∫ y, (T x y - A y - B x + c) ∂μ = 0
    rw [integral_add (f := fun y => T x y - A y - B x) (g := fun _ => c)
        (((hTx x).sub hAi).sub (integrable_const _)) (integrable_const _),
      integral_sub (f := fun y => T x y - A y) (g := fun _ => B x) ((hTx x).sub hAi)
        (integrable_const _),
      integral_sub (f := fun y => T x y) (g := A) (hTx x) hAi,
      integral_const, integral_const, hswap]
    simp [hB]
  have hcy : ∀ y, ∫ x, recenter μ T x y ∂μ = 0 := by
    intro y
    show ∫ x, (T x y - A y - B x + c) ∂μ = 0
    rw [integral_add (f := fun x => T x y - A y - B x) (g := fun _ => c)
        (((hTy y).sub (integrable_const _)).sub hBi) (integrable_const _),
      integral_sub (f := fun x => T x y - A y) (g := B) ((hTy y).sub (integrable_const _)) hBi,
      integral_sub (f := fun x => T x y) (g := fun _ => A y) (hTy y) (integrable_const _),
      integral_const, integral_const]
    simp [hA, hc]
    exact neg_add_cancel _
  refine ⟨hsm, hbd, ?_, Eventually.of_forall hcx, Eventually.of_forall hcy⟩
  exact integrable_of_sm_bound hsm (4 * M) fun q => hbd q.1 q.2

/-- `Π₁` is an `L²` contraction. -/
lemma eLpNorm_integral_left_le {g : E → E → ℝ} (hg : StronglyMeasurable (Function.uncurry g)) :
    eLpNorm (fun y => ∫ x, g x y ∂μ) 2 μ ≤ eLpNorm (Function.uncurry g) 2 (μ.prod μ) := by
  refine ennreal_le_of_sq_le_sq ?_
  rw [← KineticRiesz.Impl.LemMom.lintegral_sq_eq_eLpNorm _ _
      hg.integral_prod_left.aestronglyMeasurable,
    ← KineticRiesz.Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ hg.aestronglyMeasurable,
    lintegral_prod_symm _ ((hg.measurable.enorm.pow_const 2).aemeasurable)]
  refine lintegral_mono fun y => ?_
  calc ‖∫ x, g x y ∂μ‖ₑ ^ 2 ≤ (∫⁻ x, ‖g x y‖ₑ ∂μ) ^ 2 := by
        gcongr; exact enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ x, ‖g x y‖ₑ ^ 2 ∂μ :=
        KineticRiesz.Impl.LemMom.lintegral_pow_le_of_prob μ _
          (hg.comp_measurable measurable_prodMk_right).aestronglyMeasurable 2 (by norm_num)
    _ = ∫⁻ x, ‖Function.uncurry g (x, y)‖ₑ ^ 2 ∂μ := rfl

/-- `Π₂` is an `L²` contraction. -/
lemma eLpNorm_integral_right_le {g : E → E → ℝ} (hg : StronglyMeasurable (Function.uncurry g)) :
    eLpNorm (fun x => ∫ y, g x y ∂μ) 2 μ ≤ eLpNorm (Function.uncurry g) 2 (μ.prod μ) := by
  refine ennreal_le_of_sq_le_sq ?_
  rw [← KineticRiesz.Impl.LemMom.lintegral_sq_eq_eLpNorm _ _
      hg.integral_prod_right.aestronglyMeasurable,
    ← KineticRiesz.Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ hg.aestronglyMeasurable,
    lintegral_prod _ ((hg.measurable.enorm.pow_const 2).aemeasurable)]
  refine lintegral_mono fun x => ?_
  calc ‖∫ y, g x y ∂μ‖ₑ ^ 2 ≤ (∫⁻ y, ‖g x y‖ₑ ∂μ) ^ 2 := by
        gcongr; exact enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ y, ‖g x y‖ₑ ^ 2 ∂μ :=
        KineticRiesz.Impl.LemMom.lintegral_pow_le_of_prob μ _
          (hg.comp_measurable measurable_prodMk_left).aestronglyMeasurable 2 (by norm_num)
    _ = ∫⁻ y, ‖Function.uncurry g (x, y)‖ₑ ^ 2 ∂μ := rfl

lemma ae_of_ae_fst {p : E → Prop} (h : ∀ᵐ x ∂μ, p x) : ∀ᵐ q ∂(μ.prod μ), p q.1 := by
  have hmp : MeasurePreserving (Prod.fst : E × E → E) (μ.prod μ) μ := measurePreserving_fst
  rw [← hmp.map_eq] at h
  exact ae_of_ae_map hmp.measurable.aemeasurable h

lemma ae_of_ae_snd {p : E → Prop} (h : ∀ᵐ x ∂μ, p x) : ∀ᵐ q ∂(μ.prod μ), p q.2 := by
  have hmp : MeasurePreserving (Prod.snd : E × E → E) (μ.prod μ) μ := measurePreserving_snd
  rw [← hmp.map_eq] at h
  exact ae_of_ae_map hmp.measurable.aemeasurable h

lemma ae_swap_of_ae {p : E × E → Prop} (h : ∀ᵐ q ∂(μ.prod μ), p q) :
    ∀ᵐ q ∂(μ.prod μ), p q.swap := by
  have hmp : MeasurePreserving (Prod.swap : E × E → E × E) (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  rw [← hmp.map_eq] at h
  exact ae_of_ae_map hmp.measurable.aemeasurable h

/-- Bounded canonical kernels are `L²`-dense among canonical kernels (l.810-812). -/
theorem exists_bounded_centered_approx (f : E → E → ℝ) (hf : IsCentered μ μ f)
    (hf2 : MemLp (Function.uncurry f) 2 (μ.prod μ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ h : E → E → ℝ, ∃ M : ℝ, Measurable (Function.uncurry h) ∧ (∀ x y, |h x y| ≤ M) ∧
      IsCentered μ μ h ∧
      eLpNorm (Function.uncurry h - Function.uncurry f) 2 (μ.prod μ) ≤ ENNReal.ofReal ε := by
  have hae := hf.1.aestronglyMeasurable
  set f' : E × E → ℝ := hae.mk _ with hf'
  have hf'm : StronglyMeasurable f' := hae.stronglyMeasurable_mk
  have hff' : Function.uncurry f =ᵐ[μ.prod μ] f' := hae.ae_eq_mk
  set F : E → E → ℝ := fun x y => f' (x, y) with hF
  have hFu : Function.uncurry F = f' := rfl
  have hFi : Integrable f' (μ.prod μ) := hf.1.congr hff'
  have hF2 : MemLp f' 2 (μ.prod μ) := (memLp_congr_ae hff').1 hf2
  -- centering of the measurable version
  have hsec1 : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, f x y = F x y := Measure.ae_ae_of_ae_prod hff'
  have hsec2 : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, f x y = F x y :=
    Measure.ae_ae_of_ae_prod (p := fun q : E × E => f q.2 q.1 = F q.2 q.1)
      (ae_swap_of_ae (p := fun q : E × E => f q.1 q.2 = F q.1 q.2) hff')
  have hFc1 : ∀ᵐ x ∂μ, ∫ y, F x y ∂μ = 0 := by
    filter_upwards [hsec1, hf.2.1] with x h1 h2
    rw [← h2]; exact integral_congr_ae (h1.mono fun y hy => hy.symm)
  have hFc2 : ∀ᵐ y ∂μ, ∫ x, F x y ∂μ = 0 := by
    filter_upwards [hsec2, hf.2.2] with y h1 h2
    rw [← h2]; exact integral_congr_ae (h1.mono fun x hx => hx.symm)
  have hFx : ∀ᵐ x ∂μ, Integrable (fun y => F x y) μ := hFi.prod_right_ae
  have hFy : ∀ᵐ y ∂μ, Integrable (fun x => F x y) μ := hFi.prod_left_ae
  -- truncation
  set Tn : ℕ → E → E → ℝ := fun n x y => max (-(n : ℝ)) (min (n : ℝ) (F x y)) with hTn
  have hTnm : ∀ n, StronglyMeasurable (Function.uncurry (Tn n)) := fun n =>
    (measurable_const.max (measurable_const.min hf'm.measurable)).stronglyMeasurable
  have hTnb : ∀ n x y, |Tn n x y| ≤ n := fun n x y =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      (min_le_left _ _)⟩
  have hdiff : ∀ n q, |Function.uncurry (Tn n) q - f' q| ≤ |f' q| := by
    intro n q
    simp only [hTn, Function.uncurry]
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rcases le_total (f' q) 0 with h | h
    · rw [abs_of_nonpos h]
      have e1 : min (n : ℝ) (f' q) = f' q := min_eq_right (by linarith)
      rw [e1]
      rcases le_total (-(n : ℝ)) (f' q) with h' | h'
      · rw [max_eq_right h']; simp; linarith
      · rw [max_eq_left h', abs_le]; constructor <;> linarith
    · rw [abs_of_nonneg h]
      have e1 : max (-(n : ℝ)) (min (n : ℝ) (f' q)) = min (n : ℝ) (f' q) :=
        max_eq_right (le_min (by linarith) (by linarith))
      rw [e1]
      rcases le_total (n : ℝ) (f' q) with h' | h'
      · rw [min_eq_left h', abs_le]; constructor <;> linarith
      · rw [min_eq_right h']; simp; linarith
  have hlim : Tendsto (fun n => ∫⁻ q, ‖Function.uncurry (Tn n) q - f' q‖ₑ ^ 2 ∂(μ.prod μ))
      atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := μ.prod μ)
      (F := fun n q => ‖Function.uncurry (Tn n) q - f' q‖ₑ ^ 2) (f := fun _ => 0)
      (fun q => ‖f' q‖ₑ ^ 2)
      (fun n => (((hTnm n).sub hf'm).measurable.enorm.pow_const 2))
      (fun n => Eventually.of_forall fun q => by
        simp only
        gcongr
        rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hdiff n q))
      (by
        rw [KineticRiesz.Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ hf'm.aestronglyMeasurable]
        exact ENNReal.pow_ne_top hF2.ne)
      (Eventually.of_forall fun q => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈|f' q|⌉₊] with n hn
        have hn' : |f' q| ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
        have e : Function.uncurry (Tn n) q = f' q := by
          simp only [hTn, Function.uncurry]
          rw [abs_le] at hn'
          rw [min_eq_right hn'.2, max_eq_right hn'.1]
        rw [e, sub_self]; simp)
    simpa using h
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((ε / 4) ^ 2) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 _ hpos).exists
  set T := Tn n with hT
  set g : E → E → ℝ := fun x y => T x y - F x y with hg
  have hgm : StronglyMeasurable (Function.uncurry g) := (hTnm n).sub hf'm
  have hgl : eLpNorm (Function.uncurry g) 2 (μ.prod μ) ≤ ENNReal.ofReal (ε / 4) := by
    refine ennreal_le_of_sq_le_sq ?_
    rw [← KineticRiesz.Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ hgm.aestronglyMeasurable,
      ← ENNReal.ofReal_pow (by positivity)]
    exact hn.le
  obtain ⟨hRm, hRb, hRc⟩ := recenter_props (μ := μ) (hTnm n) n (hTnb n)
  refine ⟨recenter μ T, 4 * n, hRm.measurable, hRb, hRc, ?_⟩
  -- the error identity
  set A : E → ℝ := fun y => ∫ x, g x y ∂μ
  set B : E → ℝ := fun x => ∫ y, g x y ∂μ
  set c : ℝ := ∫ x, B x ∂μ
  have hTx : ∀ x, Integrable (fun y => T x y) μ := fun x =>
    integrable_of_sm_bound ((hTnm n).comp_measurable measurable_prodMk_left) n fun y => hTnb n x y
  have hTy : ∀ y, Integrable (fun x => T x y) μ := fun y =>
    integrable_of_sm_bound ((hTnm n).comp_measurable measurable_prodMk_right) n fun x => hTnb n x y
  have hA : ∀ᵐ y ∂μ, ∫ x, T x y ∂μ = A y := by
    filter_upwards [hFc2, hFy] with y h1 h2
    show _ = ∫ x, (T x y - F x y) ∂μ
    rw [integral_sub (hTy y) h2, h1, sub_zero]
  have hB : ∀ᵐ x ∂μ, ∫ y, T x y ∂μ = B x := by
    filter_upwards [hFc1, hFx] with x h1 h2
    show _ = ∫ y, (T x y - F x y) ∂μ
    rw [integral_sub (hTx x) h2, h1, sub_zero]
  have hc : ∫ x', ∫ y', T x' y' ∂μ ∂μ = c := integral_congr_ae hB
  have hid : Function.uncurry (recenter μ T) - Function.uncurry f =ᵐ[μ.prod μ]
      fun q => Function.uncurry g q - A q.2 - B q.1 + c := by
    filter_upwards [hff', ae_of_ae_snd hA, ae_of_ae_fst hB] with q h1 h2 h3
    simp only [Pi.sub_apply, recenter, Function.uncurry, hc, hg] at h1 h2 h3 ⊢
    rw [h2, h3, h1]
    ring
  rw [eLpNorm_congr_ae hid]
  have hAm : StronglyMeasurable A := hgm.integral_prod_left
  have hBm : StronglyMeasurable B := hgm.integral_prod_right
  have hA2 : eLpNorm (fun q : E × E => A q.2) 2 (μ.prod μ) ≤ ENNReal.ofReal (ε / 4) := by
    have := eLpNorm_comp_measurePreserving (p := 2) hAm.aestronglyMeasurable
      (measurePreserving_snd (μ := μ) (ν := μ))
    rw [show (fun q : E × E => A q.2) = A ∘ Prod.snd from rfl, this]
    exact (eLpNorm_integral_left_le hgm).trans hgl
  have hB2 : eLpNorm (fun q : E × E => B q.1) 2 (μ.prod μ) ≤ ENNReal.ofReal (ε / 4) := by
    have := eLpNorm_comp_measurePreserving (p := 2) hBm.aestronglyMeasurable
      (measurePreserving_fst (μ := μ) (ν := μ))
    rw [show (fun q : E × E => B q.1) = B ∘ Prod.fst from rfl, this]
    exact (eLpNorm_integral_right_le hgm).trans hgl
  have hc2 : eLpNorm (fun _ : E × E => c) 2 (μ.prod μ) ≤ ENNReal.ofReal (ε / 4) := by
    rw [eLpNorm_const _ (by norm_num) (NeZero.ne _), measure_univ, ENNReal.one_rpow, mul_one]
    calc ‖c‖ₑ ≤ ∫⁻ x, ‖B x‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
      _ = eLpNorm B 1 μ := (eLpNorm_one_eq_lintegral_enorm hBm.aestronglyMeasurable).symm
      _ ≤ eLpNorm B 2 μ := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
      _ ≤ ENNReal.ofReal (ε / 4) := (eLpNorm_integral_right_le hgm).trans hgl
  have m1 : AEStronglyMeasurable (Function.uncurry g) (μ.prod μ) := hgm.aestronglyMeasurable
  have m2 : AEStronglyMeasurable (fun q : E × E => A q.2) (μ.prod μ) :=
    (hAm.comp_measurable measurable_snd).aestronglyMeasurable
  have m3 : AEStronglyMeasurable (fun q : E × E => B q.1) (μ.prod μ) :=
    (hBm.comp_measurable measurable_fst).aestronglyMeasurable
  have hsplit : (fun q => Function.uncurry g q - A q.2 - B q.1 + c) =
      Function.uncurry g - (fun q : E × E => A q.2) - (fun q : E × E => B q.1) +
        (fun _ : E × E => c) := by
    funext q; rfl
  rw [hsplit]
  calc eLpNorm (Function.uncurry g - (fun q : E × E => A q.2) - (fun q : E × E => B q.1) +
        (fun _ : E × E => c)) 2 (μ.prod μ)
      ≤ eLpNorm (Function.uncurry g - (fun q : E × E => A q.2) - (fun q : E × E => B q.1)) 2
          (μ.prod μ) + eLpNorm (fun _ : E × E => c) 2 (μ.prod μ) :=
        eLpNorm_add_le (by norm_num)
    _ ≤ (eLpNorm (Function.uncurry g - (fun q : E × E => A q.2)) 2 (μ.prod μ) +
          eLpNorm (fun q : E × E => B q.1) 2 (μ.prod μ)) +
          eLpNorm (fun _ : E × E => c) 2 (μ.prod μ) := by
        gcongr; exact eLpNorm_sub_le (by norm_num)
    _ ≤ ((eLpNorm (Function.uncurry g) 2 (μ.prod μ) +
          eLpNorm (fun q : E × E => A q.2) 2 (μ.prod μ)) +
          eLpNorm (fun q : E × E => B q.1) 2 (μ.prod μ)) +
          eLpNorm (fun _ : E × E => c) 2 (μ.prod μ) := by
        gcongr; exact eLpNorm_sub_le (by norm_num)
    _ ≤ ((ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) + ENNReal.ofReal (ε / 4)) +
          ENNReal.ofReal (ε / 4) := by gcongr
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end recenter

section ustatAux

variable {d : ℕ} (μ : Measure (Phase d)) [IsProbabilityMeasure μ]

lemma aesm_ustat {N : ℕ} {f : Phase d → Phase d → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (μ.prod μ)) :
    AEStronglyMeasurable (ustat (N := N) f) (Measure.pi fun _ : Fin N => μ) := by
  have h : ∀ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
      (fun p : Fin N × Fin N => p.1 ≠ p.2),
      AEStronglyMeasurable (fun z : Config d N => f (z p.1) (z p.2))
        (Measure.pi fun _ : Fin N => μ) := fun p hp =>
    hf.comp_measurePreserving (measurePreserving_pair μ (Finset.mem_filter.1 hp).2)
  have hs := Finset.aestronglyMeasurable_fun_sum _ h
  unfold ustat
  exact aestronglyMeasurable_const.mul hs

lemma measurable_ustat {N : ℕ} {f : Phase d → Phase d → ℝ}
    (hf : Measurable (Function.uncurry f)) : Measurable (ustat (N := N) f) := by
  have hp : ∀ p : Fin N × Fin N, Measurable (fun z : Config d N => f (z p.1) (z p.2)) :=
    fun p => (hf.comp ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2)) :
      Measurable (Function.uncurry f ∘ fun z : Config d N => (z p.1, z p.2)))
  unfold ustat
  exact (Finset.measurable_sum _ fun p _ => hp p).const_mul _

lemma ustat_sub {N : ℕ} (f g : Phase d → Phase d → ℝ) :
    ustat (N := N) (fun x y => f x y - g x y) = ustat (N := N) f - ustat (N := N) g := by
  funext z
  simp only [ustat, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

lemma isCentered_sub {f g : Phase d → Phase d → ℝ} (hf : IsCentered μ μ f)
    (hg : IsCentered μ μ g) : IsCentered μ μ (fun x y => f x y - g x y) := by
  refine ⟨hf.1.sub hg.1, ?_, ?_⟩
  · filter_upwards [hf.2.1, hg.2.1, hf.1.prod_right_ae, hg.1.prod_right_ae] with z h1 h2 h3 h4
    have h3' : Integrable (fun z' => f z z') μ := h3
    have h4' : Integrable (fun z' => g z z') μ := h4
    rw [integral_sub h3' h4', h1, h2, sub_zero]
  · filter_upwards [hf.2.2, hg.2.2, hf.1.prod_left_ae, hg.1.prod_left_ae] with z h1 h2 h3 h4
    have h3' : Integrable (fun z' => f z' z) μ := h3
    have h4' : Integrable (fun z' => g z' z) μ := h4
    rw [integral_sub h3' h4', h1, h2, sub_zero]

/-- `E |𝒰(f)| ≤ 2 ‖f‖₂` for canonical `f`, from clause (a). -/
lemma lintegral_abs_ustat_le {N : ℕ} {f : Phase d → Phase d → ℝ} (hf : IsCentered μ μ f) :
    ∫⁻ Z, ENNReal.ofReal |ustat (N := N) f Z| ∂(Measure.pi fun _ : Fin N => μ) ≤
      2 * eLpNorm (Function.uncurry f) 2 (μ.prod μ) := by
  have hm := aesm_ustat μ (N := N) hf.1.aestronglyMeasurable
  calc ∫⁻ Z, ENNReal.ofReal |ustat (N := N) f Z| ∂(Measure.pi fun _ : Fin N => μ)
      = eLpNorm (ustat (N := N) f) 1 (Measure.pi fun _ : Fin N => μ) := by
        rw [eLpNorm_one_eq_lintegral_enorm hm]
        exact lintegral_congr fun Z => (Real.enorm_eq_ofReal_abs _).symm
    _ ≤ eLpNorm (ustat (N := N) f) 2 (Measure.pi fun _ : Fin N => μ) :=
        eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    _ ≤ _ := lem_stats_a N μ f hf

end ustatAux

/-- The absolute constant `A` of the bounded-kernel tail bound. -/
@[expose] noncomputable def Atail : ℝ := 576 * Real.exp 3

lemma Atail_pos : 0 < Atail := by unfold Atail; positivity

lemma ofReal_posPart_le (u a : ℝ) (ha : 0 < a) (j : ℕ) (hj : 1 ≤ j) :
    ENNReal.ofReal (|u| - a) ≤ ‖u‖ₑ ^ j * (ENNReal.ofReal (a ^ (j - 1)))⁻¹ := by
  rcases le_or_gt |u| a with h | h
  · rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact zero_le
  · have key : |u| - a ≤ |u| ^ j / a ^ (j - 1) := by
      have h2 : |u| ≤ |u| ^ j / a ^ (j - 1) := by
        rw [le_div_iff₀ (pow_pos ha _)]
        calc |u| * a ^ (j - 1) ≤ |u| * |u| ^ (j - 1) := by gcongr
          _ = |u| ^ j := by rw [← pow_succ']; congr 1; omega
      linarith
    calc ENNReal.ofReal (|u| - a) ≤ ENNReal.ofReal (|u| ^ j / a ^ (j - 1)) :=
          ENNReal.ofReal_le_ofReal key
      _ = _ := by
        rw [ENNReal.ofReal_div_of_pos (pow_pos ha _), ENNReal.ofReal_pow (abs_nonneg _),
          ← Real.enorm_eq_ofReal_abs, div_eq_mul_inv]

/-- The real inequality closing S-c1. -/
lemma tail_real_ineq (L' q : ℝ) (hL' : 0 < L') (hq : 1 ≤ q) (j : ℕ) (hj1 : 1 ≤ j)
    (hjq : q ≤ j) (hj3 : (j : ℝ) ≤ 3 * q) :
    (48 * j * (4 * L')) ^ j / (Atail * L' * q) ^ (j - 1) ≤ Atail * L' * Real.exp (-q) := by
  have hA := Atail_pos
  set y := Atail * L' * q with hy
  have hy0 : 0 < y := by positivity
  set x := 48 * (j : ℝ) * (4 * L') with hx
  have hx0 : 0 ≤ x := by positivity
  have e1 : x ^ j / y ^ (j - 1) = y * (x / y) ^ j := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel, div_pow, pow_succ y k]
    field_simp
  have e2 : x / y ≤ Real.exp (-3) := by
    rw [div_le_iff₀ hy0, hy, Atail, Real.exp_neg]
    have h3 : Real.exp 3 * (Real.exp 3)⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_pos 3).ne'
    have : (Real.exp 3)⁻¹ * (576 * Real.exp 3 * L' * q) = 576 * L' * q := by
      calc (Real.exp 3)⁻¹ * (576 * Real.exp 3 * L' * q)
          = (Real.exp 3 * (Real.exp 3)⁻¹) * (576 * L' * q) := by ring
        _ = 576 * L' * q := by rw [h3, one_mul]
    rw [this, hx]
    nlinarith
  have e3 : (x / y) ^ j ≤ Real.exp (-q) * Real.exp (-(2 * q)) := by
    calc (x / y) ^ j ≤ Real.exp (-3) ^ j := pow_le_pow_left₀ (div_nonneg hx0 hy0.le) e2 j
      _ = Real.exp (j * (-3)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-q + -(2 * q)) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (-q) * Real.exp (-(2 * q)) := Real.exp_add _ _
  have e4 : q * Real.exp (-(2 * q)) ≤ 1 := by
    have h1 : 2 * q + 1 ≤ Real.exp (2 * q) := Real.add_one_le_exp _
    have h2 : Real.exp (2 * q) * Real.exp (-(2 * q)) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : 0 < Real.exp (-(2 * q)) := Real.exp_pos _
    nlinarith
  rw [e1]
  calc y * (x / y) ^ j ≤ y * (Real.exp (-q) * Real.exp (-(2 * q))) := by gcongr
    _ = Atail * L' * Real.exp (-q) * (q * Real.exp (-(2 * q))) := by rw [hy]; ring
    _ ≤ Atail * L' * Real.exp (-q) * 1 := by gcongr
    _ = Atail * L' * Real.exp (-q) := mul_one _

/-- **S-c1**: eq:tail for a bounded canonical kernel (l.803-809). -/
theorem tail_bounded {d : ℕ} (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
    (h : Phase d → Phase d → ℝ) (hm : Measurable (Function.uncurry h)) (M : ℝ)
    (hM : ∀ x y, |h x y| ≤ M) (hc : IsCentered μ μ h) (L' : ℝ) (hL' : 0 < L')
    (hh : eLpNorm (Function.uncurry h) 2 (μ.prod μ) ≤ ENNReal.ofReal L') (q : ℝ) (hq : 1 ≤ q) :
    limsup (fun N => ∫⁻ Z, ENNReal.ofReal (|ustat (N := N) h Z| - Atail * L' * q)
      ∂(Measure.pi fun _ : Fin N => μ)) atTop ≤ ENNReal.ofReal (Atail * L' * Real.exp (-q)) := by
  set j : ℕ := 2 * ⌈q / 2⌉₊ with hj
  have hjq : q ≤ j := by
    have := Nat.le_ceil (q / 2); rw [hj]; push_cast; linarith
  have hj3 : (j : ℝ) ≤ 3 * q := by
    have := Nat.ceil_lt_add_one (show 0 ≤ q / 2 by linarith); rw [hj]; push_cast; linarith
  have hj2 : 2 ≤ j := by
    have : 0 < ⌈q / 2⌉₊ := Nat.ceil_pos.2 (by linarith)
    omega
  have hje : Even j := even_two_mul _
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 0)
  have hA := Atail_pos
  set a : ℝ := Atail * L' * q with ha
  have ha0 : 0 < a := by positivity
  set s : ℝ := Real.sqrt (2 * j)
  set r : ℕ → ℝ := fun N => 48 * j * (4 * L' + s * ((N : ℝ) ^ (-(1 / 2 : ℝ))) * (4 * M) +
    j * ((N : ℝ)⁻¹) * (4 * M)) with hr
  -- row/column and sup norms
  have hrow : ∀ z, eLpNorm (h z) 2 μ ≤ ENNReal.ofReal M := fun z => by
    have := eLpNorm_le_of_ae_bound (p := 2) (μ := μ) (f := h z) (C := M)
      (hm.comp measurable_prodMk_left).aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hM z y)
    simpa using this
  have hcol : ∀ z, eLpNorm (fun z' => h z' z) 2 μ ≤ ENNReal.ofReal M := fun z => by
    have := eLpNorm_le_of_ae_bound (p := 2) (μ := μ) (f := fun z' => h z' z) (C := M)
      (hm.comp measurable_prodMk_right).aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hM y z)
    simpa using this
  have hdd : max (essSup (fun z => eLpNorm (h z) 2 μ) μ)
      (essSup (fun z => eLpNorm (fun z' => h z' z) 2 μ) μ) ≤ ENNReal.ofReal M :=
    max_le (essSup_le_of_ae_le _ (Eventually.of_forall hrow))
      (essSup_le_of_ae_le _ (Eventually.of_forall hcol))
  have hmm : eLpNorm (Function.uncurry h) ∞ (μ.prod μ) ≤ ENNReal.ofReal M := by
    have := eLpNorm_le_of_ae_bound (p := ∞) (μ := μ.prod μ) (f := Function.uncurry h) (C := M)
      hm.aestronglyMeasurable
      (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hM q.1 q.2)
    simpa using this
  -- the moment bound for each `N ≥ 2`
  have hmom : ∀ N : ℕ, 1 < N → eLpNorm (ustat (N := N) h) j (Measure.pi fun _ : Fin N => μ) ≤
      ENNReal.ofReal (r N) := by
    intro N hN
    refine (ustat_moment_le hN μ h hc j hje hj2).trans ?_
    have hN0 : (0 : ℝ) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hN1 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    calc ENNReal.ofReal (48 * j) * (4 * eLpNorm (Function.uncurry h) 2 (μ.prod μ) +
          ENNReal.ofReal s * ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) *
            (4 * max (essSup (fun z => eLpNorm (h z) 2 μ) μ)
              (essSup (fun z => eLpNorm (fun z' => h z' z) 2 μ) μ)) +
          ENNReal.ofReal (j : ℝ) * ENNReal.ofReal ((N : ℝ)⁻¹) *
            (4 * eLpNorm (Function.uncurry h) ∞ (μ.prod μ)))
        ≤ ENNReal.ofReal (48 * j) * (4 * ENNReal.ofReal L' +
          ENNReal.ofReal s * ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) * (4 * ENNReal.ofReal M) +
          ENNReal.ofReal (j : ℝ) * ENNReal.ofReal ((N : ℝ)⁻¹) * (4 * ENNReal.ofReal M)) := by
          gcongr
      _ = ENNReal.ofReal (r N) := by
          have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
          rw [h4, hr]
          simp only
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 48 * j),
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ s * (N : ℝ) ^ (-(1 / 2 : ℝ))),
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ s),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (j : ℝ) * (N : ℝ)⁻¹),
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (j : ℝ)),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  -- pointwise Markov-type bound
  have hbound : ∀ N : ℕ, 1 < N →
      ∫⁻ Z, ENNReal.ofReal (|ustat (N := N) h Z| - a) ∂(Measure.pi fun _ : Fin N => μ) ≤
        ENNReal.ofReal (r N ^ j / a ^ (j - 1)) := by
    intro N hN
    have hUm := (measurable_ustat (N := N) hm).aestronglyMeasurable
      (μ := Measure.pi fun _ : Fin N => μ)
    have hr0 : 0 ≤ r N := by
      simp only [hr]
      have : (0 : ℝ) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      positivity
    calc ∫⁻ Z, ENNReal.ofReal (|ustat (N := N) h Z| - a) ∂(Measure.pi fun _ : Fin N => μ)
        ≤ ∫⁻ Z, ‖ustat (N := N) h Z‖ₑ ^ j * (ENNReal.ofReal (a ^ (j - 1)))⁻¹
            ∂(Measure.pi fun _ : Fin N => μ) :=
          lintegral_mono fun Z => ofReal_posPart_le _ a ha0 j (by omega)
      _ = (∫⁻ Z, ‖ustat (N := N) h Z‖ₑ ^ j ∂(Measure.pi fun _ : Fin N => μ)) *
            (ENNReal.ofReal (a ^ (j - 1)))⁻¹ :=
          lintegral_mul_const _ ((measurable_ustat (N := N) hm).enorm.pow_const j)
      _ = eLpNorm (ustat (N := N) h) j (Measure.pi fun _ : Fin N => μ) ^ j *
            (ENNReal.ofReal (a ^ (j - 1)))⁻¹ := by
          rw [KineticRiesz.Impl.LemMom.eLpNorm_nat_pow _ _ hUm j (by omega)]
      _ ≤ ENNReal.ofReal (r N) ^ j * (ENNReal.ofReal (a ^ (j - 1)))⁻¹ := by
          gcongr; exact hmom N hN
      _ = ENNReal.ofReal (r N ^ j / a ^ (j - 1)) := by
          rw [ENNReal.ofReal_div_of_pos (pow_pos ha0 _), ENNReal.ofReal_pow hr0, div_eq_mul_inv]
  -- limit of the upper bound
  have hrlim : Tendsto r atTop (𝓝 (48 * j * (4 * L'))) := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    have := ((((h1.const_mul s).mul_const (4 * M)).const_add (4 * L')).add
      ((h2.const_mul (j : ℝ)).mul_const (4 * M))).const_mul (48 * (j : ℝ))
    simpa [hr] using this
  have hblim : Tendsto (fun N => ENNReal.ofReal (r N ^ j / a ^ (j - 1))) atTop
      (𝓝 (ENNReal.ofReal ((48 * j * (4 * L')) ^ j / a ^ (j - 1)))) :=
    ENNReal.tendsto_ofReal ((hrlim.pow j).div_const _)
  calc limsup (fun N => ∫⁻ Z, ENNReal.ofReal (|ustat (N := N) h Z| - a)
        ∂(Measure.pi fun _ : Fin N => μ)) atTop
      ≤ limsup (fun N => ENNReal.ofReal (r N ^ j / a ^ (j - 1))) atTop := by
        refine limsup_le_limsup ?_
        filter_upwards [eventually_gt_atTop 1] with N hN
        exact hbound N hN
    _ = ENNReal.ofReal ((48 * j * (4 * L')) ^ j / a ^ (j - 1)) := hblim.limsup_eq
    _ ≤ ENNReal.ofReal (Atail * L' * Real.exp (-q)) :=
        ENNReal.ofReal_le_ofReal (tail_real_ineq L' q hL' hq j (by omega) hjq hj3)

/-- **lem:stats (c)** (eq:tail), node S-c2. -/
theorem lem_stats_c {d : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
      (bN : ℕ → Phase d → Phase d → ℝ) (b : Phase d → Phase d → ℝ) (L q : ℝ),
      (∀ N, IsCentered μ μ (bN N)) →
      AEStronglyMeasurable (Function.uncurry b) (μ.prod μ) →
      Tendsto (fun N => eLpNorm (Function.uncurry (bN N) - Function.uncurry b) 2 (μ.prod μ))
        atTop (𝓝 0) →
      0 ≤ L → eLpNorm (Function.uncurry b) 2 (μ.prod μ) ≤ ENNReal.ofReal L → 1 ≤ q →
      limsup (fun N => ∫⁻ Z, ENNReal.ofReal (|ustat (N := N) (bN N) Z| - C * L * q)
          ∂(Measure.pi fun _ : Fin N => μ)) atTop ≤ ENNReal.ofReal (C * L * Real.exp (-q)) := by
  have hA := Atail_pos
  refine ⟨2 * Atail, by positivity, ?_⟩
  intro μ _ bN b L q hcen hbm hconv hL hbL hq
  set D : ℕ → ℝ≥0∞ := fun N => eLpNorm (Function.uncurry (bN N) - Function.uncurry b) 2
    (μ.prod μ) with hD
  have hbNm : ∀ N, AEStronglyMeasurable (Function.uncurry (bN N)) (μ.prod μ) := fun N =>
    (hcen N).1.aestronglyMeasurable
  -- `‖b_N - g‖₂ ≤ D N + ‖b - g‖₂`
  have htri : ∀ N (g : Phase d → Phase d → ℝ),
      AEStronglyMeasurable (Function.uncurry g) (μ.prod μ) →
      eLpNorm (Function.uncurry (fun x y => bN N x y - g x y)) 2 (μ.prod μ) ≤
        D N + eLpNorm (Function.uncurry b - Function.uncurry g) 2 (μ.prod μ) := by
    intro N g hg
    have e : Function.uncurry (fun x y => bN N x y - g x y) =
        (Function.uncurry (bN N) - Function.uncurry b) +
          (Function.uncurry b - Function.uncurry g) := by
      funext q; simp [Function.uncurry]
    rw [e]
    exact eLpNorm_add_le (by norm_num)
  rcases hL.eq_or_lt with hL0 | hLpos
  · -- `L = 0`: second moment bound (clause (a))
    subst hL0
    have hb0 : eLpNorm (Function.uncurry b) 2 (μ.prod μ) = 0 := by
      simpa using hbL
    have hle : ∀ N, ∫⁻ Z, ENNReal.ofReal (|ustat (N := N) (bN N) Z| - 2 * Atail * 0 * q)
        ∂(Measure.pi fun _ : Fin N => μ) ≤ 2 * D N := by
      intro N
      have hzero : (fun x y => bN N x y - (fun _ _ => (0 : ℝ)) x y) = bN N := by
        funext x y; simp
      calc ∫⁻ Z, ENNReal.ofReal (|ustat (N := N) (bN N) Z| - 2 * Atail * 0 * q)
            ∂(Measure.pi fun _ : Fin N => μ)
          = ∫⁻ Z, ENNReal.ofReal |ustat (N := N) (bN N) Z| ∂(Measure.pi fun _ : Fin N => μ) := by
            simp
        _ ≤ 2 * eLpNorm (Function.uncurry (bN N)) 2 (μ.prod μ) :=
            lintegral_abs_ustat_le μ (hcen N)
        _ ≤ 2 * (D N + eLpNorm (Function.uncurry b - Function.uncurry (fun _ _ => (0 : ℝ))) 2
              (μ.prod μ)) := by
            gcongr
            have := htri N (fun _ _ => 0) aestronglyMeasurable_const
            rwa [hzero] at this
        _ = 2 * D N := by
            have e : Function.uncurry b - Function.uncurry (fun _ _ : Phase d => (0 : ℝ)) =
                Function.uncurry b := by funext q; simp [Function.uncurry]
            rw [e, hb0, add_zero]
    have hlim : Tendsto (fun N => 2 * D N) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul hconv (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
      simpa using this
    calc limsup _ atTop ≤ limsup (fun N => 2 * D N) atTop :=
          limsup_le_limsup (Eventually.of_forall hle)
      _ = 0 := hlim.limsup_eq
      _ ≤ _ := zero_le
  · -- `L > 0`: approximation by a bounded canonical kernel
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    set ε : ℝ := min L ((η : ℝ) / 4) with hε
    have hε0 : 0 < ε := lt_min hLpos (by positivity)
    have hεL : ε ≤ L := min_le_left _ _
    have hεη : 4 * ε ≤ η := by have := min_le_right L ((η : ℝ) / 4); linarith
    obtain ⟨N0, hN0⟩ := (ENNReal.tendsto_nhds_zero.1 hconv (ENNReal.ofReal (ε / 2))
      (ENNReal.ofReal_pos.2 (by positivity))).exists
    have hb2 : MemLp (Function.uncurry (bN N0)) 2 (μ.prod μ) := by
      have e : Function.uncurry (bN N0) =
          (Function.uncurry (bN N0) - Function.uncurry b) + Function.uncurry b := by
        funext q; simp
      show eLpNorm _ 2 _ < ∞
      rw [e]
      refine lt_of_le_of_lt (eLpNorm_add_le (by norm_num)) ?_
      exact ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt hN0 ENNReal.ofReal_lt_top,
        lt_of_le_of_lt hbL ENNReal.ofReal_lt_top⟩
    obtain ⟨h, M, hm, hM, hc, hh⟩ :=
      exists_bounded_centered_approx (bN N0) (hcen N0) hb2 (ε / 2) (by positivity)
    have hhm : AEStronglyMeasurable (Function.uncurry h) (μ.prod μ) := hm.aestronglyMeasurable
    -- `‖b - h‖₂ ≤ ε`
    have hbh : eLpNorm (Function.uncurry b - Function.uncurry h) 2 (μ.prod μ) ≤
        ENNReal.ofReal ε := by
      have e : Function.uncurry b - Function.uncurry h =
          -(Function.uncurry (bN N0) - Function.uncurry b) +
            -(Function.uncurry h - Function.uncurry (bN N0)) := by
        funext q; simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring
      rw [e]
      calc eLpNorm (-(Function.uncurry (bN N0) - Function.uncurry b) +
            -(Function.uncurry h - Function.uncurry (bN N0))) 2 (μ.prod μ)
          ≤ eLpNorm (-(Function.uncurry (bN N0) - Function.uncurry b)) 2 (μ.prod μ) +
            eLpNorm (-(Function.uncurry h - Function.uncurry (bN N0))) 2 (μ.prod μ) :=
            eLpNorm_add_le (by norm_num)
        _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
            rw [eLpNorm_neg, eLpNorm_neg]; gcongr
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    -- `‖h‖₂ ≤ 2L`
    have hh2 : eLpNorm (Function.uncurry h) 2 (μ.prod μ) ≤ ENNReal.ofReal (2 * L) := by
      have e : Function.uncurry h = Function.uncurry b + -(Function.uncurry b - Function.uncurry h) := by
        funext q; simp
      rw [e]
      calc eLpNorm (Function.uncurry b + -(Function.uncurry b - Function.uncurry h)) 2 (μ.prod μ)
          ≤ eLpNorm (Function.uncurry b) 2 (μ.prod μ) +
            eLpNorm (-(Function.uncurry b - Function.uncurry h)) 2 (μ.prod μ) :=
            eLpNorm_add_le (by norm_num)
        _ ≤ ENNReal.ofReal L + ENNReal.ofReal ε := by rw [eLpNorm_neg]; gcongr
        _ ≤ ENNReal.ofReal (2 * L) := by
            rw [← ENNReal.ofReal_add hL hε0.le]; exact ENNReal.ofReal_le_ofReal (by linarith)
    -- pointwise comparison
    set Th : ℕ → ℝ≥0∞ := fun N => ∫⁻ Z, ENNReal.ofReal (|ustat (N := N) h Z| - Atail * (2 * L) * q)
      ∂(Measure.pi fun _ : Fin N => μ) with hTh
    have hcmp : ∀ N, ∫⁻ Z, ENNReal.ofReal (|ustat (N := N) (bN N) Z| - 2 * Atail * L * q)
        ∂(Measure.pi fun _ : Fin N => μ) ≤ (2 * (D N + ENNReal.ofReal ε)) + Th N := by
      intro N
      have hdiffc := isCentered_sub μ (hcen N) hc
      have hpt : ∀ Z, ENNReal.ofReal (|ustat (N := N) (bN N) Z| - 2 * Atail * L * q) ≤
          ENNReal.ofReal |ustat (N := N) (fun x y => bN N x y - h x y) Z| +
            ENNReal.ofReal (|ustat (N := N) h Z| - Atail * (2 * L) * q) := by
        intro Z
        rw [ustat_sub]
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_add_le)
        simp only [Pi.sub_apply]
        have := abs_add_le (ustat (N := N) (bN N) Z - ustat (N := N) h Z) (ustat (N := N) h Z)
        rw [sub_add_cancel] at this
        linarith
      have hmeas : AEMeasurable (fun Z => ENNReal.ofReal
          |ustat (N := N) (fun x y => bN N x y - h x y) Z|) (Measure.pi fun _ : Fin N => μ) :=
        (aesm_ustat μ (N := N) hdiffc.1.aestronglyMeasurable).norm.aemeasurable.ennreal_ofReal
      calc ∫⁻ Z, ENNReal.ofReal (|ustat (N := N) (bN N) Z| - 2 * Atail * L * q)
            ∂(Measure.pi fun _ : Fin N => μ)
          ≤ ∫⁻ Z, (ENNReal.ofReal |ustat (N := N) (fun x y => bN N x y - h x y) Z| +
              ENNReal.ofReal (|ustat (N := N) h Z| - Atail * (2 * L) * q))
              ∂(Measure.pi fun _ : Fin N => μ) := lintegral_mono hpt
        _ = ∫⁻ Z, ENNReal.ofReal |ustat (N := N) (fun x y => bN N x y - h x y) Z|
              ∂(Measure.pi fun _ : Fin N => μ) + Th N := lintegral_add_left' hmeas _
        _ ≤ 2 * eLpNorm (Function.uncurry (fun x y => bN N x y - h x y)) 2 (μ.prod μ) + Th N := by
            gcongr; exact lintegral_abs_ustat_le μ hdiffc
        _ ≤ 2 * (D N + ENNReal.ofReal ε) + Th N := by
            gcongr; exact (htri N h hhm).trans (by gcongr)
    have hev : ∀ᶠ N in atTop, D N ≤ ENNReal.ofReal ε :=
      ENNReal.tendsto_nhds_zero.1 hconv _ (ENNReal.ofReal_pos.2 hε0)
    have hTlim := tail_bounded μ h hm M hM hc (2 * L) (by positivity) hh2 q hq
    set c0 : ℝ≥0∞ := 2 * (ENNReal.ofReal ε + ENNReal.ofReal ε) with hc0
    calc limsup (fun N => ∫⁻ Z, ENNReal.ofReal (|ustat (N := N) (bN N) Z| - 2 * Atail * L * q)
          ∂(Measure.pi fun _ : Fin N => μ)) atTop
        ≤ limsup (fun N => c0 + Th N) atTop := by
          refine limsup_le_limsup ?_
          filter_upwards [hev] with N hN
          refine (hcmp N).trans ?_
          rw [hc0]
          gcongr
      _ = c0 + limsup Th atTop :=
          limsup_const_add atTop Th c0 (by isBoundedDefault) (by isBoundedDefault)
      _ ≤ c0 + ENNReal.ofReal (Atail * (2 * L) * Real.exp (-q)) := by gcongr
      _ = ENNReal.ofReal (2 * Atail * L * Real.exp (-q)) + ENNReal.ofReal (4 * ε) := by
          rw [add_comm, hc0, ← ENNReal.ofReal_add hε0.le hε0.le,
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 2 <;> ring
      _ ≤ ENNReal.ofReal (2 * Atail * L * Real.exp (-q)) + η := by
          gcongr
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal hεη

end KineticRiesz.Impl.LaneB.LemStats
