module

public import KineticRiesz.Impl.LaneA.LocalFlowGlobal
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# A, L1 (lem:local): global flows, their inverses and the variational identities

- `IsGFlow G Y`: `Y` is a global flow of `G` from time `0` (continuous in `t`, integral equation for all `t`);
- `exists_gflow`, `gflow_unique`, `gflow_isJC`, `gflow_bounds` (bounds depend only on `(B, T, Cs)`);
- inverse: the flow of `reflF H t` evaluated at time `t`;
- `hasFDerivAt_integral_param`: differentiation under `∫ in 0..t` (jointly continuous derivative);
- first and second variational identities.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA.LocalFlow

open Set MeasureTheory Filter Topology
open scoped ContDiff NNReal

section GFlow

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
variable {Cs : ℕ → ℝ}

/-- `Y` is a global flow of `G` from time `0`. -/
@[expose] def IsGFlow (G : ℝ → B → B) (Y : ℝ → B → B) : Prop :=
  (∀ z, Continuous (fun t => Y t z)) ∧ ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, G u (Y u z)

theorem infty_ne_zero' : (∞ : WithTop ℕ∞) ≠ 0 := by simp

theorem exists_pair {G : ℝ → B → B} (hG : IsJC G) (hb : HasDerivBounds Cs G) :
    ∃ Up Um : B → ℝ → B, (∀ T, 0 ≤ T → IsSolFam G T Up) ∧
      ∀ T, 0 ≤ T → IsSolFam (reflF G 0) T Um := by
  obtain ⟨Up, hUp⟩ := exists_global_fwd hG hb
  obtain ⟨Um, hUm⟩ := exists_global_fwd (isJC_reflF hG 0) (hasDerivBounds_reflF hb 0)
  exact ⟨Up, Um, hUp, hUm⟩

theorem twoSided_isJC {G : ℝ → B → B} (hG : IsJC G) (hb : HasDerivBounds Cs G) {Up Um : B → ℝ → B}
    (hUp : ∀ T, 0 ≤ T → IsSolFam G T Up) (hUm : ∀ T, 0 ≤ T → IsSolFam (reflF G 0) T Um) :
    IsJC (twoSided Up Um) :=
  ⟨twoSided_contDiff hG hb hUp hUm, twoSided_jointCont hG hb hUp hUm⟩

theorem gflow_eq {G : ℝ → B → B} (hG : IsJC G) (hb : HasDerivBounds Cs G) {Y : ℝ → B → B}
    (hY : IsGFlow G Y) {Up Um : B → ℝ → B}
    (hUp : ∀ T, 0 ≤ T → IsSolFam G T Up) (hUm : ∀ T, 0 ≤ T → IsSolFam (reflF G 0) T Um) :
    Y = twoSided Up Um := by
  funext t z
  exact twoSided_unique hG hb hUp hUm z (fun s => Y s z) (hY.1 z) (fun s => hY.2 s z) t

theorem exists_gflow {G : ℝ → B → B} (hG : IsJC G) (hb : HasDerivBounds Cs G) :
    ∃ Y, IsGFlow G Y := by
  obtain ⟨Up, Um, hUp, hUm⟩ := exists_pair hG hb
  refine ⟨twoSided Up Um, fun z => ?_, twoSided_eq hUp hUm⟩
  exact (twoSided_isJC hG hb hUp hUm).continuous.comp (continuous_id.prodMk continuous_const)

theorem gflow_isJC {G : ℝ → B → B} (hG : IsJC G) (hb : HasDerivBounds Cs G) {Y : ℝ → B → B}
    (hY : IsGFlow G Y) : IsJC Y := by
  obtain ⟨Up, Um, hUp, hUm⟩ := exists_pair hG hb
  rw [gflow_eq hG hb hY hUp hUm]
  exact twoSided_isJC hG hb hUp hUm

theorem gflow_unique {G : ℝ → B → B} (hG : IsJC G) (hb : HasDerivBounds Cs G) {Y : ℝ → B → B}
    (hY : IsGFlow G Y) (z : B) (y : ℝ → B) (hy : Continuous y)
    (he : ∀ t, y t = z + ∫ u in (0 : ℝ)..t, G u (y u)) (t : ℝ) : y t = Y t z := by
  obtain ⟨Up, Um, hUp, hUm⟩ := exists_pair hG hb
  rw [gflow_eq hG hb hY hUp hUm]
  exact twoSided_unique hG hb hUp hUm z y hy he t

theorem gflow_zero {G : ℝ → B → B} {Y : ℝ → B → B} (hY : IsGFlow G Y) (z : B) : Y 0 z = z := by
  rw [hY.2 0 z, intervalIntegral.integral_same, add_zero]

/-- Bounds on `[-T, T]` that depend only on `(B, T, Cs)`. -/
theorem gflow_bounds (T : ℝ) (hT : 0 ≤ T) (Cs : ℕ → ℝ) :
    ∃ C : ℕ → ℝ, ∀ (G Y : ℝ → B → B), IsJC G → HasDerivBounds Cs G → IsGFlow G Y →
      ∀ j, 1 ≤ j → ∀ t ∈ Icc (-T) T, ∀ z, ‖iteratedFDeriv ℝ j (Y t) z‖ ≤ C j := by
  obtain ⟨C, hC⟩ := twoSided_bounds (B := B) T hT Cs
  refine ⟨C, fun G Y hG hb hY j hj t ht z => ?_⟩
  obtain ⟨Up, Um, hUp, hUm⟩ := exists_pair hG hb
  rw [gflow_eq hG hb hY hUp hUm]
  exact hC G Up Um hG hb hUp hUm j hj t ht z

theorem reflF_reflF (G : ℝ → B → B) (c : ℝ) : reflF (reflF G c) c = G := by
  funext r y
  simp [reflF]

/-- The flow of `reflF G t`, evaluated at time `t`, inverts `Y t` on the left. -/
theorem gflow_left_inv {G : ℝ → B → B} (hG : IsJC G) (hb : HasDerivBounds Cs G) {Y K : ℝ → B → B}
    (hY : IsGFlow G Y) (t : ℝ) (hK : IsGFlow (reflF G t) K) (z : B) : K t (Y t z) = z := by
  have hrev := reverse_solution hG.continuous (hY.1 z) (fun s => hY.2 s z) t
  have hu := gflow_unique (isJC_reflF hG t) (hasDerivBounds_reflF hb t) hK (Y t z)
    (fun r => Y (t - r) z) ((hY.1 z).comp (continuous_const.sub continuous_id)) hrev t
  rw [← hu, sub_self, gflow_zero hY]

theorem gflow_right_inv {G : ℝ → B → B} (hG : IsJC G) (hb : HasDerivBounds Cs G) {Y K : ℝ → B → B}
    (hY : IsGFlow G Y) (t : ℝ) (hK : IsGFlow (reflF G t) K) (w : B) : Y t (K t w) = w := by
  have hrev := reverse_solution (isJC_reflF hG t).continuous (hK.1 w) (fun s => hK.2 s w) t
  rw [reflF_reflF] at hrev
  have hu := gflow_unique hG hb hY (K t w) (fun r => K (t - r) w)
    ((hK.1 w).comp (continuous_const.sub continuous_id)) hrev t
  rw [← hu, sub_self, gflow_zero hK]

theorem lipschitz_of_iteratedFDeriv_one {f : B → B} (hf : ContDiff ℝ ∞ f) {C : ℝ}
    (hC : ∀ x, ‖iteratedFDeriv ℝ 1 f x‖ ≤ C) (a b : B) : ‖f a - f b‖ ≤ C * ‖a - b‖ := by
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
    (fun x _ => (hf.differentiable infty_ne_zero') x)
    (fun x _ => (norm_fderiv_eq_norm_iteratedFDeriv_one' f x).le.trans (hC x)) (mem_univ b) (mem_univ a)
  exact this

end GFlow

section Param

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiation under `∫ in 0..t` for a jointly continuous family with jointly continuous
derivative. -/
theorem hasFDerivAt_integral_param {F : ℝ → B → E} {F' : ℝ → B → (B →L[ℝ] E)}
    (hF : Continuous (fun p : ℝ × B => F p.1 p.2)) (hF' : Continuous (fun p : ℝ × B => F' p.1 p.2))
    (hd : ∀ u z, HasFDerivAt (F u) (F' u z) z) (t : ℝ) (z₀ : B) :
    HasFDerivAt (fun z => ∫ u in (0 : ℝ)..t, F u z) (∫ u in (0 : ℝ)..t, F' u z₀) z₀ := by
  have : ProperSpace B := FiniteDimensional.proper_real B
  obtain ⟨M, hM⟩ := (isCompact_uIcc.prod (isCompact_closedBall z₀ 1)).exists_bound_of_continuousOn
    hF'.continuousOn
  have hFz : ∀ z, Continuous (fun u => F u z) := fun z =>
    hF.comp (continuous_id.prodMk continuous_const)
  have hF'z : ∀ z, Continuous (fun u => F' u z) := fun z =>
    hF'.comp (continuous_id.prodMk continuous_const)
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun z u => F u z)
    (F' := fun z u => F' u z) (bound := fun _ => M) (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => (hFz z).aestronglyMeasurable) ((hFz z₀).intervalIntegrable _ _)
    (hF'z z₀).aestronglyMeasurable ?_ intervalIntegrable_const ?_
  · exact ae_of_all _ fun u hu z hz =>
      hM (u, z) ⟨uIoc_subset_uIcc hu, Metric.ball_subset_closedBall hz⟩
  · exact ae_of_all _ fun u _ z _ => hd u z

end Param

section Inverse

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
variable {Cs : ℕ → ℝ}

/-- Joint continuity of the inverse `(t, z) ↦ K t t z`. -/
theorem inv_continuous {H : ℝ → B → B} (hH : IsJC H) (hb : HasDerivBounds Cs H) {Y : ℝ → B → B}
    (hY : IsGFlow H Y) {K : ℝ → ℝ → B → B} (hK : ∀ c, IsGFlow (reflF H c) (K c)) :
    Continuous (fun p : ℝ × B => K p.1 p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, z₀⟩
  obtain ⟨C, hC⟩ := gflow_bounds (B := B) (|t₀| + 1) (by positivity) Cs
  have hL : ∀ t, |t| ≤ |t₀| + 1 → ∀ a b, ‖K t t a - K t t b‖ ≤ C 1 * ‖a - b‖ := fun t ht a b =>
    lipschitz_of_iteratedFDeriv_one
      ((gflow_isJC (isJC_reflF hH t) (hasDerivBounds_reflF hb t) (hK t)).1 t)
      (fun x => hC _ _ (isJC_reflF hH t) (hasDerivBounds_reflF hb t) (hK t) 1 le_rfl t
        (abs_le.1 ht) x) a b
  have hev : ∀ᶠ p : ℝ × B in 𝓝 (t₀, z₀), |p.1| ≤ |t₀| + 1 :=
    (((continuous_abs.comp continuous_fst).tendsto (t₀, z₀)).eventually_lt_const
      (lt_add_one |t₀|)).mono fun _ h => h.le
  have hc : Continuous (fun p : ℝ × B => p.2 - Y p.1 (K t₀ t₀ z₀)) :=
    continuous_snd.sub ((hY.1 _).comp continuous_fst)
  have h0 : z₀ - Y t₀ (K t₀ t₀ z₀) = 0 := by rw [gflow_right_inv hH hb hY t₀ (hK t₀), sub_self]
  have hg : Tendsto (fun p : ℝ × B => p.2 - Y p.1 (K t₀ t₀ z₀)) (𝓝 (t₀, z₀)) (𝓝 0) := by
    have := hc.tendsto (t₀, z₀)
    rwa [h0] at this
  show Tendsto (fun p : ℝ × B => K p.1 p.1 p.2) (𝓝 (t₀, z₀)) (𝓝 (K t₀ t₀ z₀))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb0 : Tendsto (fun p : ℝ × B => C 1 * ‖p.2 - Y p.1 (K t₀ t₀ z₀)‖) (𝓝 (t₀, z₀)) (𝓝 0) := by
    simpa using hg.norm.const_mul (C 1)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hev.mono fun p hp => ?_) hb0
  have := hL p.1 hp p.2 (Y p.1 (K t₀ t₀ z₀))
  rwa [gflow_left_inv hH hb hY p.1 (hK p.1)] at this

end Inverse

section Var

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- First variational identity. -/
theorem var_first {H Y : ℝ → B → B} (hH : IsJC H) (hYJ : IsJC Y)
    (hY : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, H u (Y u z)) (t : ℝ) (z : B) :
    fderiv ℝ (Y t) z = ContinuousLinearMap.id ℝ B +
      ∫ u in (0 : ℝ)..t, (fderiv ℝ (H u) (Y u z)).comp (fderiv ℝ (Y u) z) := by
  have hYc := hYJ.continuous
  have hfun : Y t = fun z => z + ∫ u in (0 : ℝ)..t, H u (Y u z) := funext (hY t)
  have hd := hasFDerivAt_integral_param (F := fun u z => H u (Y u z))
    (F' := fun u z => (fderiv ℝ (H u) (Y u z)).comp (fderiv ℝ (Y u) z))
    (hH.continuous.comp (continuous_fst.prodMk hYc))
    (((isJC_fderiv hH).continuous.comp (continuous_fst.prodMk hYc)).clm_comp
      (isJC_fderiv hYJ).continuous)
    (fun u z => ((hH.1 u).differentiable infty_ne_zero' (Y u z)).hasFDerivAt.comp z
      ((hYJ.1 u).differentiable infty_ne_zero' z).hasFDerivAt) t z
  rw [hfun]
  exact ((hasFDerivAt_id z).add hd).fderiv

/-- Second variational identity. -/
theorem var_second {H Y : ℝ → B → B} (hH : IsJC H) (hYJ : IsJC Y)
    (hY : ∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, H u (Y u z)) (t : ℝ) (z k : B) :
    fderiv ℝ (fderiv ℝ (Y t)) z k =
      ∫ u in (0 : ℝ)..t, ((fderiv ℝ (H u) (Y u z)).comp (fderiv ℝ (fderiv ℝ (Y u)) z k) +
        (fderiv ℝ (fderiv ℝ (H u)) (Y u z) (fderiv ℝ (Y u) z k)).comp (fderiv ℝ (Y u) z)) := by
  have hYc := hYJ.continuous
  have hH1 := isJC_fderiv hH
  have hH2 := isJC_fderiv hH1
  have hY1 := isJC_fderiv hYJ
  have hY2 := isJC_fderiv hY1
  have hfun : fderiv ℝ (Y t) = fun z => ContinuousLinearMap.id ℝ B +
      ∫ u in (0 : ℝ)..t, (fderiv ℝ (H u) (Y u z)).comp (fderiv ℝ (Y u) z) :=
    funext (var_first hH hYJ hY t)
  have hcY : Continuous (fun p : ℝ × B => (p.1, Y p.1 p.2)) := continuous_fst.prodMk hYc
  have hF'c : Continuous (fun p : ℝ × B =>
      (ContinuousLinearMap.compL ℝ B B B (fderiv ℝ (H p.1) (Y p.1 p.2))).comp
          (fderiv ℝ (fderiv ℝ (Y p.1)) p.2) +
        ((ContinuousLinearMap.compL ℝ B B B).flip (fderiv ℝ (Y p.1) p.2)).comp
          ((fderiv ℝ (fderiv ℝ (H p.1)) (Y p.1 p.2)).comp (fderiv ℝ (Y p.1) p.2))) := by
    refine ((ContinuousLinearMap.compL ℝ B B B).continuous.comp (hH1.continuous.comp hcY)).clm_comp
      hY2.continuous |>.add ?_
    exact ((ContinuousLinearMap.compL ℝ B B B).flip.continuous.comp hY1.continuous).clm_comp
      ((hH2.continuous.comp hcY).clm_comp hY1.continuous)
  have hd := hasFDerivAt_integral_param
    (F := fun u z => (fderiv ℝ (H u) (Y u z)).comp (fderiv ℝ (Y u) z))
    (F' := fun u z => (ContinuousLinearMap.compL ℝ B B B (fderiv ℝ (H u) (Y u z))).comp
          (fderiv ℝ (fderiv ℝ (Y u)) z) +
        ((ContinuousLinearMap.compL ℝ B B B).flip (fderiv ℝ (Y u) z)).comp
          ((fderiv ℝ (fderiv ℝ (H u)) (Y u z)).comp (fderiv ℝ (Y u) z)))
    ((hH1.continuous.comp hcY).clm_comp hY1.continuous) hF'c
    (fun u z => (((hH1.1 u).differentiable infty_ne_zero' (Y u z)).hasFDerivAt.comp z
      ((hYJ.1 u).differentiable infty_ne_zero' z).hasFDerivAt).clm_comp
      ((hY1.1 u).differentiable infty_ne_zero' z).hasFDerivAt) t z
  have hD : fderiv ℝ (fderiv ℝ (Y t)) z = ∫ u in (0 : ℝ)..t,
      ((ContinuousLinearMap.compL ℝ B B B (fderiv ℝ (H u) (Y u z))).comp
          (fderiv ℝ (fderiv ℝ (Y u)) z) +
        ((ContinuousLinearMap.compL ℝ B B B).flip (fderiv ℝ (Y u) z)).comp
          ((fderiv ℝ (fderiv ℝ (H u)) (Y u z)).comp (fderiv ℝ (Y u) z))) := by
    rw [hfun]
    exact ((hasFDerivAt_const _ z).add hd).fderiv.trans (zero_add _)
  have hint : IntervalIntegrable (fun u : ℝ =>
      (ContinuousLinearMap.compL ℝ B B B (fderiv ℝ (H u) (Y u z))).comp
          (fderiv ℝ (fderiv ℝ (Y u)) z) +
        ((ContinuousLinearMap.compL ℝ B B B).flip (fderiv ℝ (Y u) z)).comp
          ((fderiv ℝ (fderiv ℝ (H u)) (Y u z)).comp (fderiv ℝ (Y u) z))) volume 0 t :=
    (hF'c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  rw [hD, ContinuousLinearMap.intervalIntegral_apply hint]
  rfl

end Var

section Assembly

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- L1a for a jointly continuous `C^∞` field with bounded positive-order derivatives. -/
theorem flow_smooth_of {Cs : ℕ → ℝ} {H : ℝ → B → B} (hH : IsJC H) (hb : HasDerivBounds Cs H) :
    ∃ Y Yi : ℝ → B → B,
      (∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, H u (Y u z)) ∧
      (∀ (z : B) (y : ℝ → B), Continuous y → (∀ t, y t = z + ∫ u in (0 : ℝ)..t, H u (y u)) →
        ∀ t, y t = Y t z) ∧
      (∀ t, Function.LeftInverse (Yi t) (Y t) ∧ Function.RightInverse (Yi t) (Y t)) ∧
      (∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t) ∧
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Yi t)) ∧
      (∀ j : ℕ, Continuous (fun p : ℝ × B => iteratedFDeriv ℝ j (Y p.1) p.2)) ∧
      Continuous (fun p : ℝ × B => Yi p.1 p.2) ∧
      (∀ t z, fderiv ℝ (Y t) z = ContinuousLinearMap.id ℝ B +
        ∫ u in (0 : ℝ)..t, (fderiv ℝ (H u) (Y u z)).comp (fderiv ℝ (Y u) z)) ∧
      (∀ t z k, fderiv ℝ (fderiv ℝ (Y t)) z k =
        ∫ u in (0 : ℝ)..t, ((fderiv ℝ (H u) (Y u z)).comp (fderiv ℝ (fderiv ℝ (Y u)) z k) +
          (fderiv ℝ (fderiv ℝ (H u)) (Y u z) (fderiv ℝ (Y u) z k)).comp (fderiv ℝ (Y u) z))) ∧
      ∀ (T : ℝ) (j : ℕ), 1 ≤ j → ∃ C : ℝ, ∀ t ∈ Icc (-T) T, ∀ z,
        ‖iteratedFDeriv ℝ j (Y t) z‖ ≤ C ∧ ‖iteratedFDeriv ℝ j (Yi t) z‖ ≤ C := by
  obtain ⟨Y, hY⟩ := exists_gflow hH hb
  have hK := fun c : ℝ => exists_gflow (isJC_reflF hH c) (hasDerivBounds_reflF hb c)
  choose K hK using hK
  have hYJ := gflow_isJC hH hb hY
  have hKJ := fun c => gflow_isJC (isJC_reflF hH c) (hasDerivBounds_reflF hb c) (hK c)
  refine ⟨Y, fun t => K t t, hY.2, fun z y hy he t => gflow_unique hH hb hY z y hy he t,
    fun t => ⟨gflow_left_inv hH hb hY t (hK t), gflow_right_inv hH hb hY t (hK t)⟩,
    fun t => ⟨hYJ.1 t, (hKJ t).1 t⟩, hYJ.2, inv_continuous hH hb hY hK,
    var_first hH hYJ hY.2, var_second hH hYJ hY.2, fun T j hj => ?_⟩
  obtain ⟨C, hC⟩ := gflow_bounds (B := B) (max T 0) (le_max_right _ _) Cs
  refine ⟨C j, fun t ht z => ⟨?_, ?_⟩⟩
  · have ht' : t ∈ Icc (-max T 0) (max T 0) :=
      ⟨by linarith [ht.1, le_max_left T 0], ht.2.trans (le_max_left _ _)⟩
    exact hC H Y hH hb hY j hj t ht' z
  · have ht' : t ∈ Icc (-max T 0) (max T 0) :=
      ⟨by linarith [ht.1, le_max_left T 0], ht.2.trans (le_max_left _ _)⟩
    exact hC _ _ (isJC_reflF hH t) (hasDerivBounds_reflF hb t) (hK t) j hj t ht' z

/-- The field hypothesis of the L1 interface (v2), verbatim. -/
@[expose] def IsSmoothBddField (H : ℝ → B → B) : Prop :=
  (∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (H t)) ∧
  (∀ j : ℕ, Continuous (fun p : ℝ × B => iteratedFDeriv ℝ j (H p.1) p.2)) ∧
  (∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, ∀ t y, ‖iteratedFDeriv ℝ j (H t) y‖ ≤ C)

theorem IsSmoothBddField.isJC {H : ℝ → B → B} (hH : IsSmoothBddField H) : IsJC H :=
  ⟨hH.1, hH.2.1⟩

theorem IsSmoothBddField.exists_bounds {H : ℝ → B → B} (hH : IsSmoothBddField H) :
    ∃ Cs : ℕ → ℝ, HasDerivBounds Cs H := by
  choose C hC using hH.2.2
  refine ⟨fun j => if h : 1 ≤ j then C j h else 0, fun j hj t y => ?_⟩
  simp only [dif_pos hj]
  exact hC j hj t y

/-- L1a (interface v2, `flow_smooth`). -/
theorem flow_smooth {H : ℝ → B → B} (hH : IsSmoothBddField H) :
    ∃ Y Yi : ℝ → B → B,
      (∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, H u (Y u z)) ∧
      (∀ (z : B) (y : ℝ → B), Continuous y → (∀ t, y t = z + ∫ u in (0 : ℝ)..t, H u (y u)) →
        ∀ t, y t = Y t z) ∧
      (∀ t, Function.LeftInverse (Yi t) (Y t) ∧ Function.RightInverse (Yi t) (Y t)) ∧
      (∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t) ∧
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Yi t)) ∧
      (∀ j : ℕ, Continuous (fun p : ℝ × B => iteratedFDeriv ℝ j (Y p.1) p.2)) ∧
      Continuous (fun p : ℝ × B => Yi p.1 p.2) ∧
      -- first variational identity (A1)
      (∀ t z, fderiv ℝ (Y t) z = ContinuousLinearMap.id ℝ B +
        ∫ u in (0 : ℝ)..t, (fderiv ℝ (H u) (Y u z)).comp (fderiv ℝ (Y u) z)) ∧
      -- second variational identity (A1)
      (∀ t z k, fderiv ℝ (fderiv ℝ (Y t)) z k =
        ∫ u in (0 : ℝ)..t, ((fderiv ℝ (H u) (Y u z)).comp (fderiv ℝ (fderiv ℝ (Y u)) z k) +
          (fderiv ℝ (fderiv ℝ (H u)) (Y u z) (fderiv ℝ (Y u) z k)).comp (fderiv ℝ (Y u) z))) ∧
      ∀ (T : ℝ) (j : ℕ), 1 ≤ j → ∃ C : ℝ, ∀ t ∈ Icc (-T) T, ∀ z,
        ‖iteratedFDeriv ℝ j (Y t) z‖ ≤ C ∧ ‖iteratedFDeriv ℝ j (Yi t) z‖ ≤ C := by
  obtain ⟨Cs, hb⟩ := hH.exists_bounds
  exact flow_smooth_of hH.isJC hb

end Assembly

end KineticRiesz.LaneA.LocalFlow
