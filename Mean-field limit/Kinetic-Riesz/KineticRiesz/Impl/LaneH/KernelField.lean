module

public import KineticRiesz.Impl.LaneH.ExtField
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# G4, kernel-side field bounds (l.7752-7753: "each spatial derivative of order `j` gains `(ℓ/B)^j`")

* `exists_norm_iteratedFDeriv_rieszForce_le`: `‖D^k K_s(y)‖ ≤ C_k |y|^{-(s+1+k)}` for `y ≠ 0`, from the
  homogeneity `K_s(z) = μ^{-(s+1)} K_s(z/μ)` and compactness of the unit sphere.
* `norm_iteratedFDeriv_rieszFieldSmooth_le_kernel`: off the support of a `C¹` spatial density the field
  is smooth, and `‖D^k F(x)‖ ≤ C_k (|x - y₀| - a)^{-(s+1+k)} ‖ρ‖₁`. Near `x` the field is `(b K_s) ⋆ ρ`
  for a bump `b` equal to `1` near `x - supp ρ`, so the derivatives fall on the kernel.
* `extField_small_allk`: the `o_L(1)` bound of `extField_small`. The `L¹` bound is only on the
  densities themselves (mass), so it holds for every derivative order `k` with no derivative control
  on the components. It uses `fieldSum_small` at `t = s + 1 + k`.

Nothing here assumes any [A-sol] result.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open MeasureTheory Filter Topology Metric
open scoped ContDiff Convolution

/-! ### The kernel: smoothness, homogeneity, derivative bounds -/

theorem contDiffAt_rieszForce {d : ℕ} (s : ℝ) {y : Pos d} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (rieszForce (d := d) s) y := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have h1 : ContDiffAt ℝ ∞ (fun z : Pos d => ‖z‖ ^ (s + 2)) y :=
    (contDiffAt_norm ℝ hy).rpow_const_of_ne hn
  have h2 : ContDiffAt ℝ ∞ (fun z : Pos d => (‖z‖ ^ (s + 2))⁻¹) y :=
    h1.inv (Real.rpow_pos_of_pos (norm_pos_iff.2 hy) _).ne'
  exact h2.smul contDiffAt_id

theorem contDiffOn_rieszForce {d : ℕ} (s : ℝ) :
    ContDiffOn ℝ ∞ (rieszForce (d := d) s) {0}ᶜ :=
  fun _ hz => (contDiffAt_rieszForce s hz).contDiffWithinAt

/-- homogeneity of degree `-(s+1)`: `K_s(z) = μ^{-(s+1)} K_s(z/μ)` -/
theorem rieszForce_eq_smul_comp {d : ℕ} (s : ℝ) {μ : ℝ} (hμ : 0 < μ) (z : Pos d) :
    rieszForce s z = μ ^ (-(s + 1)) • rieszForce s (μ⁻¹ • z) := by
  unfold rieszForce
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hμ.le),
    Real.mul_rpow (inv_nonneg.2 hμ.le) (norm_nonneg _), Real.inv_rpow hμ.le, smul_smul,
    smul_smul]
  congr 1
  have h1 : μ ^ (-(s + 1)) * μ ^ (s + 2) * μ⁻¹ = 1 := by
    rw [← Real.rpow_add hμ, show -(s + 1) + (s + 2) = (1 : ℝ) by ring, Real.rpow_one,
      mul_inv_cancel₀ hμ.ne']
  rw [mul_inv, inv_inv]
  linear_combination (-(‖z‖ ^ (s + 2))⁻¹) * h1

/-- rescaling to the unit sphere: `‖D^k K_s(y)‖ ≤ |y|^{-(s+1)} |y|^{-k} ‖D^k K_s(y/|y|)‖` -/
theorem norm_iteratedFDeriv_rieszForce_le_sphere {d : ℕ} (s : ℝ) (k : ℕ) {y : Pos d}
    (hy : y ≠ 0) :
    ‖iteratedFDeriv ℝ k (rieszForce s) y‖ ≤
      ‖y‖ ^ (-(s + 1)) * (‖y‖⁻¹) ^ k * ‖iteratedFDeriv ℝ k (rieszForce s) (‖y‖⁻¹ • y)‖ := by
  set μ := ‖y‖ with hμdef
  have hμ : 0 < μ := norm_pos_iff.2 hy
  set g : Pos d →L[ℝ] Pos d := μ⁻¹ • ContinuousLinearMap.id ℝ (Pos d) with hg
  have hgy : g y = μ⁻¹ • y := by simp [hg]
  have hfun : rieszForce (d := d) s = fun z => μ ^ (-(s + 1)) • (rieszForce s ∘ g) z := by
    funext z
    exact rieszForce_eq_smul_comp s hμ z
  have hU : IsOpen ({0}ᶜ : Set (Pos d)) := isOpen_compl_singleton
  have hgy0 : g y ∈ ({0}ᶜ : Set (Pos d)) := by
    rw [hgy]
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, smul_eq_zero, inv_eq_zero, not_or]
    exact ⟨hμ.ne', hy⟩
  have hpre : IsOpen (g ⁻¹' {0}ᶜ) := hU.preimage g.continuous
  have hcomp : iteratedFDeriv ℝ k (rieszForce s ∘ g) y =
      (iteratedFDeriv ℝ k (rieszForce s) (g y)).compContinuousLinearMap fun _ => g := by
    have h := g.iteratedFDerivWithin_comp_right (contDiffOn_rieszForce (d := d) s)
      hU.uniqueDiffOn hpre.uniqueDiffOn hgy0 (i := k) (by exact_mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen k hpre (show y ∈ g ⁻¹' {0}ᶜ from hgy0),
      iteratedFDerivWithin_of_isOpen k hU hgy0] at h
    exact h
  have hcda : ContDiffAt ℝ k (rieszForce s ∘ g) y :=
    ((contDiffAt_rieszForce s hgy0).of_le (by exact_mod_cast le_top)).comp y
      g.contDiff.contDiffAt
  have hsm : iteratedFDeriv ℝ k (rieszForce (d := d) s) y =
      μ ^ (-(s + 1)) • iteratedFDeriv ℝ k (rieszForce s ∘ g) y := by
    conv_lhs => rw [hfun]
    exact iteratedFDeriv_const_smul_apply' hcda
  rw [hsm, hcomp, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hμ.le _), ← hgy]
  have hgn : ‖g‖ ≤ μ⁻¹ := by
    rw [hg]
    refine (norm_smul_le (μ⁻¹) (ContinuousLinearMap.id ℝ (Pos d))).trans ?_
    rw [Real.norm_of_nonneg (inv_nonneg.2 hμ.le)]
    exact mul_le_of_le_one_right (inv_nonneg.2 hμ.le) ContinuousLinearMap.norm_id_le
  have hc := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ k (rieszForce s) (g y)) (fun _ : Fin k => g)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hc
  have hp0 : 0 ≤ μ ^ (-(s + 1)) := Real.rpow_nonneg hμ.le _
  have hpow : ‖g‖ ^ k ≤ (μ⁻¹) ^ k := pow_le_pow_left₀ (norm_nonneg _) hgn k
  calc μ ^ (-(s + 1)) *
        ‖(iteratedFDeriv ℝ k (rieszForce s) (g y)).compContinuousLinearMap fun _ => g‖
      ≤ μ ^ (-(s + 1)) * (‖iteratedFDeriv ℝ k (rieszForce s) (g y)‖ * ‖g‖ ^ k) :=
        mul_le_mul_of_nonneg_left hc hp0
    _ ≤ μ ^ (-(s + 1)) * (‖iteratedFDeriv ℝ k (rieszForce s) (g y)‖ * (μ⁻¹) ^ k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) hp0
    _ = _ := by ring

/-- kernel derivative bounds: `‖D^k K_s(y)‖ ≤ C_k |y|^{-(s+1+k)}`, `y ≠ 0` (every real `s`) -/
theorem exists_norm_iteratedFDeriv_rieszForce_le {d : ℕ} (s : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Pos d, y ≠ 0 →
      ‖iteratedFDeriv ℝ k (rieszForce s) y‖ ≤ C * ‖y‖ ^ (-(s + 1 + k)) := by
  have hU : IsOpen ({0}ᶜ : Set (Pos d)) := isOpen_compl_singleton
  have hcont : ContinuousOn (iteratedFDeriv ℝ k (rieszForce (d := d) s)) {0}ᶜ :=
    ((contDiffOn_rieszForce (d := d) s).continuousOn_iteratedFDerivWithin
      (by exact_mod_cast le_top) hU.uniqueDiffOn).congr
      fun z hz => (iteratedFDerivWithin_of_isOpen k hU hz).symm
  have hsph : sphere (0 : Pos d) 1 ⊆ {0}ᶜ := fun z hz => by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rintro rfl
    simp at hz
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Pos d) 1).exists_bound_of_continuousOn
    (hcont.mono hsph)
  refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
  have hμ : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hu : ‖y‖⁻¹ • y ∈ sphere (0 : Pos d) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hμ.le),
      inv_mul_cancel₀ hμ.ne']
  refine (norm_iteratedFDeriv_rieszForce_le_sphere s k hy).trans ?_
  have hpow : ‖y‖ ^ (-(s + 1)) * (‖y‖⁻¹) ^ k = ‖y‖ ^ (-(s + 1 + k)) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hμ.le, ← Real.rpow_add hμ]
    congr 1
    ring
  have hp0 : 0 ≤ ‖y‖ ^ (-(s + 1)) * (‖y‖⁻¹) ^ k := by positivity
  calc ‖y‖ ^ (-(s + 1)) * (‖y‖⁻¹) ^ k * ‖iteratedFDeriv ℝ k (rieszForce s) (‖y‖⁻¹ • y)‖
      ≤ ‖y‖ ^ (-(s + 1)) * (‖y‖⁻¹) ^ k * max C 0 :=
        mul_le_mul_of_nonneg_left ((hC _ hu).trans (le_max_left _ _)) hp0
    _ = max C 0 * ‖y‖ ^ (-(s + 1 + k)) := by rw [hpow, mul_comm]

/-! ### A smooth compactly supported kernel equal to `K_s` near a ball avoiding the origin -/

theorem exists_smooth_kernel {d : ℕ} (s : ℝ) {c₀ : Pos d} {a : ℝ} (ha : 0 ≤ a)
    (hc : a < ‖c₀‖) :
    ∃ K : Pos d → Pos d, ContDiff ℝ ∞ K ∧ HasCompactSupport K ∧
      ∃ η > 0, ∀ t ∈ ball c₀ (a + η), K =ᶠ[𝓝 t] rieszForce s := by
  obtain ⟨η, hη0, hηc⟩ : ∃ η : ℝ, 0 < η ∧ a + 4 * η = ‖c₀‖ :=
    ⟨(‖c₀‖ - a) / 4, div_pos (by linarith) (by norm_num), by ring⟩
  let b : ContDiffBump c₀ := ⟨a + η, a + 2 * η, by linarith, by linarith⟩
  refine ⟨fun t => b t • rieszForce s t, ?_, b.hasCompactSupport.smul_right, η, hη0, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t = 0
    · subst ht
      have hO : IsOpen {t' : Pos d | a + 2 * η < dist t' c₀} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have h0 : a + 2 * η < dist (0 : Pos d) c₀ := by
        rw [dist_comm, dist_zero_right]; linarith
      have hfar : (fun t => b t • rieszForce s t) =ᶠ[𝓝 (0 : Pos d)] fun _ => (0 : Pos d) := by
        filter_upwards [hO.mem_nhds h0] with t' ht'
        rw [b.zero_of_le_dist ht'.le, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hfar
    · exact b.contDiff.contDiffAt.smul (contDiffAt_rieszForce s ht)
  · intro t ht
    filter_upwards [isOpen_ball.mem_nhds ht] with t' ht'
    rw [b.one_of_mem_closedBall (ball_subset_closedBall ht'), one_smul]

/-- off the support of a `C¹` density the field is locally a convolution with a smooth compactly
supported kernel that equals `K_s` near `x - supp ρ` -/
theorem rieszFieldSmooth_eventuallyEq_conv {d : ℕ} (s : ℝ) {f : Phase d → ℝ}
    (hρ : ContDiff ℝ 1 (spatialDensity f)) {y₀ : Pos d} {a : ℝ} (ha : 0 ≤ a)
    (hsupp : tsupport (spatialDensity f) ⊆ closedBall y₀ a) {x : Pos d}
    (hx : a < ‖x - y₀‖) :
    ∃ K : Pos d → Pos d, ContDiff ℝ ∞ K ∧ HasCompactSupport K ∧
      (∀ t ∈ closedBall (x - y₀) a, K =ᶠ[𝓝 t] rieszForce s) ∧
      rieszFieldSmooth s f =ᶠ[𝓝 x]
        (K ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] spatialDensity f) := by
  obtain ⟨K, hK, hcK, η, hη, hKeq⟩ := exists_smooth_kernel s ha hx
  refine ⟨K, hK, hcK, fun t ht => hKeq t (closedBall_subset_ball (by linarith) ht), ?_⟩
  have hneg := (LinearIsometryEquiv.neg ℝ (E := Pos d)).measurePreserving
  have : (volume : Measure (Pos d)).IsNegInvariant := ⟨by rw [Measure.neg]; exact hneg.map_eq⟩
  have hO : IsOpen {x' : Pos d | a < ‖x' - y₀‖} :=
    isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
  filter_upwards [hO.mem_nhds hx, ball_mem_nhds x hη] with x' hx' hball
  rw [rieszFieldSmooth_eq_integral_of_far s hρ hsupp hx', convolution_def]
  have h2 := integral_sub_left_eq_self (μ := volume)
    (fun y => spatialDensity f y • K (x' - y)) x'
  simp only [sub_sub_cancel] at h2
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]
  rw [h2]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases h0 : spatialDensity f y = 0
  · simp [h0]
  · have hm := hsupp (subset_tsupport _ (Function.mem_support.2 h0))
    rw [mem_closedBall, dist_eq_norm] at hm
    rw [mem_ball, dist_eq_norm] at hball
    have hmem : x' - y ∈ ball (x - y₀) (a + η) := by
      rw [mem_ball, dist_eq_norm, show x' - y - (x - y₀) = (x' - x) - (y - y₀) by abel]
      have := norm_sub_le (x' - x) (y - y₀)
      linarith
    simp only
    rw [(hKeq _ hmem).eq_of_nhds]

/-- derivatives of a convolution fall on the smooth compactly supported left factor:
`‖D^j (f ⋆ g)(x)‖ ≤ ‖L‖ ∫ ‖D^j f(t)‖ |g(x - t)| dt` -/
theorem norm_iteratedFDeriv_conv_left_le {d : ℕ} (j : ℕ) :
    ∀ {E' F' G' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
      [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G']
      (L : E' →L[ℝ] F' →L[ℝ] G') {f : Pos d → E'} {g : Pos d → F'},
      ContDiff ℝ j f → HasCompactSupport f → Continuous g → ∀ x,
      ‖iteratedFDeriv ℝ j (f ⋆[L, volume] g) x‖ ≤
        ‖L‖ * ∫ t, ‖iteratedFDeriv ℝ j f t‖ * ‖g (x - t)‖ := by
  have hneg := (LinearIsometryEquiv.neg ℝ (E := Pos d)).measurePreserving
  have : (volume : Measure (Pos d)).IsNegInvariant := ⟨by rw [Measure.neg]; exact hneg.map_eq⟩
  induction j with
  | zero =>
    intro E' F' G' _ _ _ _ _ _ _ L f g hf hcf hg x
    simp only [norm_iteratedFDeriv_zero]
    rw [convolution_def]
    have hint : Integrable fun t => ‖L‖ * (‖f t‖ * ‖g (x - t)‖) := by
      refine Integrable.const_mul ?_ _
      exact (hf.continuous.norm.mul (hg.comp (continuous_const.sub continuous_id)).norm)
        |>.integrable_of_hasCompactSupport hcf.norm.mul_right
    calc ‖∫ t, L (f t) (g (x - t))‖ ≤ ∫ t, ‖L‖ * (‖f t‖ * ‖g (x - t)‖) := by
          refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun t => ?_)
          rw [← mul_assoc]; exact L.le_opNorm₂ _ _
      _ = ‖L‖ * ∫ t, ‖f t‖ * ‖g (x - t)‖ := integral_const_mul _ _
  | succ j ih =>
    intro E' F' G' _ _ _ _ _ _ _ L f g hf hcf hg x
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.le_add_left 1 j)
    have hfd : fderiv ℝ (f ⋆[L, volume] g) = fderiv ℝ f ⋆[L.precompL (Pos d), volume] g :=
      funext fun x₀ => (hcf.hasFDerivAt_convolution_left L hf1 hg.locallyIntegrable x₀).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hfd]
    have hfd' : ContDiff ℝ j (fderiv ℝ f) := hf.fderiv_right (by exact_mod_cast le_refl _)
    have key := ih (L.precompL (Pos d)) hfd' (hcf.fderiv (𝕜 := ℝ)) hg x
    simp only [norm_iteratedFDeriv_fderiv] at key
    have hI0 : 0 ≤ ∫ t, ‖iteratedFDeriv ℝ (j + 1) f t‖ * ‖g (x - t)‖ :=
      integral_nonneg fun t => by positivity
    refine key.trans ?_
    exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_precompL_le _ L) hI0

/-- kernel-side field bound off the support (l.7752-7753): the field is smooth there and
`‖D^k F(x)‖ ≤ C_k (|x - y₀| - a)^{-(s+1+k)} ‖ρ‖₁`; `C_k` depends only on `d, s, k` -/
theorem norm_iteratedFDeriv_rieszFieldSmooth_le_kernel {d : ℕ} {s : ℝ} (hs : -1 ≤ s) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Phase d → ℝ}, ContDiff ℝ 1 (spatialDensity f) →
      ∀ {y₀ : Pos d} {a : ℝ}, 0 ≤ a → tsupport (spatialDensity f) ⊆ closedBall y₀ a →
      ∀ {x : Pos d}, a < ‖x - y₀‖ →
      ContDiffAt ℝ k (rieszFieldSmooth s f) x ∧
      ‖iteratedFDeriv ℝ k (rieszFieldSmooth s f) x‖ ≤
        C * (‖x - y₀‖ - a) ^ (-(s + 1 + k)) * ∫ y, ‖spatialDensity f y‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_rieszForce_le (d := d) s k
  refine ⟨C, hC0, fun {f} hρ {y₀ a} ha hsupp {x} hx => ?_⟩
  obtain ⟨K, hK, hcK, hKeq, hev⟩ := rieszFieldSmooth_eventuallyEq_conv s hρ ha hsupp hx
  have hneg := (LinearIsometryEquiv.neg ℝ (E := Pos d)).measurePreserving
  have : (volume : Measure (Pos d)).IsNegInvariant := ⟨by rw [Measure.neg]; exact hneg.map_eq⟩
  have hKk : ContDiff ℝ k K := hK.of_le (by exact_mod_cast le_top)
  have hcd : ContDiff ℝ k
      (K ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] spatialDensity f) :=
    hcK.contDiff_convolution_left _ hKk hρ.continuous.locallyIntegrable
  refine ⟨hcd.contDiffAt.congr_of_eventuallyEq hev, ?_⟩
  rw [(hev.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
  refine (norm_iteratedFDeriv_conv_left_le k _ hKk hcK hρ.continuous x).trans ?_
  have hL : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Pos d →L[ℝ] Pos d).flip‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_flip]; exact ContinuousLinearMap.opNorm_lsmul_le
  have hcs : HasCompactSupport (spatialDensity f) :=
    HasCompactSupport.intro (isCompact_closedBall y₀ a) fun z hz =>
      image_eq_zero_of_notMem_tsupport fun hm => hz (hsupp hm)
  set δ := ‖x - y₀‖ - a with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hpt : ∀ t, ‖iteratedFDeriv ℝ k K t‖ * ‖spatialDensity f (x - t)‖ ≤
      C * δ ^ (-(s + 1 + k)) * ‖spatialDensity f (x - t)‖ := by
    intro t
    by_cases h0 : spatialDensity f (x - t) = 0
    · simp [h0]
    · have hm := hsupp (subset_tsupport _ (Function.mem_support.2 h0))
      rw [mem_closedBall, dist_eq_norm] at hm
      have htb : t ∈ closedBall (x - y₀) a := by
        rw [mem_closedBall, dist_eq_norm, show t - (x - y₀) = -((x - t) - y₀) by abel, norm_neg]
        exact hm
      have htn : δ ≤ ‖t‖ := by
        have hsplit : x - y₀ = t + ((x - t) - y₀) := by abel
        have := norm_add_le t ((x - t) - y₀)
        rw [← hsplit] at this
        rw [hδdef]; linarith
      have ht0 : t ≠ 0 := by
        intro h; rw [h, norm_zero] at htn; linarith
      rw [((hKeq t htb).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
      refine mul_le_mul_of_nonneg_right ((hC t ht0).trans ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hδ htn (by linarith)) hC0
  have hint1 : Integrable fun t => ‖iteratedFDeriv ℝ k K t‖ * ‖spatialDensity f (x - t)‖ :=
    ((hK.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.mul
      (hρ.continuous.comp (continuous_const.sub continuous_id)).norm).integrable_of_hasCompactSupport
      (hcK.iteratedFDeriv k).norm.mul_right
  have hint2 : Integrable fun t => C * δ ^ (-(s + 1 + k)) * ‖spatialDensity f (x - t)‖ :=
    ((hρ.continuous.comp (continuous_const.sub continuous_id)).norm.integrable_of_hasCompactSupport
      (hasCompactSupport_comp_sub hcs x).norm).const_mul _
  calc ‖((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Pos d →L[ℝ] Pos d).flip)‖ *
        ∫ t, ‖iteratedFDeriv ℝ k K t‖ * ‖spatialDensity f (x - t)‖
      ≤ 1 * ∫ t, C * δ ^ (-(s + 1 + k)) * ‖spatialDensity f (x - t)‖ :=
        mul_le_mul hL (integral_mono hint1 hint2 hpt)
          (integral_nonneg fun t => by positivity) zero_le_one
    _ = C * δ ^ (-(s + 1 + k)) * ∫ y, ‖spatialDensity f y‖ := by
        rw [one_mul, integral_const_mul,
          integral_sub_left_eq_self (fun y => ‖spatialDensity f y‖) volume x]

/-! ### `F_i^ext` small in every derivative order -/

theorem rpow_div_mul_eq {c ℓ D t : ℝ} (hc : 0 < c) (hℓ : 0 < ℓ) (hD : 0 ≤ D) :
    (D / (c * ℓ)) ^ (-t) = c ^ t * (ℓ ^ t * D ^ (-t)) := by
  rw [Real.div_rpow hD (by positivity), Real.rpow_neg (by positivity : (0 : ℝ) ≤ c * ℓ),
    Real.mul_rpow hc.le hℓ.le, div_inv_eq_mul]
  ring

/-- G4, field part, all orders (l.7742-7757 with l.7752-7753): every fixed spatial derivative of
`F_i^ext` is `o_L(1)` in scaled variables, uniformly over separated configurations with centers in the
`r`-ball, boosts bounded by `P`, `|u| ≤ A`, and `C¹` component densities supported in the moving-frame
`R`-balls with `L¹` norm at most `M` (no derivative control on the components) -/
theorem extField_small_allk {d : ℕ} (hd : 1 ≤ d) {s D C₀ R₀ r A P R : ℝ} (hs : 0 < s)
    (hD : 1 / (d : ℝ) < D) (hDs : D < 1 / s) (hC₀ : 0 ≤ C₀) (hR₀ : 0 < R₀) (hr : 2 * r ≤ R₀)
    (hR : 0 ≤ R) (k : ℕ) (M : ℝ) :
    ∀ ε > 0, ∀ᶠ L : ℕ in atTop, ∀ ϖ : Fin L → Pos d × Pos d,
      LaneH.CenterEvent ((L : ℝ) ^ (-D)) C₀ R₀ ϖ → (∀ j, ‖(ϖ j).1‖ ≤ r) →
      (∀ j, ‖(ϖ j).2‖ ≤ P) → ∀ u : ℝ, |u| ≤ A → ∀ fam : Fin L → Phase d → ℝ,
      (∀ j, ContDiff ℝ 1 (spatialDensity (fam j))) →
      (∀ j, tsupport (spatialDensity (fam j)) ⊆
        closedBall (((L : ℝ) ^ (-1 / s))⁻¹ • (ϖ j).1 + u • (ϖ j).2) R) →
      (∀ j, ∫ z, ‖spatialDensity (fam j) z‖ ≤ M) →
      ∀ i : Fin L, ∀ x ∈ closedBall (((L : ℝ) ^ (-1 / s))⁻¹ • (ϖ i).1 + u • (ϖ i).2) R,
        ‖iteratedFDeriv ℝ k (extField s fam i) x‖ ≤ ε := by
  intro ε hε
  obtain ⟨C, hC0, hCb⟩ := norm_iteratedFDeriv_rieszFieldSmooth_le_kernel (d := d)
    (by linarith : (-1 : ℝ) ≤ s) k
  set t : ℝ := s + 1 + k with htdef
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hst : s < t := by rw [htdef]; linarith
  set K : ℝ := |M| + 1 with hKdef
  have hK : 0 < K := by positivity
  set c2 : ℝ := (2 : ℝ) ^ t with hc2def
  have hc2 : 0 < c2 := by positivity
  have hε' : 0 < ε / (c2 * K * (C + 1)) := by positivity
  have hfs := fieldSum_small hd hs hst hD hDs hC₀ hR₀ _ hε'
  filter_upwards [hfs, eventually_scale_le_sep hDs (2 * A * P + 2 * R), eventually_ge_atTop 1]
    with L hL hLsep hL1
  intro ϖ hEv hc hp u hu fam hρ hsupp hM i x hx
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  set ℓ : ℝ := (L : ℝ) ^ (-1 / s) with hℓdef
  set B : ℝ := (L : ℝ) ^ (-D) with hBdef
  have hℓ : 0 < ℓ := Real.rpow_pos_of_pos hLpos _
  have hB : 0 < B := Real.rpow_pos_of_pos hLpos _
  rw [mem_closedBall, dist_eq_norm] at hx
  have hdiam : ∀ j, ‖(ϖ j).1 - (ϖ i).1‖ ≤ R₀ := fun j => by
    have := norm_sub_le (ϖ j).1 (ϖ i).1
    linarith [hc j, hc i]
  -- separation of each other component
  have hfar : ∀ j ∈ Finset.univ.filter (· ≠ i),
      0 < ‖(ϖ j).1 - (ϖ i).1‖ / (2 * ℓ) ∧
      ‖(ϖ j).1 - (ϖ i).1‖ / (2 * ℓ) ≤ ‖x - (ℓ⁻¹ • (ϖ j).1 + u • (ϖ j).2)‖ - R := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_filter.1 hj).2
    have hsep : 8 * B < ‖(ϖ j).1 - (ϖ i).1‖ := by
      rw [norm_sub_rev]; exact hEv.1 i j (Ne.symm hji)
    have h := two_mul_div_le_dist_sub hℓ hu (hp i) (hp j) hsep hLsep hx
    have he : 2 * (‖(ϖ j).1 - (ϖ i).1‖ / (4 * ℓ)) = ‖(ϖ j).1 - (ϖ i).1‖ / (2 * ℓ) := by
      field_simp; ring
    rw [he] at h
    exact ⟨div_pos ((mul_pos (by norm_num) hB).trans hsep) (by positivity), h⟩
  have hcda : ∀ j ∈ Finset.univ.filter (· ≠ i), ContDiffAt ℝ k (rieszFieldSmooth s (fam j)) x :=
    fun j hj => (hCb (hρ j) hR (hsupp j) (sub_pos.1 ((hfar j hj).1.trans_le (hfar j hj).2))).1
  have hterm : ∀ j ∈ Finset.univ.filter (· ≠ i),
      ‖iteratedFDeriv ℝ k (rieszFieldSmooth s (fam j)) x‖ ≤
        (C * K * c2) * (ℓ ^ t * ‖(ϖ j).1 - (ϖ i).1‖ ^ (-t)) := by
    intro j hj
    obtain ⟨hr0, hr2⟩ := hfar j hj
    have hb := (hCb (hρ j) hR (hsupp j) (sub_pos.1 (hr0.trans_le hr2))).2
    have hI0 : 0 ≤ ∫ z, ‖spatialDensity (fam j) z‖ := integral_nonneg fun _ => norm_nonneg _
    have hMK : ∫ z, ‖spatialDensity (fam j) z‖ ≤ K := by
      have := le_abs_self M; linarith [hM j]
    have hpow : (‖x - (ℓ⁻¹ • (ϖ j).1 + u • (ϖ j).2)‖ - R) ^ (-t) ≤
        (‖(ϖ j).1 - (ϖ i).1‖ / (2 * ℓ)) ^ (-t) :=
      Real.rpow_le_rpow_of_nonpos hr0 hr2 (neg_nonpos.2 (hs.trans hst).le)
    rw [rpow_div_mul_eq (by norm_num : (0 : ℝ) < 2) hℓ (norm_nonneg _)] at hpow
    have hp0 : 0 ≤ (‖x - (ℓ⁻¹ • (ϖ j).1 + u • (ϖ j).2)‖ - R) ^ (-t) :=
      Real.rpow_nonneg (hr0.trans_le hr2).le _
    refine hb.trans ?_
    calc C * (‖x - (ℓ⁻¹ • (ϖ j).1 + u • (ϖ j).2)‖ - R) ^ (-(s + 1 + k)) *
          ∫ z, ‖spatialDensity (fam j) z‖
        ≤ C * (c2 * (ℓ ^ t * ‖(ϖ j).1 - (ϖ i).1‖ ^ (-t))) * K := by
          rw [← htdef]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hC0) hMK hI0
            (mul_nonneg hC0 (hp0.trans hpow))
      _ = (C * K * c2) * (ℓ ^ t * ‖(ϖ j).1 - (ϖ i).1‖ ^ (-t)) := by ring
  have hsum : ‖iteratedFDeriv ℝ k (extField s fam i) x‖ ≤
      (C * K * c2) * (ℓ ^ t * ∑ j ∈ Finset.univ.filter (· ≠ i), ‖(ϖ j).1 - (ϖ i).1‖ ^ (-t)) := by
    show ‖iteratedFDeriv ℝ k
      (fun x' => ∑ j ∈ Finset.univ.filter (· ≠ i), rieszFieldSmooth s (fam j) x') x‖ ≤ _
    rw [iteratedFDeriv_fun_sum_apply (f := fun j => rieszFieldSmooth s (fam j)) hcda]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  set X := ℓ ^ t * ∑ j ∈ Finset.univ.filter (· ≠ i), ‖(ϖ j).1 - (ϖ i).1‖ ^ (-t) with hXdef
  have hX0 : 0 ≤ X :=
    mul_nonneg (Real.rpow_nonneg hℓ.le _)
      (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hXle : X ≤ ε / (c2 * K * (C + 1)) := hL ϖ hEv i hdiam
  refine hsum.trans ?_
  have hCK : 0 ≤ C * K * c2 := by positivity
  calc C * K * c2 * X ≤ C * K * c2 * (ε / (c2 * K * (C + 1))) :=
        mul_le_mul_of_nonneg_left hXle hCK
    _ = ε * (C / (C + 1)) := by field_simp
    _ ≤ ε * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hε.le
        rw [div_le_one (add_pos_of_nonneg_of_pos hC0 one_pos)]
        exact le_add_of_nonneg_right zero_le_one
    _ = ε := mul_one ε

end KineticRiesz.Impl.LaneH
