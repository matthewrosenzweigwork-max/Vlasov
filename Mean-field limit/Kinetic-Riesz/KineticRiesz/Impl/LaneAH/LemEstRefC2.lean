module

public import KineticRiesz.Impl.LaneA.LemEstPicRef
public import KineticRiesz.Impl.LaneA.LemEstC1Ref
public import KineticRiesz.Impl.LaneA.B2Export
public import KineticRiesz.Impl.LaneA.BumpIdent
public import KineticRiesz.Impl.LaneA.LemEstC1Gap
public import KineticRiesz.Impl.LaneA.LemEstFieldC2
public import KineticRiesz.Impl.LaneAH.LemEstOrder2
public import KineticRiesz.Impl.LaneF.FieldUnif

/-!
# lem:est 2j (lane AH, helper for lane A): the reference field is in the invariant class

Proves `ref_field_U` (statement byte-copied from Workers/A/notes/2J_HANDOFF.txt, sha256 prefix 464e5df634f93ff1, binders
exactly those of `LemEstPicRef.pic_ref_pack`, NO added hypothesis).
* `ref_field_U`: with `ft₃` the `C³` density of `rieszCharSol_bump_smooth` (identified with the `pic_ref_pack` density
  `ft` on `[0, T*]` by surjectivity of the flow maps), the field `E_t` is `(K̃ ⋆ ft₃ t) ∘ inl`; `le8e_conv_core` with
  `B₂ = B₃ = B` gives `A₂ = B fc(R)`, `A₃ = B fc(R+1) + 2 B fc(R)`, and `comp_inl_C2` passes the bounds through `inl`.
  Joint continuity: `E` is `AE`-Lipschitz in `x` and, by `ft_time_lip` and `field_diff_le`, Lipschitz in `t`, uniformly.
* `joint_cont_of_lip`: a family Lipschitz in `x` and in `t` is jointly continuous (`LipschitzOnWith` on the product).
* `ft_time_lip`: `|ft t y - ft t' y| ≤ M |t - t'|` from the Lipschitz and co-Lipschitz flow maps and `‖∂ₜ Φ‖` bound.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Convolution

namespace KineticRiesz.Impl.LaneAH.LemEstRefC2

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.LemEstFieldC2
  KineticRiesz.Impl.LaneAH.LemEstOrder2 KineticRiesz.Impl.LaneA

variable {d : ℕ}

attribute [local instance] phase_isNegInvariant phase_isAddLeftInvariant

noncomputable local instance instRP₁ : NormedAddCommGroup (Pos d →L[ℝ] Pos d →L[ℝ] Pos d) := inferInstance
noncomputable local instance instRP₂ : NormedSpace ℝ (Pos d →L[ℝ] Pos d →L[ℝ] Pos d) := inferInstance
noncomputable local instance instRQ₁ : NormedAddCommGroup (Phase d →L[ℝ] Phase d →L[ℝ] Pos d) := inferInstance
noncomputable local instance instRQ₂ : NormedSpace ℝ (Phase d →L[ℝ] Phase d →L[ℝ] Pos d) := inferInstance

theorem norm_inl_apply (x : Pos d) : ‖ContinuousLinearMap.inl ℝ (Pos d) (Pos d) x‖ = ‖x‖ := by
  simp [Prod.norm_def]

/-- Precomposition with `inl` does not increase the norm of a bilinear map. -/
theorem norm_pre_inl_le (M : Phase d →L[ℝ] Phase d →L[ℝ] Pos d) :
    ‖((ContinuousLinearMap.compL ℝ (Pos d) (Phase d) (Pos d)).flip
        (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))).comp
      (M.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)))‖ ≤ ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg M) fun v w => ?_
  have e : (((ContinuousLinearMap.compL ℝ (Pos d) (Phase d) (Pos d)).flip
        (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))).comp
      (M.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)))) v w =
      M (ContinuousLinearMap.inl ℝ (Pos d) (Pos d) v) (ContinuousLinearMap.inl ℝ (Pos d) (Pos d) w) :=
    rfl
  rw [e]
  refine (M.le_opNorm₂ _ _).trans (le_of_eq ?_)
  rw [norm_inl_apply, norm_inl_apply]

/-- Composition with `inl`: `C²`, the second-derivative bound and its Lipschitz bound pass to `F ∘ inl`. -/
theorem comp_inl_C2 {F : Phase d → Pos d} (hF : ContDiff ℝ 2 F) {A₂ A₃ : ℝ}
    (h2 : ∀ p, ‖fderiv ℝ (fderiv ℝ F) p‖ ≤ A₂)
    (h3 : ∀ p p', ‖fderiv ℝ (fderiv ℝ F) p - fderiv ℝ (fderiv ℝ F) p'‖ ≤ A₃ * ‖p - p'‖) :
    ContDiff ℝ 2 (fun x : Pos d => F (ContinuousLinearMap.inl ℝ (Pos d) (Pos d) x)) ∧
    (∀ x, ‖fderiv ℝ (fderiv ℝ (fun x : Pos d => F (ContinuousLinearMap.inl ℝ (Pos d) (Pos d) x))) x‖ ≤ A₂) ∧
    ∀ x x', ‖fderiv ℝ (fderiv ℝ (fun x : Pos d => F (ContinuousLinearMap.inl ℝ (Pos d) (Pos d) x))) x -
      fderiv ℝ (fderiv ℝ (fun x : Pos d => F (ContinuousLinearMap.inl ℝ (Pos d) (Pos d) x))) x'‖ ≤
        A₃ * ‖x - x'‖ := by
  set A : Pos d →L[ℝ] Phase d := ContinuousLinearMap.inl ℝ (Pos d) (Pos d) with hA
  set P : (Phase d →L[ℝ] Pos d) →L[ℝ] (Pos d →L[ℝ] Pos d) :=
    (ContinuousLinearMap.compL ℝ (Pos d) (Phase d) (Pos d)).flip A with hP
  have hd1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hfd1 : fderiv ℝ (fun x : Pos d => F (A x)) = fun x => P (fderiv ℝ F (A x)) := by
    funext x
    have := ((hd1 (A x)).hasFDerivAt.comp x A.hasFDerivAt).fderiv
    exact this
  have hfd2 : ∀ x, fderiv ℝ (fderiv ℝ (fun x : Pos d => F (A x))) x =
      P.comp ((fderiv ℝ (fderiv ℝ F) (A x)).comp A) := fun x => by
    rw [hfd1]
    exact (P.hasFDerivAt.comp x (((hd2 (A x)).hasFDerivAt).comp x A.hasFDerivAt)).fderiv
  refine ⟨hF.comp A.contDiff, fun x => ?_, fun x x' => ?_⟩
  · rw [hfd2]; exact (norm_pre_inl_le _).trans (h2 _)
  · have e : P.comp ((fderiv ℝ (fderiv ℝ F) (A x)).comp A) -
        P.comp ((fderiv ℝ (fderiv ℝ F) (A x')).comp A) =
        P.comp ((fderiv ℝ (fderiv ℝ F) (A x) - fderiv ℝ (fderiv ℝ F) (A x')).comp A) := by
      ext v w
      simp
    rw [hfd2, hfd2, e]
    refine (norm_pre_inl_le _).trans ((h3 _ _).trans (le_of_eq ?_))
    rw [← map_sub, hA, norm_inl_apply]

/-- A global bound on `D³` gives a global Lipschitz bound on `D²`. -/
theorem lip_D2_of_C3 {g : Phase d → ℝ} (h3 : ContDiff ℝ 3 g) {B : ℝ}
    (hB : ∀ z, ‖iteratedFDeriv ℝ 3 g z‖ ≤ B) (y y' : Phase d) :
    ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) y'‖ ≤ B * ‖y - y'‖ := by
  have hd1 : ContDiff ℝ 2 (fderiv ℝ g) := h3.fderiv_right (m := 2) (by norm_num)
  have hd2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ g)) := hd1.fderiv_right (m := 1) (by norm_num)
  have hdiff : Differentiable ℝ (fderiv ℝ (fderiv ℝ g)) := hd2.differentiable one_ne_zero
  refine lip_of_fderiv_bound (F := fderiv ℝ (fderiv ℝ g)) (DF := fderiv ℝ (fderiv ℝ (fderiv ℝ g)))
    (fun x => (hdiff x).hasFDerivAt) (fun z => ?_) y y'
  have e1 : ‖iteratedFDeriv ℝ 2 (fderiv ℝ g) z‖ = ‖iteratedFDeriv ℝ 3 g z‖ :=
    norm_iteratedFDeriv_fderiv (n := 2)
  have e2 : ‖iteratedFDeriv ℝ 1 (fderiv ℝ (fderiv ℝ g)) z‖ = ‖iteratedFDeriv ℝ 2 (fderiv ℝ g) z‖ :=
    norm_iteratedFDeriv_fderiv (n := 1) (f := fderiv ℝ g)
  rw [norm_iteratedFDeriv_one] at e2
  rw [e2, e1]
  exact hB z

/-- The reference field of a `C³` density: `C²`, with the order-2 and order-(2,1) bounds of `le8e_conv`. -/
theorem field_C2_of_C3 (hd1 : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {ft : Phase d → ℝ}
    {B R : ℝ} (hnn : ∀ y, 0 ≤ ft y) (h3 : ContDiff ℝ 3 ft)
    (hB : ∀ k ≤ 3, ∀ z, ‖iteratedFDeriv ℝ k ft z‖ ≤ B) (hR : ∀ z, ft z ≠ 0 → ‖z‖ ≤ R) :
    ContDiff ℝ 2 (fun x : Pos d => ∫ y, rieszForce s (x - y.1) ∂(densMeas ft)) ∧
    (∀ x, ‖fderiv ℝ (fderiv ℝ (fun x : Pos d => ∫ y, rieszForce s (x - y.1) ∂(densMeas ft))) x‖ ≤
      B * fieldConst d s R) ∧
    ∀ x x', ‖fderiv ℝ (fderiv ℝ (fun x : Pos d => ∫ y, rieszForce s (x - y.1) ∂(densMeas ft))) x -
      fderiv ℝ (fderiv ℝ (fun x : Pos d => ∫ y, rieszForce s (x - y.1) ∂(densMeas ft))) x'‖ ≤
        (B * fieldConst d s (R + 1) + 2 * B * fieldConst d s R) * ‖x - x'‖ := by
  have hg2 : ContDiff ℝ 2 ft := h3.of_le (by norm_num)
  have hB2 : ∀ y, ‖fderiv ℝ (fderiv ℝ ft) y‖ ≤ B := fun y => by
    have := hB 2 (by norm_num) y
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
  have hB3 := lip_D2_of_C3 h3 (fun z => hB 3 le_rfl z)
  obtain ⟨hcd, hsup, hlip⟩ := le8e_conv_core hd1 hs0 hsd hg2 hR hB2 hB3
  have hfun : (fun x : Pos d => ∫ y, rieszForce s (x - y.1) ∂(densMeas ft)) =
      fun x => (kTil s ⋆[smulBil d, volume] ft) (ContinuousLinearMap.inl ℝ (Pos d) (Pos d) x) :=
    funext fun x => densField_eq_conv s h3.continuous.measurable hnn x
  rw [hfun]
  exact comp_inl_C2 hcd hsup hlip

/-- Gap of the fields of two densities through the sup gap of the densities. -/
theorem field_diff_le (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d) {g g' : Phase d → ℝ}
    (hg : Measurable g) (hg' : Measurable g') {Af E R : ℝ} (hA : ∀ y, |g y| ≤ Af)
    (hA' : ∀ y, |g' y| ≤ Af) (hE : ∀ y, |g y - g' y| ≤ E)
    (hR : ∀ y, g y ≠ 0 → ‖y‖ ≤ R) (hR' : ∀ y, g' y ≠ 0 → ‖y‖ ≤ R) (x : Pos d) :
    ‖∫ y, rieszForce s (x - y.1) ∂(densMeas g) - ∫ y, rieszForce s (x - y.1) ∂(densMeas g')‖ ≤
      E * fieldConst d s R := by
  have hmax : ∀ {h : Phase d → ℝ}, (∀ y, |h y| ≤ Af) → ∀ y, |max (h y) 0| ≤ Af := fun {h} hh y => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hh y)) ((abs_nonneg _).trans (hh y))
  have hsup : ∀ {h : Phase d → ℝ}, (∀ y, h y ≠ 0 → ‖y‖ ≤ R) → ∀ y, max (h y) 0 ≠ 0 → ‖y‖ ≤ R :=
    fun {h} hh y hy => hh y (fun h0 => hy (by rw [h0, max_self]))
  have i1 := integrable_phase_kernel hd hs hsd (g := fun y => max (g y) 0)
    (hg.max measurable_const) (A := Af) (hmax hA) (hsup hR) x
  have i2 := integrable_phase_kernel hd hs hsd (g := fun y => max (g' y) 0)
    (hg'.max measurable_const) (A := Af) (hmax hA') (hsup hR') x
  rw [integral_densMeas_kernel hg, integral_densMeas_kernel hg', ← integral_sub i1 i2]
  simp only [← sub_smul]
  refine norm_integral_phase_kernel_le hd hs hsd (g := fun y => max (g y) 0 - max (g' y) 0)
    (A := E) (fun y => (abs_max_sub_max_le_abs _ _ _).trans (hE y)) (fun y hy => ?_) x
  by_cases h1 : g y = 0
  · by_cases h2 : g' y = 0
    · exact absurd (by simp [h1, h2]) hy
    · exact hR' y h2
  · exact hR y h1

/-- A family that is Lipschitz in `x` (uniformly) and in `t` (uniformly) is jointly continuous. -/
theorem joint_cont_of_lip {E : ℝ → Pos d → Pos d} {S : Set ℝ} {K₁ K₂ : ℝ}
    (hx : ∀ t ∈ S, ∀ x x', ‖E t x - E t x'‖ ≤ K₁ * ‖x - x'‖)
    (ht : ∀ t ∈ S, ∀ t' ∈ S, ∀ x, ‖E t x - E t' x‖ ≤ K₂ * |t - t'|) :
    ContinuousOn (fun p : ℝ × Pos d => E p.1 p.2) (S ×ˢ univ) := by
  have hK : 0 ≤ max K₁ 0 + max K₂ 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hL : LipschitzOnWith (max K₁ 0 + max K₂ 0).toNNReal (fun p : ℝ × Pos d => E p.1 p.2)
      (S ×ˢ univ) := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp p' hp' => ?_
    rw [Real.coe_toNNReal _ hK, dist_eq_norm, Prod.dist_eq]
    have h1 : ‖p.2 - p'.2‖ ≤ max (dist p.1 p'.1) (dist p.2 p'.2) := by
      rw [← dist_eq_norm]; exact le_max_right _ _
    have h2 : |p.1 - p'.1| ≤ max (dist p.1 p'.1) (dist p.2 p'.2) := by
      rw [← Real.dist_eq]; exact le_max_left _ _
    have e : E p.1 p.2 - E p'.1 p'.2 = (E p.1 p.2 - E p.1 p'.2) + (E p.1 p'.2 - E p'.1 p'.2) := by
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have a1 := hx p.1 hp.1 p.2 p'.2
    have a2 := ht p.1 hp.1 p'.1 hp'.1 p'.2
    have b1 : K₁ * ‖p.2 - p'.2‖ ≤ max K₁ 0 * max (dist p.1 p'.1) (dist p.2 p'.2) :=
      mul_le_mul (le_max_left _ _) h1 (norm_nonneg _) (le_max_right _ _)
    have b2 : K₂ * |p.1 - p'.1| ≤ max K₂ 0 * max (dist p.1 p'.1) (dist p.2 p'.2) :=
      mul_le_mul (le_max_left _ _) h2 (abs_nonneg _) (le_max_right _ _)
    nlinarith [b1, b2]
  exact hL.continuousOn

/-- Time-Lipschitz bound for the transported density, from the Lipschitz and co-Lipschitz bounds
of the flow maps and the bound on the time derivative of the flow. -/
theorem ft_time_lip {ft : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {f₀ : Phase d → ℝ}
    {E : ℝ → Pos d → Pos d} {T Rf c C₀ Eb : ℝ} {Lf : ℝ≥0} (hLf : LipschitzWith Lf f₀)
    (hftΦ : ∀ t ∈ Icc (0 : ℝ) T, ∀ w, ft t (Φ t w) = f₀ w)
    (hsupp : ∀ t ∈ Icc (0 : ℝ) T, ∀ y, ft t y ≠ 0 → ‖y‖ ≤ Rf)
    (hsurj : ∀ t ∈ Icc (0 : ℝ) T, ∀ y, ∃ w, Φ t w = y)
    (hlip : ∀ t ∈ Icc (0 : ℝ) T, ∀ w w', ‖Φ t w - Φ t w'‖ ≤ c * ‖w - w'‖)
    (hco : ∀ t ∈ Icc (0 : ℝ) T, ∀ w w', ‖w - w'‖ ≤ c * ‖Φ t w - Φ t w'‖)
    (hc : 0 ≤ c) (hRf : 0 ≤ Rf) (hC₀ : 0 ≤ C₀) (hEb0 : 0 ≤ Eb)
    (hC₀b : ∀ t ∈ Icc (0 : ℝ) T, ‖Φ t 0‖ ≤ C₀)
    (hΦd : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun u => Φ u z)
      ((Φ t z).2, E t (Φ t z).1) (Icc 0 T) t)
    (hEb : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖E t x‖ ≤ Eb) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ t' ∈ Icc (0 : ℝ) T, ∀ y,
      |ft t y - ft t' y| ≤ Lf * (c * (c * (c * (Rf + C₀)) + C₀ + Eb)) * |t - t'| := by
  intro t ht t' ht' y
  by_cases hy : ‖y‖ ≤ Rf
  · obtain ⟨w, hw⟩ := hsurj t ht y
    obtain ⟨w', hw'⟩ := hsurj t' ht' y
    have e1 : ft t y = f₀ w := by rw [← hw, hftΦ t ht w]
    have e2 : ft t' y = f₀ w' := by rw [← hw', hftΦ t' ht' w']
    have hw'b : ‖w'‖ ≤ c * (Rf + C₀) := by
      have h := hco t' ht' w' 0
      rw [sub_zero] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hc)
      calc ‖Φ t' w' - Φ t' 0‖ ≤ ‖Φ t' w'‖ + ‖Φ t' 0‖ := norm_sub_le _ _
        _ ≤ Rf + C₀ := by rw [hw']; exact add_le_add hy (hC₀b t' ht')
    have hder : ∀ u ∈ Icc (0 : ℝ) T, ‖((Φ u w').2, E u (Φ u w').1)‖ ≤ c * ‖w'‖ + C₀ + Eb := by
      intro u hu
      have h1 : ‖Φ u w'‖ ≤ c * ‖w'‖ + C₀ := by
        have h := hlip u hu w' 0
        rw [sub_zero] at h
        calc ‖Φ u w'‖ = ‖(Φ u w' - Φ u 0) + Φ u 0‖ := by rw [sub_add_cancel]
          _ ≤ ‖Φ u w' - Φ u 0‖ + ‖Φ u 0‖ := norm_add_le _ _
          _ ≤ c * ‖w'‖ + C₀ := add_le_add h (hC₀b u hu)
      have hcw : 0 ≤ c * ‖w'‖ := mul_nonneg hc (norm_nonneg _)
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · exact ((norm_snd_le _).trans h1).trans (by linarith)
      · exact (hEb u hu _).trans (by linarith)
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => Φ u w')
      (f' := fun u => ((Φ u w').2, E u (Φ u w').1)) (fun u hu => hΦd w' u hu) hder
      (convex_Icc 0 T) ht ht'
    have h5 : ‖w - w'‖ ≤ c * ‖Φ t' w' - Φ t w'‖ := by
      have h := hco t ht w w'
      have e : Φ t w - Φ t w' = Φ t' w' - Φ t w' := by rw [hw, hw']
      rwa [e] at h
    rw [e1, e2, ← Real.dist_eq]
    have hcm : c * ‖w'‖ ≤ c * (c * (Rf + C₀)) := mul_le_mul_of_nonneg_left hw'b hc
    calc dist (f₀ w) (f₀ w') ≤ Lf * dist w w' := hLf.dist_le_mul w w'
      _ = Lf * ‖w - w'‖ := by rw [dist_eq_norm]
      _ ≤ Lf * (c * ((c * ‖w'‖ + C₀ + Eb) * ‖t' - t‖)) := by
          gcongr
          exact h5.trans (mul_le_mul_of_nonneg_left hmv hc)
      _ ≤ Lf * (c * ((c * (c * (Rf + C₀)) + C₀ + Eb) * ‖t' - t‖)) := by gcongr
      _ = Lf * (c * (c * (c * (Rf + C₀)) + C₀ + Eb)) * |t - t'| := by
          rw [Real.norm_eq_abs, abs_sub_comm]; ring
  · have z1 : ft t y = 0 := by by_contra h; exact hy (hsupp t ht y h)
    have z2 : ft t' y = 0 := by by_contra h; exact hy (hsupp t' ht' y h)
    rw [z1, z2, sub_zero, abs_zero]
    positivity

/-- **2j.** The reference field `E t = rieszField s ((pushDensity f₀ Φ t).map Prod.fst)` is `C²` on
`[0, T*]`, with uniform bounds on `D²E_t` and on `Lip D²E_t`, and `E` is jointly continuous on
`[0, T*] × Pos d`. -/
theorem ref_field_U (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) {q : ℕ}
    {hq : 2 * q ≤ d} {cb : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq cb h f₀) {Tst : ℝ}
    (hTst : ENNReal.ofReal Tst < rieszTMax s f₀) (hT : 0 ≤ Tst)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f₀ Tst Φ) :
    ∃ A₂ A₃ : ℝ, 0 ≤ A₂ ∧ 0 ≤ A₃ ∧
      (∀ t ∈ Icc (0 : ℝ) Tst, ContDiff ℝ 2 (rieszField s ((pushDensity f₀ Φ t).map Prod.fst))) ∧
      (∀ t ∈ Icc (0 : ℝ) Tst, ∀ x,
        ‖fderiv ℝ (fderiv ℝ (rieszField s ((pushDensity f₀ Φ t).map Prod.fst))) x‖ ≤ A₂) ∧
      (∀ t ∈ Icc (0 : ℝ) Tst, ∀ x x',
        ‖fderiv ℝ (fderiv ℝ (rieszField s ((pushDensity f₀ Φ t).map Prod.fst))) x -
          fderiv ℝ (fderiv ℝ (rieszField s ((pushDensity f₀ Φ t).map Prod.fst))) x'‖ ≤ A₃ * ‖x - x'‖) ∧
      ContinuousOn (fun p : ℝ × Pos d => rieszField s ((pushDensity f₀ Φ p.1).map Prod.fst) p.2)
        (Icc 0 Tst ×ˢ univ) := by
  have hsd1 : s + 1 < d := by linarith
  have hd1 : 1 ≤ d := by omega
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, hT⟩
  obtain ⟨ft, AE, Af, Rf, hAE0, hAf0, hΦ0, hΦd, hEd, hE1, hE2, hmeas, hft0, hftd, hft1, hft2,
    hfle, hsupp, hftΦ, hEint, hlipΦ, hcolip⟩ :=
    KineticRiesz.Impl.LaneA.LemEstPicRef.pic_ref_pack hd hs0 hsd hbump hTst hT hΦ
  obtain ⟨ft₃, B, R, hB⟩ := rieszCharSol_bump_smooth hd s hs0 hsd q hq f₀ cb h hbump Tst hTst hΦ
  have hsurj := LemEstC1Ref.ref_surj hd hs0 hsd hbump hΦ
  have hsame : ∀ t ∈ Icc (0 : ℝ) Tst, ft t = ft₃ t := fun t ht => funext fun y => by
    obtain ⟨w, rfl⟩ := hsurj t ht y
    rw [hftΦ t ht w, (hB t ht).2.1 w]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans ((hB 0 h0T).2.2.2.1 0 (by norm_num) 0)
  have hfc := fieldConst_nonneg hsd1 R
  have hfc1 := fieldConst_nonneg hsd1 (R + 1)
  have hEfun : ∀ t ∈ Icc (0 : ℝ) Tst, rieszField s ((pushDensity f₀ Φ t).map Prod.fst) =
      fun x => ∫ y, rieszForce s (x - y.1) ∂(densMeas (ft₃ t)) := fun t ht =>
    funext fun x => by rw [hEint t ht x, hsame t ht]
  have hC2 := fun t (ht : t ∈ Icc (0 : ℝ) Tst) =>
    field_C2_of_C3 hd1 hs0 hsd1 (ft := ft₃ t) (B := B) (R := R)
      (fun y => by rw [← hsame t ht]; exact hft0 t ht y) (hB t ht).2.2.1 (hB t ht).2.2.2.1
      (hB t ht).2.2.2.2
  refine ⟨B * fieldConst d s R, B * fieldConst d s (R + 1) + 2 * B * fieldConst d s R,
    mul_nonneg hB0 hfc, by positivity, ?_, ?_, ?_, ?_⟩
  · intro t ht; rw [hEfun t ht]; exact (hC2 t ht).1
  · intro t ht x; rw [hEfun t ht]; exact (hC2 t ht).2.1 x
  · intro t ht x x'; rw [hEfun t ht]; exact (hC2 t ht).2.2 x x'
  · -- joint continuity: Lipschitz in `x` (`‖DE‖ ≤ AE`) and in `t` (transport of the density)
    set Rf' : ℝ := max Rf 0 with hRf'
    have hRf0 : 0 ≤ Rf' := le_max_right _ _
    have hsupp' : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ y, ft t y ≠ 0 → ‖y‖ ≤ Rf' := fun t ht y hy =>
      (hsupp t ht y hy).trans (le_max_left _ _)
    have hfc' := fieldConst_nonneg hsd1 Rf'
    obtain ⟨Lf, hLf⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
      (KineticRiesz.LaneA.bumpWith_hasCompactSupport hbump)
      (KineticRiesz.LaneA.bumpWith_contDiff hbump (n := 1)) (by norm_num)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun t => Φ t 0)
      (fun t ht => (hΦd 0 t ht).continuousWithinAt)
    set C₀ : ℝ := max C 0 with hC₀
    have hC₀0 : 0 ≤ C₀ := le_max_right _ _
    set Eb : ℝ := Af * fieldConst d s Rf' with hEbdef
    have hEb0 : 0 ≤ Eb := mul_nonneg hAf0 hfc'
    have hEA : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ y, |ft t y| ≤ Af := fun t ht y => by
      rw [abs_of_nonneg (hft0 t ht y)]; exact hfle t ht y
    have hEb : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x,
        ‖rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x‖ ≤ Eb := fun t ht x => by
      rw [hEint t ht x]
      exact norm_densMeas_field_le hd1 hs0 hsd1 (hmeas t ht) (hEA t ht) (hsupp' t ht) x
    have htl := ft_time_lip (ft := ft) (Φ := Φ) (f₀ := f₀)
      (E := fun t x => rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x) (T := Tst) (Rf := Rf')
      (c := Real.exp ((1 + AE) * Tst)) (C₀ := C₀) (Eb := Eb) hLf hftΦ hsupp' hsurj hlipΦ hcolip
      (Real.exp_pos _).le hRf0 hC₀0 hEb0 (fun t ht => (hC t ht).trans (le_max_left _ _)) hΦd hEb
    refine joint_cont_of_lip (E := fun t x => rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x)
      (S := Icc (0 : ℝ) Tst) (K₁ := AE) (K₂ := Lf * (Real.exp ((1 + AE) * Tst) *
        (Real.exp ((1 + AE) * Tst) * (Real.exp ((1 + AE) * Tst) * (Rf' + C₀)) + C₀ + Eb)) *
          fieldConst d s Rf') (fun t ht x x' => ?_) (fun t ht t' ht' x => ?_)
    · exact LemEstC1Gap.lip_of_deriv_bound (hEd t ht) (hE1 t ht) x x'
    · show ‖rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x -
        rieszField s ((pushDensity f₀ Φ t').map Prod.fst) x‖ ≤ _
      rw [hEint t ht x, hEint t' ht' x]
      refine (field_diff_le hd1 hs0 hsd1 (hmeas t ht) (hmeas t' ht') (hEA t ht) (hEA t' ht')
        (fun y => htl t ht t' ht' y) (hsupp' t ht) (hsupp' t' ht') x).trans (le_of_eq ?_)
      ring

end KineticRiesz.Impl.LaneAH.LemEstRefC2
