module

public import KineticRiesz.Impl.LaneC.PropGradientTwohitParts
public import KineticRiesz.Impl.LaneC.LemFieldderShiftCondVel

/-!
# eq:twohit, second conjunct: the two shifted kinds (source l.2039-2075)

- `twohit_vel_case`: velocity shift (eq:vel). Change `v ↦ v - ζ U` at fixed `x` (`|∂_v U| = o(1)` from eq:UD),
  then the unshifted two-output change of variables at scale `σ`.
- `twohit_pos_case`: position shift (eq:pos), scale `σ = H`, with the shift's Lipschitz and `∂_u` bounds of eq:ED.
Both take the calm bounds in exactly the shape of `shift_UD` / `shift_ED` (shifts interface v5) at every
configuration `update Z j p`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}

theorem calmX_of_sum_le [NeZero d] {N : ℕ} {V : Type*} [NormedAddCommGroup V] {F : Config d N → V}
    {Y : Config d N} {L : Fin N → ℝ} {A : ℝ} (h : ∀ k, CalmX F Y k (L k)) (hs : ∑ k, L k ≤ A)
    (j : Fin N) : CalmX F Y j A :=
  calmX_mono (h j) ((Finset.single_le_sum (f := L) (fun k _ => LemFieldderAux.calm_nonneg'
    (fun x => norm_nonneg (F (updX Y k x) - F Y)) (h k)) (Finset.mem_univ j)).trans hs)

theorem calmV_of_sum_le [NeZero d] {N : ℕ} {V : Type*} [NormedAddCommGroup V] {F : Config d N → V}
    {Y : Config d N} {L : Fin N → ℝ} {A : ℝ} (h : ∀ k, CalmV F Y k (L k)) (hs : ∑ k, L k ≤ A)
    (j : Fin N) : CalmV F Y j A :=
  calmV_mono (h j) ((Finset.single_le_sum (f := L) (fun k _ => LemFieldderAux.calm_nonneg'
    (fun v => norm_nonneg (F (updV Y k v) - F Y)) (h k)) (Finset.mem_univ j)).trans hs)

theorem calm_of_Hsum [NeZero d] {N : ℕ} {V : Type*} [NormedAddCommGroup V] {F : Config d N → V}
    {Y : Config d N} {Lx Lv : Fin N → ℝ} {H B : ℝ} (hH : 0 < H) (hx : ∀ k, CalmX F Y k (Lx k))
    (hv : ∀ k, CalmV F Y k (Lv k)) (hs : ∑ k, (H * Lx k + Lv k) ≤ B) (j : Fin N) :
    CalmX F Y j (B / H) ∧ CalmV F Y j B := by
  have hnx : ∀ k, 0 ≤ Lx k := fun k => LemFieldderAux.calm_nonneg'
    (fun x => norm_nonneg (F (updX Y k x) - F Y)) (hx k)
  have hnv : ∀ k, 0 ≤ Lv k := fun k => LemFieldderAux.calm_nonneg'
    (fun v => norm_nonneg (F (updV Y k v) - F Y)) (hv k)
  have hle : H * Lx j + Lv j ≤ B :=
    (Finset.single_le_sum (f := fun k => H * Lx k + Lv k)
      (fun k _ => add_nonneg (mul_nonneg hH.le (hnx k)) (hnv k)) (Finset.mem_univ j)).trans hs
  refine ⟨calmX_mono (hx j) ?_, calmV_mono (hv j) (by nlinarith [mul_nonneg hH.le (hnx j)])⟩
  rw [le_div_iff₀ hH]; nlinarith [hnv j]

theorem hitDiff_vel_eq (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ) (f : ℝ → Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (src : Finset (Fin N))
    (Z : Config d N) {i j : Fin N} (hij : i ≠ j) (ζ t u : ℝ) (z : Phase d) :
    hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inl ζ)) (Function.update Z j z) j i t u =
      (flowAt Zf u t (z.1, z.2 - ζ • Ushift K χ r₀ M δ H α f Zf src (Function.update Z j z) j i t)).1 -
        Xtilde K χ r₀ M δ H α f Zf src Z i j ζ t u := by
  show Xtilde K χ r₀ M δ H α f Zf src (Function.update Z j z) j i ζ t u -
    Xtilde K χ r₀ M δ H α f Zf src (Function.update Z j z) i j ζ t u = _
  rw [Xtilde_update_fixed K χ r₀ M δ H α f Zf src Z hij z]
  congr 1
  unfold Xtilde
  rw [Function.update_self]

theorem hitDiff_pos_eq (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ) (f : ℝ → Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (src : Finset (Fin N))
    (Z : Config d N) {i j : Fin N} (hij : i ≠ j) (t u : ℝ) (z : Phase d) :
    hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) (Function.update Z j z) j i t u =
      (flowAt Zf u t z).1 + Eshift K χ r₀ M δ H α f Zf src (Function.update Z j z) j i t u -
        Xhat K χ r₀ M δ H α f Zf src Z i j t u := by
  show Xhat K χ r₀ M δ H α f Zf src (Function.update Z j z) j i t u -
    Xhat K χ r₀ M δ H α f Zf src (Function.update Z j z) i j t u = _
  rw [Xhat_update_fixed K χ r₀ M δ H α f Zf src Z hij z]
  congr 1
  unfold Xhat
  rw [Function.update_self]

/-- Bounding the weight by its supremum. -/
theorem weight_out {ω : Phase d → ℝ} {Mw : ℝ} (hω : ∀ z, ω z ≤ Mw) (a b : Phase d → ℝ≥0∞) :
    ∫⁻ z, ENNReal.ofReal (ω z) * a z * b z ≤ ENNReal.ofReal Mw * ∫⁻ z, a z * b z := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [mul_assoc]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hω z)) le_rfl

/-- **eq:twohit, velocity-shifted kind** (second conjunct, before the weight). -/
theorem twohit_vel_case (d : ℕ) [NeZero d] : ∃ Kv : ℝ, 0 < Kv ∧
    ∀ (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ) (f : ℝ → Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (src : Finset (Fin N))
    (Z : Config d N) (i j : Fin N), i ≠ j → ∀ {Lf : ℝ≥0} {t u u' ζ σ Cr Cv B : ℝ},
    (∀ a b, LipschitzWith Lf (flowAt Zf a b)) → 0 < H → 0 < σ → σ ≤ 1 → u ≠ u' →
    u ∈ Icc (max (t - σ) 0) t → u' ∈ Icc (max (t - σ) 0) t → ζ ∈ Icc (0 : ℝ) 1 →
    0 ≤ Cr → 0 ≤ Cv → Cr * σ ≤ 1 / 8 → Cv * σ ≤ 1 / 8 → B ≤ 1 / 2 →
    (∀ p p' : Phase d, ‖((flowAt Zf u' t p).1 - p.1 + (t - u') • p.2) -
      ((flowAt Zf u' t p').1 - p'.1 + (t - u') • p'.2)‖ ≤ Cr * (t - u') ^ 2 * ‖p - p'‖) →
    (∀ p p' : Phase d, ‖((flowAt Zf u t p).1 - (flowAt Zf u' t p).1 - (u - u') • p.2) -
      ((flowAt Zf u t p').1 - (flowAt Zf u' t p').1 - (u - u') • p'.2)‖ ≤ Cv * σ * |u - u'| * ‖p - p'‖) →
    (∀ p : Phase d, ∃ Lx Lv : Fin N → ℝ,
      (∀ k, CalmX (fun Y => Ushift K χ r₀ M δ H α f Zf src Y j i t) (Function.update Z j p) k (Lx k)) ∧
      (∀ k, CalmV (fun Y => Ushift K χ r₀ M δ H α f Zf src Y j i t) (Function.update Z j p) k (Lv k)) ∧
      ∑ k, (H * Lx k + Lv k) ≤ B) →
    ∀ rad : ℝ, 0 ≤ rad →
    ∫⁻ z, (closedBall (0 : Pos d) rad).indicator 1
          (hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inl ζ)) (Function.update Z j z) j i t u) *
        (closedBall (0 : Pos d) rad).indicator 1
          (hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inl ζ)) (Function.update Z j z) j i t u') ≤
      ENNReal.ofReal (Kv * rad ^ (2 * d) / |u - u'| ^ d) := by
  obtain ⟨Kv, hKv, hcore⟩ := twohit_core_fibre d
  refine ⟨Kv, hKv, ?_⟩
  intro K χ r₀ M δ H α f T Zf N src Z i j hij Lf t u u' ζ σ Cr Cv B hLf hH hσ0 hσ1 huu hu hu' hζ hCr hCv
    hs1 hs2 hB hrow hdq hU rad hrad
  set U : Phase d → Pos d := fun p => Ushift K χ r₀ M δ H α f Zf src (Function.update Z j p) j i t with hUdef
  have hcalm : ∀ p : Phase d,
      CalmX (fun Y => Ushift K χ r₀ M δ H α f Zf src Y j i t) (Function.update Z j p) j (B / H) ∧
      CalmV (fun Y => Ushift K χ r₀ M δ H α f Zf src Y j i t) (Function.update Z j p) j B := by
    intro p
    obtain ⟨Lx, Lv, hx, hv, hs⟩ := hU p
    exact calm_of_Hsum hH hx hv hs j
  have hB0 : 0 ≤ B := by
    obtain ⟨Lx, Lv, hx, hv, hs⟩ := hU 0
    refine le_trans (Finset.sum_nonneg fun k _ => add_nonneg (mul_nonneg hH.le ?_) ?_) hs
    · exact LemFieldderAux.calm_nonneg' (fun x => norm_nonneg _) (hx k)
    · exact LemFieldderAux.calm_nonneg' (fun v => norm_nonneg _) (hv k)
  have hlip : ∀ p p' : Phase d, ‖U p' - U p‖ ≤ B / H * ‖p'.1 - p.1‖ + B * ‖p'.2 - p.2‖ :=
    calm_lip_one (fun Y => Ushift K χ r₀ M δ H α f Zf src Y j i t) Z j hcalm
  have hUc : Continuous U := by
    have hBH0 : 0 ≤ B / H + B := add_nonneg (div_nonneg hB0 hH.le) hB0
    refine (LipschitzWith.of_dist_le_mul (K := ⟨B / H + B, hBH0⟩) fun a b => ?_).continuous
    show dist (U a) (U b) ≤ (B / H + B) * dist a b
    rw [dist_eq_norm, dist_eq_norm, ← norm_neg, neg_sub]
    refine (hlip a b).trans ?_
    have h1 : ‖b.1 - a.1‖ ≤ ‖a - b‖ := by
      rw [← norm_neg, neg_sub]; exact norm_fst_le (a - b)
    have h2 : ‖b.2 - a.2‖ ≤ ‖a - b‖ := by
      rw [← norm_neg, neg_sub]; exact norm_snd_le (a - b)
    have hBH : 0 ≤ B / H := div_nonneg hB0 hH.le
    nlinarith
  have hfib : ∀ x v v' : Pos d, ‖ζ • (U (x, v) - U (x, v'))‖ ≤ 1 / 2 * ‖v - v'‖ := by
    intro x v v'
    have h := hlip (x, v') (x, v)
    simp only [sub_self, norm_zero, mul_zero, zero_add] at h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hζ.1]
    calc ζ * ‖U (x, v) - U (x, v')‖ ≤ 1 * (B * ‖v - v'‖) :=
          mul_le_mul hζ.2 h (norm_nonneg _) zero_le_one
      _ ≤ 1 / 2 * ‖v - v'‖ := by nlinarith [norm_nonneg (v - v')]
  have hτ0 : 0 ≤ t - u' := by linarith [hu'.2]
  have hτσ : t - u' ≤ σ := by linarith [hu'.1, le_max_left (t - σ) 0]
  have hrow' : ∀ p p' : Phase d, ‖((flowAt Zf u' t p).1 - p.1 + (t - u') • p.2) -
      ((flowAt Zf u' t p').1 - p'.1 + (t - u') • p'.2)‖ ≤ Cr * σ ^ 2 * ‖p - p'‖ := by
    intro p p'
    refine (hrow p p').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCr) (norm_nonneg _))
    exact pow_le_pow_left₀ hτ0 hτσ 2
  have key := hcore hσ0 hσ1 hτ0 hτσ huu hCr hCv hs1 hs2 (fun p => (flowAt Zf u t p).1)
    (fun p => (flowAt Zf u' t p).1) U (Xtilde K χ r₀ M δ H α f Zf src Z i j ζ t u)
    (Xtilde K χ r₀ M δ H α f Zf src Z i j ζ t u') ζ
    (continuous_fst.comp (hLf u t).continuous) (continuous_fst.comp (hLf u' t).continuous) hUc hfib
    hrow' hdq rad hrad
  simp only [hitDiff_vel_eq K χ r₀ M δ H α f Zf src Z hij]
  exact key

/-- **eq:twohit, position-shifted kind** (second conjunct, before the weight), scale `σ = H`. -/
theorem twohit_pos_case (d : ℕ) [NeZero d] : ∃ Kp : ℝ, 0 < Kp ∧
    ∀ (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ) (f : ℝ → Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (src : Finset (Fin N))
    (Z : Config d N) (i j : Fin N), i ≠ j → ∀ {t u u' Cr Cv CE η : ℝ},
    0 < H → H ≤ 1 → u ≠ u' → u ∈ Icc (max (t - H) 0) t → u' ∈ Icc (max (t - H) 0) t →
    0 ≤ Cr → 0 ≤ Cv → 0 ≤ CE → 0 ≤ η → Cr * H + 2 * (CE * η) ≤ 1 / 8 → Cv * H + 2 * (CE * η) ≤ 1 / 8 →
    (∀ p p' : Phase d, ‖((flowAt Zf u' t p).1 - p.1 + (t - u') • p.2) -
      ((flowAt Zf u' t p').1 - p'.1 + (t - u') • p'.2)‖ ≤ Cr * (t - u') ^ 2 * ‖p - p'‖) →
    (∀ p p' : Phase d, ‖((flowAt Zf u t p).1 - (flowAt Zf u' t p).1 - (u - u') • p.2) -
      ((flowAt Zf u t p').1 - (flowAt Zf u' t p').1 - (u - u') • p'.2)‖ ≤ Cv * H * |u - u'| * ‖p - p'‖) →
    (∀ p : Phase d, ∀ r ∈ Icc (max (t - H) 0) t,
      ∃ (Lx Lv Lx' Lv' : Fin N → ℝ) (E' : Pos d),
        (∀ k, CalmX (fun Y => Eshift K χ r₀ M δ H α f Zf src Y j i t r) (Function.update Z j p) k (Lx k)) ∧
        (∀ k, CalmV (fun Y => Eshift K χ r₀ M δ H α f Zf src Y j i t r) (Function.update Z j p) k (Lv k)) ∧
        HasDerivWithinAt (fun u'' => Eshift K χ r₀ M δ H α f Zf src (Function.update Z j p) j i t u'') E'
          (Icc (max (t - H) 0) t) r ∧
        (∀ k, CalmX (fun Y => derivWithin (fun u'' => Eshift K χ r₀ M δ H α f Zf src Y j i t u'')
          (Icc (max (t - H) 0) t) r) (Function.update Z j p) k (Lx' k)) ∧
        (∀ k, CalmV (fun Y => derivWithin (fun u'' => Eshift K χ r₀ M δ H α f Zf src Y j i t u'')
          (Icc (max (t - H) 0) t) r) (Function.update Z j p) k (Lv' k)) ∧
        ∑ k, Lx k ≤ CE * η ∧ ∑ k, Lv k ≤ CE * (t - r) * η ∧
        ∑ k, Lx' k ≤ CE * H⁻¹ * η ∧ ∑ k, Lv' k ≤ CE * η) →
    ∀ rad : ℝ, 0 ≤ rad →
    ∫⁻ z, (closedBall (0 : Pos d) rad).indicator 1
          (hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) (Function.update Z j z) j i t u) *
        (closedBall (0 : Pos d) rad).indicator 1
          (hitDiff K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) (Function.update Z j z) j i t u') ≤
      ENNReal.ofReal (Kp * rad ^ (2 * d) / |u - u'| ^ d) := by
  obtain ⟨Kp, hKp, hcore⟩ := twohit_core d
  refine ⟨Kp, hKp, ?_⟩
  intro K χ r₀ M δ H α f T Zf N src Z i j hij t u u' Cr Cv CE η hH0 hH1 huu hu hu' hCr hCv hCE hη hs1 hs2
    hrow hdq hE rad hrad
  set W := Icc (max (t - H) 0) t with hW
  set Ef : Phase d → ℝ → Pos d := fun p r =>
    Eshift K χ r₀ M δ H α f Zf src (Function.update Z j p) j i t r with hEf
  set Df : Phase d → ℝ → Pos d := fun p r =>
    derivWithin (fun u'' => Eshift K χ r₀ M δ H α f Zf src (Function.update Z j p) j i t u'') W r with hDf
  have hCEη : 0 ≤ CE * η := mul_nonneg hCE hη
  have hτ0 : 0 ≤ t - u' := by linarith [hu'.2]
  have hτH : t - u' ≤ H := by linarith [hu'.1, le_max_left (t - H) 0]
  -- the shift at `u'`: Lipschitz
  have hE' : ∀ p p' : Phase d, ‖Ef p u' - Ef p' u'‖ ≤
      2 * (CE * η) * max ‖(p - p').1‖ (H * ‖(p - p').2‖) := by
    intro p p'
    have hcalm : ∀ q : Phase d,
        CalmX (fun Y => Eshift K χ r₀ M δ H α f Zf src Y j i t u') (Function.update Z j q) j (CE * η) ∧
        CalmV (fun Y => Eshift K χ r₀ M δ H α f Zf src Y j i t u') (Function.update Z j q) j
          (CE * (t - u') * η) := by
      intro q
      obtain ⟨Lx, Lv, -, -, -, hx, hv, -, -, -, hsx, hsv, -, -⟩ := hE q u' hu'
      exact ⟨calmX_of_sum_le hx hsx j, calmV_of_sum_le hv hsv j⟩
    have h := calm_lip_one (fun Y => Eshift K χ r₀ M δ H α f Zf src Y j i t u') Z j hcalm p' p
    set m := max ‖(p - p').1‖ (H * ‖(p - p').2‖)
    have m1 : ‖p.1 - p'.1‖ ≤ m := le_max_left _ _
    have m2 : H * ‖p.2 - p'.2‖ ≤ m := le_max_right _ _
    have e3 : CE * (t - u') * η * ‖p.2 - p'.2‖ ≤ CE * η * (H * ‖p.2 - p'.2‖) := by
      have := mul_le_mul_of_nonneg_left hτH hCEη
      nlinarith [norm_nonneg (p.2 - p'.2)]
    have e4 := mul_le_mul_of_nonneg_left m1 hCEη
    have e5 := mul_le_mul_of_nonneg_left m2 hCEη
    simp only [hEf]
    linarith
  -- the `u`-difference quotient of the shift: mean value in time
  have hlt : max (t - H) 0 < t := by
    rcases lt_or_gt_of_ne huu with h | h
    · exact lt_of_le_of_lt hu.1 (lt_of_lt_of_le h hu'.2)
    · exact lt_of_le_of_lt hu'.1 (lt_of_lt_of_le h hu.2)
  have hsub : uIcc u u' ⊆ W := uIcc_subset_Icc hu hu'
  have hEd : ∀ p p' : Phase d, ‖(Ef p u - Ef p u') - (Ef p' u - Ef p' u')‖ ≤
      2 * (CE * η) * H⁻¹ * |u - u'| * max ‖(p - p').1‖ (H * ‖(p - p').2‖) := by
    intro p p'
    set m := max ‖(p - p').1‖ (H * ‖(p - p').2‖) with hm
    have hm0 : 0 ≤ m := (norm_nonneg _).trans (le_max_left _ _)
    have hder : ∀ r ∈ uIcc u u', HasDerivWithinAt (fun r => Ef p r - Ef p' r) (Df p r - Df p' r)
        (uIcc u u') r := by
      intro r hr
      obtain ⟨-, -, -, -, E1, -, -, hd1, -⟩ := hE p r (hsub hr)
      obtain ⟨-, -, -, -, E2, -, -, hd2, -⟩ := hE p' r (hsub hr)
      exact (hd1.differentiableWithinAt.hasDerivWithinAt.sub
        hd2.differentiableWithinAt.hasDerivWithinAt).mono hsub
    have hbd : ∀ r ∈ uIcc u u', ‖Df p r - Df p' r‖ ≤ 2 * (CE * η) * H⁻¹ * m := by
      intro r hr
      have hcalm : ∀ q : Phase d,
          CalmX (fun Y => derivWithin (fun u'' => Eshift K χ r₀ M δ H α f Zf src Y j i t u'') W r)
            (Function.update Z j q) j (CE * H⁻¹ * η) ∧
          CalmV (fun Y => derivWithin (fun u'' => Eshift K χ r₀ M δ H α f Zf src Y j i t u'') W r)
            (Function.update Z j q) j (CE * η) := by
        intro q
        obtain ⟨-, -, Lx', Lv', -, -, -, -, hx', hv', -, -, hsx', hsv'⟩ := hE q r (hsub hr)
        exact ⟨calmX_of_sum_le hx' hsx' j, calmV_of_sum_le hv' hsv' j⟩
      have h := calm_lip_one
        (fun Y => derivWithin (fun u'' => Eshift K χ r₀ M δ H α f Zf src Y j i t u'') W r) Z j hcalm p' p
      have m1 : ‖p.1 - p'.1‖ ≤ m := le_max_left _ _
      have m2 : H * ‖p.2 - p'.2‖ ≤ m := le_max_right _ _
      have hHi : 0 ≤ H⁻¹ := inv_nonneg.2 hH0.le
      have e1 : CE * H⁻¹ * η * ‖p.1 - p'.1‖ ≤ CE * η * H⁻¹ * m := by
        have := mul_le_mul_of_nonneg_left m1 (mul_nonneg hCEη hHi)
        linarith
      have e2 : CE * η * ‖p.2 - p'.2‖ = CE * η * H⁻¹ * (H * ‖p.2 - p'.2‖) := by
        field_simp
      have e3 := mul_le_mul_of_nonneg_left m2 (mul_nonneg hCEη hHi)
      simp only [hDf]
      linarith
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_uIcc u u')
      right_mem_uIcc left_mem_uIcc
    have e : (Ef p u - Ef p u') - (Ef p' u - Ef p' u') = (Ef p u - Ef p' u) - (Ef p u' - Ef p' u') := by
      abel
    rw [e]
    refine hmv.trans (le_of_eq ?_)
    rw [Real.norm_eq_abs]
    ring
  have hrow' : ∀ p p' : Phase d, ‖((flowAt Zf u' t p).1 - p.1 + (t - u') • p.2) -
      ((flowAt Zf u' t p').1 - p'.1 + (t - u') • p'.2)‖ ≤ Cr * H ^ 2 * ‖p - p'‖ := by
    intro p p'
    refine (hrow p p').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCr) (norm_nonneg _))
    exact pow_le_pow_left₀ hτ0 hτH 2
  have key := hcore (a := 2 * (CE * η)) (b := 2 * (CE * η)) hH0 hH1 hτ0 hτH huu hCr hCv hs1 hs2
    (fun p => (flowAt Zf u t p).1) (fun p => (flowAt Zf u' t p).1) (fun p => Ef p u) (fun p => Ef p u')
    (Xhat K χ r₀ M δ H α f Zf src Z i j t u) (Xhat K χ r₀ M δ H α f Zf src Z i j t u') hrow' hdq hE' hEd
    rad hrad
  simp only [hitDiff_pos_eq K χ r₀ M δ H α f Zf src Z hij]
  exact key

end KineticRiesz.Impl.LaneC.PropGradientAux
