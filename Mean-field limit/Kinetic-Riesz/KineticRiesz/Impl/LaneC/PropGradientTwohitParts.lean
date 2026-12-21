module

public import KineticRiesz.Impl.LaneC.PropGradientTwohitVol
public import KineticRiesz.Impl.LaneC.PropGradientTreeCalm

/-!
# eq:twohit, second conjunct: generic parts (source l.2041-2075)

- `Bfield_update_fixed`, `Ushift_update_fixed`, `Eshift_update_fixed`, `Xtilde_update_fixed`,
  `Xhat_update_fixed`: the fixed endpoint's shifted path does not depend on the integrated label
  ("both shifts omit the other label", "The other path is independent of `(x,v)`").
- `hits_le`: two hits at `u ≠ u'` put `Y(u')` in `B_rad` and `(Y(u)-Y(u'))/(u-u')` in `B_{2 rad/|u-u'|}`.
- `calm_lip_one`: calm constants along the fibre of one label give a Lipschitz bound in that label.
- `twohit_core`: the volume bound for `Y(u) = X(u) + E(u) - c(u)` with near-shear rows.
- `twohit_core_fibre`: the same after the change `v ↦ v - ζ U` (velocity kind).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}

section Update

variable (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ) (f : ℝ → Phase d → ℝ) {T : ℝ≥0}
  (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (src : Finset (Fin N))

theorem Bfield_update_fixed (Z : Config d N) {i j : Fin N} (hij : i ≠ j) (z : Phase d) (t w : ℝ) :
    Bfield K χ r₀ M δ H α f Zf src (Function.update Z j z) i j t w =
      Bfield K χ r₀ M δ H α f Zf src Z i j t w := by
  unfold Bfield
  rw [Function.update_of_ne hij]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.mem_filter.1 hk).2.2]

theorem Ushift_update_fixed (Z : Config d N) {i j : Fin N} (hij : i ≠ j) (z : Phase d) (t : ℝ) :
    Ushift K χ r₀ M δ H α f Zf src (Function.update Z j z) i j t =
      Ushift K χ r₀ M δ H α f Zf src Z i j t := by
  unfold Ushift
  simp only [Bfield_update_fixed K χ r₀ M δ H α f Zf src Z hij z]

theorem Eshift_update_fixed (Z : Config d N) {i j : Fin N} (hij : i ≠ j) (z : Phase d) (t u : ℝ) :
    Eshift K χ r₀ M δ H α f Zf src (Function.update Z j z) i j t u =
      Eshift K χ r₀ M δ H α f Zf src Z i j t u := by
  unfold Eshift
  simp only [Bfield_update_fixed K χ r₀ M δ H α f Zf src Z hij z, Function.update_of_ne hij]

theorem Xtilde_update_fixed (Z : Config d N) {i j : Fin N} (hij : i ≠ j) (z : Phase d) (ζ t u : ℝ) :
    Xtilde K χ r₀ M δ H α f Zf src (Function.update Z j z) i j ζ t u =
      Xtilde K χ r₀ M δ H α f Zf src Z i j ζ t u := by
  unfold Xtilde
  rw [Ushift_update_fixed K χ r₀ M δ H α f Zf src Z hij z, Function.update_of_ne hij]

theorem Xhat_update_fixed (Z : Config d N) {i j : Fin N} (hij : i ≠ j) (z : Phase d) (t u : ℝ) :
    Xhat K χ r₀ M δ H α f Zf src (Function.update Z j z) i j t u =
      Xhat K χ r₀ M δ H α f Zf src Z i j t u := by
  unfold Xhat
  rw [Eshift_update_fixed K χ r₀ M δ H α f Zf src Z hij z, Function.update_of_ne hij]

end Update

/-- Two hits give the two output balls. -/
theorem hits_le {u u' rad : ℝ} (huu : u ≠ u') (a b : Pos d) :
    (closedBall (0 : Pos d) rad).indicator (1 : Pos d → ℝ≥0∞) a *
        (closedBall (0 : Pos d) rad).indicator 1 b ≤
      (closedBall (0 : Pos d) rad).indicator 1 b *
        (closedBall (0 : Pos d) (2 * rad / |u - u'|)).indicator 1 ((u - u')⁻¹ • (a - b)) := by
  by_cases ha : a ∈ closedBall (0 : Pos d) rad
  · by_cases hb : b ∈ closedBall (0 : Pos d) rad
    · have hab : (u - u')⁻¹ • (a - b) ∈ closedBall (0 : Pos d) (2 * rad / |u - u'|) := by
        rw [mem_closedBall_zero_iff] at ha hb ⊢
        have hp : 0 < |u - u'| := abs_pos.2 (sub_ne_zero.2 huu)
        rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ hp, mul_div_cancel₀ _ hp.ne']
        linarith [norm_sub_le a b]
      simp [Set.indicator_of_mem ha, Set.indicator_of_mem hb, Set.indicator_of_mem hab]
    · simp [Set.indicator_of_notMem hb]
  · simp [Set.indicator_of_notMem ha]

/-- Calm constants along the fibre of one label give a Lipschitz bound in that label. -/
theorem calm_lip_one {N : ℕ} {V : Type*} [NormedAddCommGroup V] (F : Config d N → V) (Z : Config d N)
    (j : Fin N) {A B : ℝ}
    (hcalm : ∀ p : Phase d, CalmX F (Function.update Z j p) j A ∧ CalmV F (Function.update Z j p) j B)
    (p p' : Phase d) :
    ‖F (Function.update Z j p') - F (Function.update Z j p)‖ ≤
      A * ‖p'.1 - p.1‖ + B * ‖p'.2 - p.2‖ := by
  set G : Set (Config d N) := range (Function.update Z j) with hG
  have hGu : ∀ Y ∈ G, ∀ q : Phase d, Function.update Y j q ∈ G := by
    rintro Y ⟨q₀, rfl⟩ q
    exact ⟨q, by rw [Function.update_idem]⟩
  have h := calm_step F G j hGu (by rintro Y ⟨q, rfl⟩; exact hcalm q) (Function.update Z j p)
    ⟨p, rfl⟩ p'
  rwa [Function.update_idem, Function.update_self] at h

/-- `‖q‖ ≤ σ⁻¹ max(‖q.1‖, σ ‖q.2‖)` for `0 < σ ≤ 1`. -/
theorem norm_le_inv_mul_max {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (q : Phase d) :
    ‖q‖ ≤ σ⁻¹ * max ‖q.1‖ (σ * ‖q.2‖) := by
  rw [Prod.norm_def]
  have h1 : 1 ≤ σ⁻¹ := one_le_inv₀ hσ0 |>.2 hσ1
  refine max_le ?_ ?_
  · have := le_max_left ‖q.1‖ (σ * ‖q.2‖)
    nlinarith [norm_nonneg q.1]
  · have := le_max_right ‖q.1‖ (σ * ‖q.2‖)
    calc ‖q.2‖ = σ⁻¹ * (σ * ‖q.2‖) := by field_simp
      _ ≤ σ⁻¹ * max ‖q.1‖ (σ * ‖q.2‖) := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hσ0.le)

/-- **The two-hit volume bound** for `Y(u) = X(u) + E(u) - c`, `Y(u') = X'(u') + E'(u') - c'`. -/
theorem twohit_core (d : ℕ) : ∃ Kc : ℝ, 0 < Kc ∧ ∀ {σ τ u u' Cr Cv a b : ℝ}, 0 < σ → σ ≤ 1 → 0 ≤ τ →
    τ ≤ σ → u ≠ u' → 0 ≤ Cr → 0 ≤ Cv → Cr * σ + a ≤ 1 / 8 → Cv * σ + b ≤ 1 / 8 →
    ∀ (X X' E E' : Phase d → Pos d) (c c' : Pos d),
    (∀ p p' : Phase d, ‖(X' p - p.1 + τ • p.2) - (X' p' - p'.1 + τ • p'.2)‖ ≤ Cr * σ ^ 2 * ‖p - p'‖) →
    (∀ p p' : Phase d, ‖(X p - X' p - (u - u') • p.2) - (X p' - X' p' - (u - u') • p'.2)‖ ≤
      Cv * σ * |u - u'| * ‖p - p'‖) →
    (∀ p p' : Phase d, ‖E' p - E' p'‖ ≤ a * max ‖(p - p').1‖ (σ * ‖(p - p').2‖)) →
    (∀ p p' : Phase d, ‖(E p - E' p) - (E p' - E' p')‖ ≤
      b * σ⁻¹ * |u - u'| * max ‖(p - p').1‖ (σ * ‖(p - p').2‖)) →
    ∀ rad : ℝ, 0 ≤ rad →
    ∫⁻ p, (closedBall (0 : Pos d) rad).indicator 1 (X p + E p - c) *
        (closedBall (0 : Pos d) rad).indicator 1 (X' p + E' p - c') ≤
      ENNReal.ofReal (Kc * rad ^ (2 * d) / |u - u'| ^ d) := by
  obtain ⟨A, hA, hvol⟩ := twohit_vol d
  refine ⟨A * 2 ^ d, by positivity, ?_⟩
  intro σ τ u u' Cr Cv a b hσ0 hσ1 hτ0 hτσ huu hCr hCv hs1 hs2 X X' E E' c c' hrow hdq hE' hEd rad hrad
  have hp : 0 < |u - u'| := abs_pos.2 (sub_ne_zero.2 huu)
  have hpne : |u - u'| ≠ 0 := hp.ne'
  have hσne : σ ≠ 0 := hσ0.ne'
  set A₁ : Phase d → Pos d := fun p => X' p + E' p - c' with hA₁
  set A₂ : Phase d → Pos d := fun p => (u - u')⁻¹ • ((X p + E p - c) - (X' p + E' p - c')) with hA₂
  have hτ : |τ| ≤ σ := by rw [abs_of_nonneg hτ0]; exact hτσ
  have h1 : ∀ p p' : Phase d, ‖(A₁ p' - A₁ p) - ((p' - p).1 - τ • (p' - p).2)‖ ≤
      1 / 8 * max ‖(p' - p).1‖ (σ * ‖(p' - p).2‖) := by
    intro p p'
    set m := max ‖(p' - p).1‖ (σ * ‖(p' - p).2‖) with hm
    have hm0 : 0 ≤ m := (norm_nonneg _).trans (le_max_left _ _)
    have e : (A₁ p' - A₁ p) - ((p' - p).1 - τ • (p' - p).2) =
        ((X' p' - p'.1 + τ • p'.2) - (X' p - p.1 + τ • p.2)) + (E' p' - E' p) := by
      simp only [hA₁, Prod.fst_sub, Prod.snd_sub, smul_sub]
      abel
    rw [e]
    have b1 := hrow p' p
    have b2 := hE' p' p
    have hn := norm_le_inv_mul_max hσ0 hσ1 (p' - p)
    rw [← hm] at b2 hn
    have b3 : Cr * σ ^ 2 * ‖p' - p‖ ≤ Cr * σ * m := by
      have := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ Cr * σ ^ 2)
      calc Cr * σ ^ 2 * ‖p' - p‖ ≤ Cr * σ ^ 2 * (σ⁻¹ * m) := this
        _ = Cr * σ * m := by field_simp
    calc ‖((X' p' - p'.1 + τ • p'.2) - (X' p - p.1 + τ • p.2)) + (E' p' - E' p)‖
        ≤ ‖(X' p' - p'.1 + τ • p'.2) - (X' p - p.1 + τ • p.2)‖ + ‖E' p' - E' p‖ := norm_add_le _ _
      _ ≤ Cr * σ * m + a * m := add_le_add (b1.trans b3) b2
      _ = (Cr * σ + a) * m := by ring
      _ ≤ 1 / 8 * m := mul_le_mul_of_nonneg_right hs1 hm0
  have h2 : ∀ p p' : Phase d, σ * ‖(A₂ p' - A₂ p) - (p' - p).2‖ ≤
      1 / 8 * max ‖(p' - p).1‖ (σ * ‖(p' - p).2‖) := by
    intro p p'
    set m := max ‖(p' - p).1‖ (σ * ‖(p' - p).2‖) with hm
    have hm0 : 0 ≤ m := (norm_nonneg _).trans (le_max_left _ _)
    have huu' : u - u' ≠ 0 := sub_ne_zero.2 huu
    have e : (A₂ p' - A₂ p) - (p' - p).2 = (u - u')⁻¹ •
        (((X p' - X' p' - (u - u') • p'.2) - (X p - X' p - (u - u') • p.2)) +
          ((E p' - E' p') - (E p - E' p))) := by
      simp only [hA₂, Prod.snd_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ huu', one_smul]
      abel
    rw [e, norm_smul, norm_inv, Real.norm_eq_abs]
    have b1 := hdq p' p
    have b2 := hEd p' p
    have hn := norm_le_inv_mul_max hσ0 hσ1 (p' - p)
    rw [← hm] at b2 hn
    have b3 : Cv * σ * |u - u'| * ‖p' - p‖ ≤ Cv * |u - u'| * m := by
      have := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ Cv * σ * |u - u'|)
      calc Cv * σ * |u - u'| * ‖p' - p‖ ≤ Cv * σ * |u - u'| * (σ⁻¹ * m) := this
        _ = Cv * |u - u'| * m := by field_simp
    have hsum := (norm_add_le _ _).trans (add_le_add (b1.trans b3) b2)
    have key : σ * (|u - u'|⁻¹ * (Cv * |u - u'| * m + b * σ⁻¹ * |u - u'| * m)) = (Cv * σ + b) * m := by
      field_simp
    calc σ * (|u - u'|⁻¹ * ‖((X p' - X' p' - (u - u') • p'.2) - (X p - X' p - (u - u') • p.2)) +
          ((E p' - E' p') - (E p - E' p))‖)
        ≤ σ * (|u - u'|⁻¹ * (Cv * |u - u'| * m + b * σ⁻¹ * |u - u'| * m)) := by
          gcongr
      _ = (Cv * σ + b) * m := key
      _ ≤ 1 / 8 * m := mul_le_mul_of_nonneg_right hs2 hm0
  have hv := hvol hσ0 hτ A₁ A₂ h1 h2 rad (2 * rad / |u - u'|) hrad (by positivity)
  calc ∫⁻ p, (closedBall (0 : Pos d) rad).indicator 1 (X p + E p - c) *
        (closedBall (0 : Pos d) rad).indicator 1 (X' p + E' p - c')
      ≤ ∫⁻ p, (closedBall (0 : Pos d) rad).indicator 1 (A₁ p) *
          (closedBall (0 : Pos d) (2 * rad / |u - u'|)).indicator 1 (A₂ p) :=
        lintegral_mono fun p => hits_le huu _ _
    _ ≤ ENNReal.ofReal (A * rad ^ d * (2 * rad / |u - u'|) ^ d) := hv
    _ = ENNReal.ofReal (A * 2 ^ d * rad ^ (2 * d) / |u - u'| ^ d) := by
      congr 1
      rw [div_pow, mul_pow, two_mul, pow_add]
      ring

/-- **The velocity kind**: the two-hit bound after the change `v ↦ v - ζ U` at fixed `x` (l.2041-2045). -/
theorem twohit_core_fibre (d : ℕ) : ∃ Kc : ℝ, 0 < Kc ∧ ∀ {σ τ u u' Cr Cv : ℝ}, 0 < σ → σ ≤ 1 → 0 ≤ τ →
    τ ≤ σ → u ≠ u' → 0 ≤ Cr → 0 ≤ Cv → Cr * σ ≤ 1 / 8 → Cv * σ ≤ 1 / 8 →
    ∀ (X X' U : Phase d → Pos d) (c c' : Pos d) (ζ : ℝ), Continuous X → Continuous X' → Continuous U →
    (∀ (x v v' : Pos d), ‖ζ • (U (x, v) - U (x, v'))‖ ≤ 1 / 2 * ‖v - v'‖) →
    (∀ p p' : Phase d, ‖(X' p - p.1 + τ • p.2) - (X' p' - p'.1 + τ • p'.2)‖ ≤ Cr * σ ^ 2 * ‖p - p'‖) →
    (∀ p p' : Phase d, ‖(X p - X' p - (u - u') • p.2) - (X p' - X' p' - (u - u') • p'.2)‖ ≤
      Cv * σ * |u - u'| * ‖p - p'‖) →
    ∀ rad : ℝ, 0 ≤ rad →
    ∫⁻ z : Phase d, (closedBall (0 : Pos d) rad).indicator 1 (X (z.1, z.2 - ζ • U z) - c) *
        (closedBall (0 : Pos d) rad).indicator 1 (X' (z.1, z.2 - ζ • U z) - c') ≤
      ENNReal.ofReal (Kc * rad ^ (2 * d) / |u - u'| ^ d) := by
  obtain ⟨K1, hK1, hcore⟩ := twohit_core d
  obtain ⟨Af, hAf, hfib⟩ := fibre_shift_lintegral d
  refine ⟨Af * K1, by positivity, ?_⟩
  intro σ τ u u' Cr Cv hσ0 hσ1 hτ0 hτσ huu hCr hCv hs1 hs2 X X' U c c' ζ hX hX' hU hUfib hrow hdq rad hrad
  set F : Phase d → ℝ≥0∞ := fun p => (closedBall (0 : Pos d) rad).indicator 1 (X p - c) *
    (closedBall (0 : Pos d) rad).indicator 1 (X' p - c') with hF
  have hFm : Measurable F :=
    ((measurable_one.indicator measurableSet_closedBall).comp (hX.sub continuous_const).measurable).mul
      ((measurable_one.indicator measurableSet_closedBall).comp (hX'.sub continuous_const).measurable)
  have h1 := hfib U ζ hU hUfib F hFm
  have h2 := hcore (a := 0) (b := 0) hσ0 hσ1 hτ0 hτσ huu hCr hCv (by linarith) (by linarith) X X'
    (fun _ => 0) (fun _ => 0) c c' hrow hdq (fun p p' => by simp) (fun p p' => by simp) rad hrad
  simp only [add_zero] at h2
  have hu0 : 0 ≤ K1 * rad ^ (2 * d) / |u - u'| ^ d := by positivity
  calc ∫⁻ z : Phase d, (closedBall (0 : Pos d) rad).indicator 1 (X (z.1, z.2 - ζ • U z) - c) *
        (closedBall (0 : Pos d) rad).indicator 1 (X' (z.1, z.2 - ζ • U z) - c')
      = ∫⁻ z : Phase d, F (z.1, z.2 - ζ • U z) := rfl
    _ ≤ ENNReal.ofReal Af * ∫⁻ z, F z := h1
    _ ≤ ENNReal.ofReal Af * ENNReal.ofReal (K1 * rad ^ (2 * d) / |u - u'| ^ d) := by gcongr
    _ = ENNReal.ofReal (Af * K1 * rad ^ (2 * d) / |u - u'| ^ d) := by
      rw [← ENNReal.ofReal_mul hAf.le]; congr 1; ring

end KineticRiesz.Impl.LaneC.PropGradientAux
