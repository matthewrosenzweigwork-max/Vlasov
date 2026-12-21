module

public import KineticRiesz.Impl.LaneC.PropGradientTreeAsm
public import KineticRiesz.Impl.LaneC.LemFieldderShiftCondVel

/-!
# S6 (sec:geometry#forest), one edge

- `lip_of_calm_sum`: calm constants with `∑ (H Lx + Lv) ≤ B` on every configuration that agrees with `Z`
  off the integrated labels give a Lipschitz bound `6 B` in the rescaled variables.
- `edge_bound`: for each of the three kinds, the perturbation of one edge is `(1/16) max(H, τ)`-Lipschitz in
  the rescaled variables, and of size at most `(2 C_U + 1) τ` when `τ > H`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Exponents
open scoped ENNReal NNReal

variable {d : ℕ}

theorem continuous_embedZ {N m : ℕ} (Z : Config d N) (child : Fin m → Fin N) :
    Continuous (embedZ Z child : (Fin m → Phase d) → Config d N) := by
  refine continuous_pi fun k => ?_
  unfold embedZ
  by_cases h : ∃ n, child n = k
  · simp only [dif_pos h]; exact continuous_apply _
  · simp only [dif_neg h]; exact continuous_const

theorem lip_of_calm_sum [NeZero d] {N m : ℕ} (F : Config d N → Pos d) (Z : Config d N)
    {child : Fin m → Fin N} (hinj : Function.Injective child) (hm : m ≤ 3) {H B : ℝ} (hH : 0 < H)
    (hcalm : ∀ Y : Config d N, (∀ k ∉ Finset.univ.image child, Y k = Z k) →
      ∃ Lx Lv : Fin N → ℝ, (∀ k, CalmX F Y k (Lx k)) ∧ (∀ k, CalmV F Y k (Lv k)) ∧
        ∑ k, (H * Lx k + Lv k) ≤ B)
    (z z' : Fin m → Phase d) :
    ‖F (embedZ Z child z) - F (embedZ Z child z')‖ ≤ 6 * B * ‖unscale H z - unscale H z'‖ := by
  set s := Finset.univ.image child with hs
  have hnn : ∀ (Y : Config d N) (Lx Lv : Fin N → ℝ), (∀ k, CalmX F Y k (Lx k)) →
      (∀ k, CalmV F Y k (Lv k)) → ∀ k, 0 ≤ Lx k ∧ 0 ≤ Lv k := by
    intro Y Lx Lv hx hv k
    exact ⟨LemFieldderAux.calm_nonneg' (fun x => norm_nonneg (F (updX Y k x) - F Y)) (hx k),
      LemFieldderAux.calm_nonneg' (fun v => norm_nonneg (F (updV Y k v) - F Y)) (hv k)⟩
  have hsum_nn : ∀ (Y : Config d N) (Lx Lv : Fin N → ℝ), (∀ k, CalmX F Y k (Lx k)) →
      (∀ k, CalmV F Y k (Lv k)) → ∀ k, 0 ≤ H * Lx k + Lv k := fun Y Lx Lv hx hv k =>
    add_nonneg (mul_nonneg hH.le (hnn Y Lx Lv hx hv k).1) (hnn Y Lx Lv hx hv k).2
  have hcalm' : ∀ Y : Config d N, (∀ k ∉ s, Y k = Z k) → ∀ c ∈ s,
      CalmX F Y c (B / H) ∧ CalmV F Y c B := by
    intro Y hY c _
    obtain ⟨Lx, Lv, hx, hv, hsB⟩ := hcalm Y hY
    have hle : H * Lx c + Lv c ≤ B :=
      le_trans (Finset.single_le_sum (f := fun k => H * Lx k + Lv k)
        (fun k _ => hsum_nn Y Lx Lv hx hv k) (Finset.mem_univ c)) hsB
    have h0 := hnn Y Lx Lv hx hv c
    refine ⟨calmX_mono (hx c) ?_, calmV_mono (hv c) (by nlinarith [mul_nonneg hH.le h0.1])⟩
    rw [le_div_iff₀ hH]; linarith
  have hB : 0 ≤ B := by
    obtain ⟨Lx, Lv, hx, hv, hsB⟩ := hcalm Z (fun _ _ => rfl)
    exact le_trans (Finset.sum_nonneg fun k _ => hsum_nn Z Lx Lv hx hv k) hsB
  have ht := calm_telescope F Z s hcalm' (embedZ Z child z') (embedZ Z child z)
    (embedZ_agree Z child z') (embedZ_agree Z child z)
  set Δ := ‖unscale H z - unscale H z'‖ with hΔ
  have hΔ0 : 0 ≤ Δ := norm_nonneg _
  have hterm : ∀ c ∈ s, B / H * ‖(embedZ Z child z c).1 - (embedZ Z child z' c).1‖ +
      B * ‖(embedZ Z child z c).2 - (embedZ Z child z' c).2‖ ≤ 2 * B * Δ := by
    intro c _
    obtain ⟨h1, h2⟩ := embedZ_le Z hinj hH z z' c
    have e1 := mul_le_mul_of_nonneg_left h1 (div_nonneg hB hH.le)
    have e2 : B / H * (H * Δ) = B * Δ := by field_simp
    have e3 := mul_le_mul_of_nonneg_left h2 hB
    linarith
  have hcard : (s.card : ℝ) ≤ 3 := by
    have : s.card ≤ 3 := Finset.card_image_le.trans (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
    exact_mod_cast this
  calc ‖F (embedZ Z child z) - F (embedZ Z child z')‖
      ≤ ∑ c ∈ s, (B / H * ‖(embedZ Z child z c).1 - (embedZ Z child z' c).1‖ +
          B * ‖(embedZ Z child z c).2 - (embedZ Z child z' c).2‖) := ht
    _ ≤ ∑ c ∈ s, 2 * B * Δ := Finset.sum_le_sum hterm
    _ = (s.card : ℝ) * (2 * B * Δ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * (2 * B * Δ) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 6 * B * Δ := by ring

theorem row_conv {X : Phase d → Pos d} {u t Cr : ℝ}
    (h : ∀ z z' : Phase d, ‖(X z - z.1 - (u - t) • z.2) - (X z' - z'.1 - (u - t) • z'.2)‖ ≤
      Cr * (u - t) ^ 2 * ‖z - z'‖) :
    ∀ z z' : Phase d, ‖(X z - z.1 + (t - u) • z.2) - (X z' - z'.1 + (t - u) • z'.2)‖ ≤
      Cr * (t - u) ^ 2 * ‖z - z'‖ := by
  intro z z'
  have e : ∀ q : Phase d, X q - q.1 + (t - u) • q.2 = X q - q.1 - (u - t) • q.2 := by
    intro q; rw [show t - u = -(u - t) by ring, neg_smul, ← sub_eq_add_neg]
  rw [e, e, show (t - u) ^ 2 = (u - t) ^ 2 by ring]; exact h z z'

theorem row_conv0 {X : Phase d → Pos d} {u t Cr : ℝ} (z : Phase d)
    (h : ‖X z - z.1 - (u - t) • z.2‖ ≤ Cr * (u - t) ^ 2) :
    ‖X z - z.1 + (t - u) • z.2‖ ≤ Cr * (t - u) ^ 2 := by
  rw [show t - u = -(u - t) by ring, neg_smul, ← sub_eq_add_neg, neg_sq]; exact h

theorem crle {Cr x : ℝ} (hCr : 0 ≤ Cr) (hx0 : 0 ≤ x) (hx : x ≤ 1 / (1024 * (Cr + 1))) :
    Cr * x ≤ 1 / 1024 := by
  rw [le_div_iff₀ (by positivity)] at hx
  nlinarith

theorem edge_bound (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ) (f : ℝ → Phase d → ℝ)
    {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N m : ℕ}
    (src : Finset (Fin N)) (Z : Config d N) {child : Fin m → Fin N} (hinj : Function.Injective child)
    {t u Cr η CU CE : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (htu : u ≤ t) (hCr : 0 ≤ Cr)
    (hCrH : Cr * H ≤ 1 / 1024) (hCrτ : Cr * (t - u) ≤ 1 / 1024) (hCU : 0 ≤ CU)
    (hCUη : CU * η ≤ 1 / 1024) (hCEη : CE * η ≤ 1 / 1024) (hη : 0 ≤ η) (hCE : 0 ≤ CE)
    (hrow : ∀ z z' : Phase d, ‖((flowAt Zf u t z).1 - z.1 + (t - u) • z.2) -
      ((flowAt Zf u t z').1 - z'.1 + (t - u) • z'.2)‖ ≤ Cr * (t - u) ^ 2 * ‖z - z'‖)
    (hrow0 : ∀ z : Phase d, ‖(flowAt Zf u t z).1 - z.1 + (t - u) • z.2‖ ≤ Cr * (t - u) ^ 2)
    (kind : HitKind) (l p : Fin N)
    (h0 : kind = Sum.inl () → t - u ≤ H)
    (h1 : ∀ ζ : ℝ, kind = Sum.inr (Sum.inl ζ) → ζ ∈ Icc (0 : ℝ) 1 ∧
      (∀ (i j : Fin N) (z z' : Fin m → Phase d),
        ‖Ushift K χ r₀ M δ H α f Zf src (embedZ Z child z) i j t -
          Ushift K χ r₀ M δ H α f Zf src (embedZ Z child z') i j t‖ ≤
          6 * (CU * η) * ‖unscale H z - unscale H z'‖) ∧
      ∀ (i j : Fin N) (z : Fin m → Phase d),
        ‖Ushift K χ r₀ M δ H α f Zf src (embedZ Z child z) i j t‖ ≤ CU)
    (h2 : kind = Sum.inr (Sum.inr ()) → t - u ≤ H ∧
      ∀ (i j : Fin N) (z z' : Fin m → Phase d),
        ‖Eshift K χ r₀ M δ H α f Zf src (embedZ Z child z) i j t u -
          Eshift K χ r₀ M δ H α f Zf src (embedZ Z child z') i j t u‖ ≤
          6 * (2 * (CE * η) * H) * ‖unscale H z - unscale H z'‖) :
    (∀ z z' : Fin m → Phase d,
      ‖(hitDiff K χ r₀ M δ H α f Zf src kind (embedZ Z child z) l p t u -
          (((embedZ Z child z l).1 - (embedZ Z child z p).1) -
            (t - u) • ((embedZ Z child z l).2 - (embedZ Z child z p).2))) -
        (hitDiff K χ r₀ M δ H α f Zf src kind (embedZ Z child z') l p t u -
          (((embedZ Z child z' l).1 - (embedZ Z child z' p).1) -
            (t - u) • ((embedZ Z child z' l).2 - (embedZ Z child z' p).2)))‖ ≤
        1 / 16 * max H (t - u) * ‖unscale H z - unscale H z'‖) ∧
    (H < t - u → ∀ z : Fin m → Phase d,
      ‖hitDiff K χ r₀ M δ H α f Zf src kind (embedZ Z child z) l p t u -
          (((embedZ Z child z l).1 - (embedZ Z child z p).1) -
            (t - u) • ((embedZ Z child z l).2 - (embedZ Z child z p).2))‖ ≤ (2 * CU + 1) * (t - u)) := by
  have hτ : 0 ≤ t - u := by linarith
  -- the common Lipschitz step
  have key : ∀ εa εb : ℝ, 0 ≤ εa →
      (∀ z z' : Fin m → Phase d, ‖shiftA K χ r₀ M δ H α f Zf src kind (embedZ Z child z) l p t -
        shiftA K χ r₀ M δ H α f Zf src kind (embedZ Z child z') l p t‖ ≤ εa * ‖unscale H z - unscale H z'‖) →
      (∀ z z' : Fin m → Phase d, ‖shiftA K χ r₀ M δ H α f Zf src kind (embedZ Z child z) p l t -
        shiftA K χ r₀ M δ H α f Zf src kind (embedZ Z child z') p l t‖ ≤ εa * ‖unscale H z - unscale H z'‖) →
      (∀ z z' : Fin m → Phase d, ‖shiftB K χ r₀ M δ H α f Zf src kind (embedZ Z child z) l p t u -
        shiftB K χ r₀ M δ H α f Zf src kind (embedZ Z child z') l p t u‖ ≤
          εb * ‖unscale H z - unscale H z'‖) →
      (∀ z z' : Fin m → Phase d, ‖shiftB K χ r₀ M δ H α f Zf src kind (embedZ Z child z) p l t u -
        shiftB K χ r₀ M δ H α f Zf src kind (embedZ Z child z') p l t u‖ ≤
          εb * ‖unscale H z - unscale H z'‖) →
      2 * (t - u) * εa + 2 * Cr * (t - u) ^ 2 * (H + 1 + εa) + 2 * εb ≤ 1 / 16 * max H (t - u) →
      ∀ z z' : Fin m → Phase d,
      ‖(hitDiff K χ r₀ M δ H α f Zf src kind (embedZ Z child z) l p t u -
          (((embedZ Z child z l).1 - (embedZ Z child z p).1) -
            (t - u) • ((embedZ Z child z l).2 - (embedZ Z child z p).2))) -
        (hitDiff K χ r₀ M δ H α f Zf src kind (embedZ Z child z') l p t u -
          (((embedZ Z child z' l).1 - (embedZ Z child z' p).1) -
            (t - u) • ((embedZ Z child z' l).2 - (embedZ Z child z' p).2)))‖ ≤
        1 / 16 * max H (t - u) * ‖unscale H z - unscale H z'‖ := by
    intro εa εb hεa haL haP hbL hbP hnum z z'
    rw [hitDiff_form, hitDiff_form]
    have hE := edge_lip (X := fun q => (flowAt Zf u t q).1) Z hinj hH0 hτ hCr hεa hrow l p
      (fun Y => shiftA K χ r₀ M δ H α f Zf src kind Y l p t)
      (fun Y => shiftA K χ r₀ M δ H α f Zf src kind Y p l t)
      (fun Y => shiftB K χ r₀ M δ H α f Zf src kind Y l p t u)
      (fun Y => shiftB K χ r₀ M δ H α f Zf src kind Y p l t u) haL haP hbL hbP z z'
    try dsimp only at hE
    exact hE.trans (mul_le_mul_of_nonneg_right hnum (norm_nonneg _))
  have keyabs : (∀ z : Fin m → Phase d,
        ‖shiftA K χ r₀ M δ H α f Zf src kind (embedZ Z child z) l p t‖ +
          ‖shiftA K χ r₀ M δ H α f Zf src kind (embedZ Z child z) p l t‖ ≤ 2 * CU) →
      (∀ z : Fin m → Phase d, shiftB K χ r₀ M δ H α f Zf src kind (embedZ Z child z) l p t u = 0 ∧
          shiftB K χ r₀ M δ H α f Zf src kind (embedZ Z child z) p l t u = 0) →
      ∀ z : Fin m → Phase d,
      ‖hitDiff K χ r₀ M δ H α f Zf src kind (embedZ Z child z) l p t u -
          (((embedZ Z child z l).1 - (embedZ Z child z p).1) -
            (t - u) • ((embedZ Z child z l).2 - (embedZ Z child z p).2))‖ ≤ (2 * CU + 1) * (t - u) := by
    intro ha hb z
    rw [hitDiff_form]
    have hA := pert_abs (X := fun q => (flowAt Zf u t q).1) hτ hrow0 (embedZ Z child z l)
      (embedZ Z child z p) (shiftA K χ r₀ M δ H α f Zf src kind (embedZ Z child z) l p t)
      (shiftA K χ r₀ M δ H α f Zf src kind (embedZ Z child z) p l t)
      (shiftB K χ r₀ M δ H α f Zf src kind (embedZ Z child z) l p t u)
      (shiftB K χ r₀ M δ H α f Zf src kind (embedZ Z child z) p l t u)
    try dsimp only at hA
    refine hA.trans ?_
    rw [(hb z).1, (hb z).2, norm_zero, add_zero, add_zero]
    have a1 := mul_le_mul_of_nonneg_left (ha z) hτ
    have a2 : Cr * (t - u) ^ 2 ≤ (t - u) / 1024 := by
      have := mul_le_mul_of_nonneg_right hCrτ hτ
      nlinarith
    nlinarith
  have hsqH : t - u ≤ H → Cr * (t - u) ^ 2 * (H + 1) ≤ H / 1024 * 2 := by
    intro hle
    have b1 : Cr * (t - u) ^ 2 ≤ H / 1024 := by
      calc Cr * (t - u) ^ 2 ≤ Cr * H ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ hle 2) hCr
        _ = (Cr * H) * H := by ring
        _ ≤ 1 / 1024 * H := mul_le_mul_of_nonneg_right hCrH hH0.le
        _ = H / 1024 := by ring
    exact mul_le_mul b1 (by linarith) (by positivity) (by positivity)
  rcases kind with ⟨⟩ | ζ | ⟨⟩
  · -- unshifted
    have hle := h0 rfl
    have hmax : max H (t - u) = H := max_eq_left hle
    refine ⟨key 0 0 le_rfl (fun z z' => by simp [shiftA]) (fun z z' => by simp [shiftA])
      (fun z z' => by simp [shiftB]) (fun z z' => by simp [shiftB]) ?_, fun hlt => absurd hle (not_le.2 hlt)⟩
    rw [hmax]
    have := hsqH hle
    nlinarith
  · -- velocity shift
    obtain ⟨hζ, hUl, hUa⟩ := h1 ζ rfl
    have hlipA : ∀ i j : Fin N, ∀ z z' : Fin m → Phase d,
        ‖shiftA K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inl ζ)) (embedZ Z child z) i j t -
          shiftA K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inl ζ)) (embedZ Z child z') i j t‖ ≤
          6 * (CU * η) * ‖unscale H z - unscale H z'‖ := by
      intro i j z z'
      simp only [shiftA]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hζ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hζ.2).trans (hUl i j z z')
    have hεa : 0 ≤ 6 * (CU * η) := by positivity
    refine ⟨key (6 * (CU * η)) 0 hεa (hlipA l p) (hlipA p l) (fun z z' => by simp [shiftB])
      (fun z z' => by simp [shiftB]) ?_, fun _ => keyabs ?_ (fun z => by simp [shiftB])⟩
    · have hmax : t - u ≤ max H (t - u) := le_max_right _ _
      have a1 : CU * η * (t - u) ≤ (t - u) / 1024 := by nlinarith
      have a2 : Cr * (t - u) ^ 2 ≤ (t - u) / 1024 := by
        have := mul_le_mul_of_nonneg_right hCrτ hτ
        nlinarith
      have a3 : Cr * (t - u) ^ 2 * (H + 1 + 6 * (CU * η)) ≤ (t - u) / 1024 * 3 :=
        mul_le_mul a2 (by linarith) (by positivity) (by positivity)
      nlinarith
    · intro z
      have hn : ∀ i j, ‖shiftA K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inl ζ)) (embedZ Z child z) i j t‖ ≤ CU := by
        intro i j
        simp only [shiftA]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hζ.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hζ.2).trans (hUa i j z)
      linarith [hn l p, hn p l]
  · -- position shift
    obtain ⟨hle, hEl⟩ := h2 rfl
    have hmax : max H (t - u) = H := max_eq_left hle
    have hlipB : ∀ i j : Fin N, ∀ z z' : Fin m → Phase d,
        ‖shiftB K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) (embedZ Z child z) i j t u -
          shiftB K χ r₀ M δ H α f Zf src (Sum.inr (Sum.inr ())) (embedZ Z child z') i j t u‖ ≤
          6 * (2 * (CE * η) * H) * ‖unscale H z - unscale H z'‖ := by
      intro i j z z'
      simp only [shiftB]
      exact hEl i j z z'
    refine ⟨key 0 (6 * (2 * (CE * η) * H)) le_rfl (fun z z' => by simp [shiftA])
      (fun z z' => by simp [shiftA]) (hlipB l p) (hlipB p l) ?_,
      fun hlt => absurd hle (not_le.2 hlt)⟩
    rw [hmax]
    have := hsqH hle
    have a1 : CE * η * H ≤ H / 1024 := by nlinarith
    nlinarith

end KineticRiesz.Impl.LaneC.PropGradientAux
