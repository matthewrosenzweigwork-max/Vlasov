import Mathlib
import TerminalFieldCoulomb.Glassey.Classical.GoodSet

/-!
# The window estimate along a characteristic ((4.36)–(4.50))

supporting estimate `g_good_bad_ugly`. Setting: `E` is a `C¹` spatial field, `F(τ, z) = f₀((X,V)(0, τ, z))`
transports a datum `0 ≤ f₀ ≤ M₀`, and on a horizon `[0, t₀]` the following FROZEN bounds hold
(`FrozenBounds`): `E = (4π)⁻¹ K * ρ_F`, support radius `Rs`, velocity support `≤ Q`, field
`‖E‖ ≤ K`, kinetic energy and `‖ρ‖_{5/3}^{5/3}` both `≤ Ek`.

`window_estimate`: for a window `[a, s] ⊆ [0, t₀]` with `(s - a) K ≤ P/8` and any characteristic
through a support point at time `s`,
`|Û(s) - Û(a)| ≤ (s-a) C₀ (2 M₀ |B_{2P}|)^{4/9} Ek^{1/3}
   + (4π)⁻¹ ((s-a) 32 π² M₀ R ln(4Q/P) + 8π Ek / (3R))`,
i.e. (4.50) with Glassey's three terms (good (4.39), bad (4.40), ugly (4.49)). The constant `C₀`
is that of (4.22), consumed as the hypothesis `hFB` in exactly the shape of
`Analytic.field_bound_general`.

Deviations (strength-preserving): the window condition `Δ c₁ Q^{4/3} ≤ P/4` is taken with `P/8`
(it is applied with the windows `(8 c₁)⁻¹ Q*^{-32/33}`); the Taylor/minimiser argument
(4.41)–(4.45) is replaced by a monotone-projection argument (`exists_lower_bound_of_deriv`); the
good part is bounded by splitting the field (see `GoodSet.lean`).
-/

namespace TerminalFieldCoulomb.Glassey

open Set Filter Topology Metric MeasureTheory Function Real
open scoped ENNReal NNReal

variable {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}

/-- Frozen bounds on a horizon `[0, t₀]` for the transport of `f₀` along the flow of `E`. -/
structure FrozenBounds (hE : IsC1SpaceField E DE) (f₀ : Phase → ℝ) (t₀ M₀ Rs Q K Ek : ℝ) :
    Prop where
  nonneg : ∀ z, 0 ≤ f₀ z
  bound : ∀ z, f₀ z ≤ M₀
  cont : Continuous f₀
  eq : ∀ τ ∈ Icc 0 t₀, ∀ x,
    E τ x = (1 / (4 * Real.pi)) • coulombField (fun t z => f₀ (hE.isC1Field.lip.flow t z 0)) τ x
  supp : ∀ τ ∈ Icc 0 t₀, ∀ z, f₀ (hE.isC1Field.lip.flow τ z 0) ≠ 0 → ‖z‖ ≤ Rs
  vel : ∀ τ ∈ Icc 0 t₀, ∀ z, f₀ (hE.isC1Field.lip.flow τ z 0) ≠ 0 → ‖z.vel‖ ≤ Q
  field : ∀ τ ∈ Icc 0 t₀, ∀ x, ‖E τ x‖ ≤ K
  kin : ∀ τ ∈ Icc 0 t₀, ∫ z, ‖z.vel‖ ^ 2 * f₀ (hE.isC1Field.lip.flow τ z 0) ≤ Ek
  lp : ∀ τ ∈ Icc 0 t₀,
    ∫ y, |spatialDensity (fun t z => f₀ (hE.isC1Field.lip.flow t z 0)) τ y| ^ (5 / 3 : ℝ) ≤ Ek

theorem hasDerivAt_flow_vel (hE : IsC1SpaceField E DE) (τ₀ : ℝ) (z : Phase) (q : ℝ) :
    HasDerivAt (fun q => (hE.isC1Field.lip.flow τ₀ z q).vel)
      (E q (hE.isC1Field.lip.flow τ₀ z q).pos) q :=
  velL.hasFDerivAt.comp_hasDerivAt q (hE.isC1Field.lip.hasDerivAt_flow τ₀ z q)

theorem hasDerivAt_flow_pos (hE : IsC1SpaceField E DE) (τ₀ : ℝ) (z : Phase) (q : ℝ) :
    HasDerivAt (fun q => (hE.isC1Field.lip.flow τ₀ z q).pos)
      (hE.isC1Field.lip.flow τ₀ z q).vel q :=
  posL.hasFDerivAt.comp_hasDerivAt q (hE.isC1Field.lip.hasDerivAt_flow τ₀ z q)

/-- Velocity variation along any characteristic under a field bound ((4.36), Preliminary 1). -/
theorem vel_flow_sub_le (hE : IsC1SpaceField E DE) {t₀ K : ℝ}
    (hK : ∀ τ ∈ Icc 0 t₀, ∀ x, ‖E τ x‖ ≤ K) (τ₀ : ℝ) (z : Phase) {r r' : ℝ}
    (hr' : 0 ≤ r') (hrr : r' ≤ r) (hr : r ≤ t₀) :
    ‖(hE.isC1Field.lip.flow τ₀ z r).vel - (hE.isC1Field.lip.flow τ₀ z r').vel‖ ≤ K * (r - r') :=
  norm_image_sub_le_of_norm_deriv_le_segment'
    (fun q _ => (hasDerivAt_flow_vel hE τ₀ z q).hasDerivWithinAt)
    (fun q hq => hK q ⟨hr'.trans hq.1, hq.2.le.trans hr⟩ _) r ⟨hrr, le_rfl⟩

/-! ### The bad set -/

/-- Majorant for the bad set, centred at `c` (`c = 0` or `c = Û(s)`). -/
noncomputable def badTerm (M₀ P Q R : ℝ) (x c : Space) (ζ : Phase) : ℝ≥0∞ :=
  if P / 2 ≤ ‖ζ.vel - c‖ ∧ ‖ζ.vel - c‖ ≤ 2 * Q ∧ dist ζ.pos x < 2 * R * (‖ζ.vel - c‖ ^ 3)⁻¹ then
    ENNReal.ofReal M₀ * ENNReal.ofReal (invSq (x - ζ.pos)) else 0

theorem measurable_badTerm (M₀ P Q R : ℝ) (x c : Space) : Measurable (badTerm M₀ P Q R x c) := by
  have hm1 : Measurable fun ζ : Phase => ‖ζ.vel - c‖ :=
    (continuous_vel.sub continuous_const).norm.measurable
  have hm2 : Measurable fun ζ : Phase => dist ζ.pos x :=
    (continuous_pos.dist continuous_const).measurable
  refine Measurable.ite ?_ (measurable_const.mul (ENNReal.measurable_ofReal.comp
    (measurable_invSq.comp (measurable_const.sub continuous_pos.measurable)))) measurable_const
  simp only [Set.ofPred_and]
  exact (measurableSet_le measurable_const hm1).inter ((measurableSet_le hm1 measurable_const).inter
    (measurableSet_lt hm2 (measurable_const.mul ((hm1.pow_const 3).inv))))

/-- `∫ badTerm = 32 π² M₀ R ln(4Q/P)` ((4.40)). -/
theorem lintegral_badTerm {M₀ P Q R : ℝ} (hM₀ : 0 ≤ M₀) (hP : 0 < P) (hPQ : P ≤ Q) (hR : 0 ≤ R)
    (x c : Space) :
    ∫⁻ ζ, badTerm M₀ P Q R x c ζ =
      ENNReal.ofReal (32 * π ^ 2 * M₀ * R * log (4 * Q / P)) := by
  set g : Space → ℝ≥0∞ := fun w =>
    if P / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * Q then ENNReal.ofReal ((‖w‖ ^ 3)⁻¹) else 0 with hgdef
  have hinner : ∀ w, ∫⁻ y, badTerm M₀ P Q R x c (phase y w) =
      ENNReal.ofReal M₀ * ENNReal.ofReal (8 * π * R) * g (w - c) := by
    intro w
    by_cases hA : P / 2 ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ 2 * Q
    · have e : (fun y => badTerm M₀ P Q R x c (phase y w)) = fun y => ENNReal.ofReal M₀ *
          (ball x (2 * R * (‖w - c‖ ^ 3)⁻¹)).indicator
            (fun y => ENNReal.ofReal (invSq (x - y))) y := by
        funext y
        simp only [badTerm, vel_phase, pos_phase, hA, true_and, indicator, mem_ball]
        split_ifs <;> simp
      rw [e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_ball_invSq, hgdef]
      simp only [hA, and_self, ite_true]
      rw [← ENNReal.ofReal_mul hM₀, ← ENNReal.ofReal_mul hM₀, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    · have e : (fun y => badTerm M₀ P Q R x c (phase y w)) = fun _ => 0 := by
        funext y
        simp only [badTerm]
        split_ifs with h
        · exact absurd ⟨h.1, h.2.1⟩ hA
        · rfl
      rw [e, lintegral_zero, hgdef]
      simp only [hA, ite_false, mul_zero]
  rw [lintegral_phase' (measurable_badTerm M₀ P Q R x c)]
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  have h2 := lintegral_sub_right_eq_self (μ := (volume : Measure Space)) g c
  rw [h2, hgdef, lintegral_annulus_inv_cube (by positivity) (by linarith),
    ← ENNReal.ofReal_mul hM₀, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show 2 * Q / (P / 2) = 4 * Q / P by field_simp; ring]
  ring

/-! ### The ugly set -/

theorem inv_mul_max_le {p q R : ℝ} (hp : 0 < p) (hq : 0 < q) (hR : 0 < R) :
    (q * max (R * (p ^ 3)⁻¹) (R * (q ^ 3)⁻¹))⁻¹ ≤ p ^ 2 / R := by
  have hpos : 0 < q * max (R * (p ^ 3)⁻¹) (R * (q ^ 3)⁻¹) :=
    mul_pos hq (lt_max_of_lt_left (by positivity))
  rw [inv_le_comm₀ hpos (by positivity), inv_div]
  rcases le_total p q with h | h
  · calc R / p ^ 2 = p * (R * (p ^ 3)⁻¹) := by field_simp
      _ ≤ q * (R * (p ^ 3)⁻¹) := by gcongr
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · calc R / p ^ 2 ≤ R / q ^ 2 := by gcongr
      _ = q * (R * (q ^ 3)⁻¹) := by field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **Ugly set, time integral first** ((4.41)–(4.49) for one `z`). -/
theorem ugly_time_le (hE : IsC1SpaceField E DE) {t₀ K : ℝ}
    (hK : ∀ τ ∈ Icc 0 t₀, ∀ x, ‖E τ x‖ ≤ K) {P R a s : ℝ} (hP : 0 < P) (hR : 0 < R)
    (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ t₀) (haK : (s - a) * K ≤ P / 8) (zh z : Phase)
    (hz1 : P ≤ ‖z.vel‖) (hz2 : P ≤ ‖z.vel - zh.vel‖) :
    ∫⁻ r in Icc a s, ENNReal.ofReal (min (invSq ((hE.isC1Field.lip.flow s zh r).pos -
        (hE.isC1Field.lip.flow s z r).pos))
      ((max (R * (‖z.vel‖ ^ 3)⁻¹) (R * (‖z.vel - zh.vel‖ ^ 3)⁻¹) ^ 2)⁻¹)) ≤
      ENNReal.ofReal (8 * π * ‖z.vel‖ ^ 2 / (3 * R)) := by
  set b := hE.isC1Field.lip
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, ha.trans (has.trans hs)⟩ 0)
  set d := zh.vel - z.vel with hd
  have hdn : ‖d‖ = ‖z.vel - zh.vel‖ := norm_sub_rev _ _
  have hd0 : d ≠ 0 := fun h => by
    rw [h, norm_zero] at hdn; linarith
  set L := max (R * (‖z.vel‖ ^ 3)⁻¹) (R * (‖z.vel - zh.vel‖ ^ 3)⁻¹) with hL
  have hv0 : 0 < ‖z.vel‖ := by linarith
  have hL0 : 0 < L := lt_max_of_lt_left (by positivity)
  have hZ : ∀ r, HasDerivAt (fun r => (b.flow s zh r).pos - (b.flow s z r).pos)
      ((b.flow s zh r).vel - (b.flow s z r).vel) r := fun r =>
    (hasDerivAt_flow_pos hE s zh r).sub (hasDerivAt_flow_pos hE s z r)
  have hZd : ∀ r ∈ Icc a s, ‖((b.flow s zh r).vel - (b.flow s z r).vel) - d‖ ≤ ‖d‖ / 4 := by
    intro r hr
    have h1 := vel_flow_sub_le hE hK s zh (ha.trans hr.1) hr.2 hs
    have h2 := vel_flow_sub_le hE hK s z (ha.trans hr.1) hr.2 hs
    rw [b.flow_self] at h1 h2
    have e : ((b.flow s zh r).vel - (b.flow s z r).vel) - d =
        -(zh.vel - (b.flow s zh r).vel) + (z.vel - (b.flow s z r).vel) := by rw [hd]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    have h3 : K * (s - r) ≤ K * (s - a) := by gcongr; exact hr.1
    rw [hdn]; nlinarith
  refine (lintegral_min_invSq_le has hd0 hZ hZd hL0).trans (ENNReal.ofReal_le_ofReal ?_)
  have := inv_mul_max_le (lt_of_lt_of_le hP hz1) (lt_of_lt_of_le hP hz2) hR
  rw [hdn]
  calc 8 * π / (3 * ‖z.vel - zh.vel‖ * L) = 8 * π / 3 * (‖z.vel - zh.vel‖ * L)⁻¹ := by
        field_simp
    _ ≤ 8 * π / 3 * (‖z.vel‖ ^ 2 / R) := by gcongr
    _ = 8 * π * ‖z.vel‖ ^ 2 / (3 * R) := by field_simp


theorem inv_cube_le_two_mul {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h : q ≤ 9 / 8 * p) :
    (p ^ 3)⁻¹ ≤ 2 * (q ^ 3)⁻¹ := by
  have h3 : q ^ 3 ≤ (9 / 8 * p) ^ 3 := pow_le_pow_left₀ hq.le h 3
  calc (p ^ 3)⁻¹ ≤ (q ^ 3 / 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith [pow_pos hp 3])
    _ = 2 * (q ^ 3)⁻¹ := by field_simp

/-! ### The window estimate -/

section Window

variable (hE : IsC1SpaceField E DE) {f₀ : Phase → ℝ} {t₀ M₀ Rs Q K Ek : ℝ}

/-- The "not good" indicator in the time-`s` variables. -/
noncomputable def notGood (P : ℝ) (wh : Space) (z : Phase) : ℝ :=
  if ‖z.vel‖ < P ∨ ‖z.vel - wh‖ < P then 0 else 1

/-- The ugly radius `max(R|v|⁻³, R|v - Û|⁻³)`. -/
noncomputable def uglyRad (R : ℝ) (wh : Space) (z : Phase) : ℝ :=
  max (R * (‖z.vel‖ ^ 3)⁻¹) (R * (‖z.vel - wh‖ ^ 3)⁻¹)

/-- The ugly integrand, in the time-`s` variables `z` and the time `r`. -/
noncomputable def uglyTerm (P R s : ℝ) (zh : Phase) (r : ℝ) (z : Phase) : ℝ≥0∞ :=
  ENNReal.ofReal (f₀ (hE.isC1Field.lip.flow s z 0) * notGood P zh.vel z) *
    ENNReal.ofReal (min (invSq ((hE.isC1Field.lip.flow s zh r).pos -
      (hE.isC1Field.lip.flow s z r).pos)) ((uglyRad R zh.vel z ^ 2)⁻¹))

theorem measurable_notGood (P : ℝ) (wh : Space) : Measurable (notGood P wh) := by
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_lt continuous_vel.norm.measurable measurable_const).union
    (measurableSet_lt (continuous_vel.sub continuous_const).norm.measurable measurable_const)

theorem measurable_uglyRad (R : ℝ) (wh : Space) : Measurable (uglyRad R wh) :=
  (measurable_const.mul (continuous_vel.norm.measurable.pow_const 3).inv).max
    (measurable_const.mul ((continuous_vel.sub continuous_const).norm.measurable.pow_const 3).inv)

theorem measurable_uglyTerm (hf : Continuous f₀) (P R s : ℝ) (zh : Phase) :
    Measurable fun p : ℝ × Phase => uglyTerm hE (f₀ := f₀) P R s zh p.1 p.2 := by
  set b := hE.isC1Field.lip
  have h1 : Measurable fun p : ℝ × Phase => f₀ (b.flow s p.2 0) * notGood P zh.vel p.2 :=
    ((hf.comp (b.continuous_flow_apply s 0)).measurable.comp measurable_snd).mul
      ((measurable_notGood P zh.vel).comp measurable_snd)
  have h2 : Continuous fun p : ℝ × Phase => (b.flow s zh p.1).pos - (b.flow s p.2 p.1).pos :=
    (continuous_pos.comp ((b.continuous_flow s zh).comp continuous_fst)).sub
      (continuous_pos.comp ((b.continuous_flow_uncurry s).comp
        (continuous_snd.prodMk continuous_fst)))
  have h3 : Measurable fun p : ℝ × Phase => (uglyRad R zh.vel p.2 ^ 2)⁻¹ :=
    (((measurable_uglyRad R zh.vel).comp measurable_snd).pow_const 2).inv
  exact (ENNReal.measurable_ofReal.comp h1).mul
    (ENNReal.measurable_ofReal.comp ((measurable_invSq.comp h2.measurable).min h3))

/-- Pointwise bad/ugly majorant ((4.40)–(4.49)). -/
theorem nonGood_le (hW : FrozenBounds hE f₀ t₀ M₀ Rs Q K Ek) {P R a s r : ℝ} (hP : 0 < P)
    (hR : 0 < R)
    (ha : 0 ≤ a) (hr : r ∈ Icc a s) (hs : s ≤ t₀) (haK : (s - a) * K ≤ P / 8)
    {zh : Phase} (hzh : f₀ (hE.isC1Field.lip.flow s zh 0) ≠ 0) (ζ : Phase) :
    ENNReal.ofReal ({ζ : Phase | ‖(hE.isC1Field.lip.flow r ζ s).vel‖ < P ∨
        ‖(hE.isC1Field.lip.flow r ζ s).vel - zh.vel‖ < P}ᶜ.indicator
          (fun ζ => f₀ (hE.isC1Field.lip.flow r ζ 0)) ζ) *
      ENNReal.ofReal (invSq ((hE.isC1Field.lip.flow s zh r).pos - ζ.pos)) ≤
    (badTerm M₀ P Q R (hE.isC1Field.lip.flow s zh r).pos 0 ζ +
      badTerm M₀ P Q R (hE.isC1Field.lip.flow s zh r).pos zh.vel ζ) +
      uglyTerm hE (f₀ := f₀) P R s zh r (hE.isC1Field.lip.flow r ζ s) := by
  set b := hE.isC1Field.lip
  set x := (b.flow s zh r).pos
  set z := b.flow r ζ s with hzdef
  set v := z.vel
  set wh := zh.vel
  have hr0 : 0 ≤ r := ha.trans hr.1
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hW.field 0 ⟨le_rfl, hr0.trans (hr.2.trans hs)⟩ 0)
  by_cases hmem : ζ ∈ {ζ : Phase | ‖(b.flow r ζ s).vel‖ < P ∨ ‖(b.flow r ζ s).vel - wh‖ < P}
  · rw [indicator_of_notMem (Set.notMem_compl_iff.2 hmem), ENNReal.ofReal_zero, zero_mul]
    exact zero_le'
  rw [indicator_of_mem hmem]
  simp only [Set.mem_ofPred_eq, not_or, not_lt] at hmem
  obtain ⟨hv1, hv2⟩ := hmem
  by_cases hF : f₀ (b.flow r ζ 0) = 0
  · rw [hF, ENNReal.ofReal_zero, zero_mul]; exact zero_le'
  have hwQ : ‖ζ.vel‖ ≤ Q := hW.vel r ⟨hr0, hr.2.trans hs⟩ ζ hF
  have hwhQ : ‖wh‖ ≤ Q := hW.vel s ⟨hr0.trans hr.2, hs⟩ zh hzh
  have hFM : f₀ (b.flow r ζ 0) ≤ M₀ := hW.bound _
  have hwv : ‖v - ζ.vel‖ ≤ P / 8 := by
    have h1 := vel_flow_sub_le hE hW.field r ζ hr0 hr.2 hs
    rw [b.flow_self] at h1
    have : K * (s - r) ≤ K * (s - a) := by gcongr; exact hr.1
    linarith
  have hPv : 0 < ‖v‖ := lt_of_lt_of_le hP hv1
  have hPd : 0 < ‖v - wh‖ := lt_of_lt_of_le hP hv2
  have hw1 : ‖ζ.vel‖ ≤ 9 / 8 * ‖v‖ := by
    have := norm_le_insert' ζ.vel v; rw [← norm_neg (ζ.vel - v), neg_sub] at this; linarith
  have hw2 : 7 / 8 * ‖v‖ ≤ ‖ζ.vel‖ := by
    have := norm_le_insert' v ζ.vel; linarith
  have hd1 : ‖ζ.vel - wh‖ ≤ 9 / 8 * ‖v - wh‖ := by
    have := norm_le_insert' (ζ.vel - wh) (v - wh)
    rw [show ζ.vel - wh - (v - wh) = -(v - ζ.vel) by abel, norm_neg] at this; linarith
  have hd2 : 7 / 8 * ‖v - wh‖ ≤ ‖ζ.vel - wh‖ := by
    have := norm_le_insert' (v - wh) (ζ.vel - wh)
    rw [show v - wh - (ζ.vel - wh) = v - ζ.vel by abel] at this; linarith
  have hwp : 0 < ‖ζ.vel‖ := by linarith
  have hdp : 0 < ‖ζ.vel - wh‖ := by linarith
  have hbig : ENNReal.ofReal (f₀ (b.flow r ζ 0)) * ENNReal.ofReal (invSq (x - ζ.pos)) ≤
      ENNReal.ofReal M₀ * ENNReal.ofReal (invSq (x - ζ.pos)) := by
    gcongr
  by_cases hB : dist ζ.pos x < uglyRad R wh z
  · rcases lt_max_iff.1 hB with h | h
    · have hb : badTerm M₀ P Q R x 0 ζ = ENNReal.ofReal M₀ * ENNReal.ofReal (invSq (x - ζ.pos)) := by
        unfold badTerm
        rw [if_pos]
        simp only [sub_zero]
        refine ⟨by linarith, by linarith, h.trans_le ?_⟩
        have := inv_cube_le_two_mul hPv hwp hw1
        nlinarith
      rw [hb]
      exact hbig.trans (le_add_right (le_add_right le_rfl))
    · have hb : badTerm M₀ P Q R x wh ζ =
          ENNReal.ofReal M₀ * ENNReal.ofReal (invSq (x - ζ.pos)) := by
        unfold badTerm
        rw [if_pos]
        refine ⟨by linarith, by linarith [norm_sub_le ζ.vel wh], h.trans_le ?_⟩
        have := inv_cube_le_two_mul hPd hdp hd1
        nlinarith
      rw [hb]
      exact hbig.trans (le_add_right (le_add_left le_rfl))
  · push Not at hB
    have hz1 : b.flow s z r = ζ := b.flow_flow_self r ζ s
    have hz0 : b.flow s z 0 = b.flow r ζ 0 := b.flow_flow r ζ s 0
    have hng : notGood P wh z = 1 := by
      unfold notGood; rw [if_neg]; push Not; exact ⟨hv1, hv2⟩
    have hL0 : 0 < uglyRad R wh z := lt_max_of_lt_left (by positivity)
    have hB' : uglyRad R wh z ≤ ‖x - ζ.pos‖ := by rwa [dist_eq_norm, norm_sub_rev] at hB
    have hmin : min (invSq (x - ζ.pos)) ((uglyRad R wh z ^ 2)⁻¹) = invSq (x - ζ.pos) :=
      min_eq_left (inv_anti₀ (pow_pos hL0 2) (pow_le_pow_left₀ hL0.le hB' 2))
    have hU : uglyTerm hE (f₀ := f₀) P R s zh r z =
        ENNReal.ofReal (f₀ (b.flow r ζ 0)) * ENNReal.ofReal (invSq (x - ζ.pos)) := by
      unfold uglyTerm
      rw [hz1, hz0, hng, mul_one]
      congr 2
    rw [hU]
    exact le_add_left le_rfl

/-- Kinetic-energy form of the ugly-set bound ((4.49)). -/
theorem lintegral_ugly_le (hW : FrozenBounds hE f₀ t₀ M₀ Rs Q K Ek) {P R a s : ℝ} (hP : 0 < P)
    (hR : 0 < R) (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ t₀) (haK : (s - a) * K ≤ P / 8)
    (zh : Phase) :
    ∫⁻ r in Icc a s, ∫⁻ z, uglyTerm hE (f₀ := f₀) P R s zh r z ≤
      ENNReal.ofReal (8 * π * Ek / (3 * R)) := by
  set b := hE.isC1Field.lip
  have hs0 : s ∈ Icc 0 t₀ := ⟨ha.trans has, hs⟩
  rw [lintegral_lintegral_swap (measurable_uglyTerm hE hW.cont P R s zh).aemeasurable]
  have hpt : ∀ z, ∫⁻ r in Icc a s, uglyTerm hE (f₀ := f₀) P R s zh r z ≤
      ENNReal.ofReal (8 * π / (3 * R)) * ENNReal.ofReal (‖z.vel‖ ^ 2 * f₀ (b.flow s z 0)) := by
    intro z
    unfold uglyTerm
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    by_cases hg : ‖z.vel‖ < P ∨ ‖z.vel - zh.vel‖ < P
    · have : notGood P zh.vel z = 0 := by unfold notGood; rw [if_pos hg]
      rw [this, mul_zero, ENNReal.ofReal_zero, zero_mul]; exact zero_le'
    · have hng : notGood P zh.vel z = 1 := by unfold notGood; rw [if_neg hg]
      push Not at hg
      rw [hng, mul_one]
      calc ENNReal.ofReal (f₀ (b.flow s z 0)) * _
          ≤ ENNReal.ofReal (f₀ (b.flow s z 0)) * ENNReal.ofReal (8 * π * ‖z.vel‖ ^ 2 / (3 * R)) :=
            mul_le_mul_of_nonneg_left (ugly_time_le hE hW.field hP hR ha has hs haK zh z hg.1 hg.2)
              zero_le'
        _ = _ := by
            rw [← ENNReal.ofReal_mul (hW.nonneg _), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
  have hint : Integrable fun z : Phase => ‖z.vel‖ ^ 2 * f₀ (b.flow s z 0) := by
    refine integrable_of_bound_support (B := Rs ^ 2 * M₀) (R := Rs)
      ((continuous_vel.norm.pow 2).mul (hW.cont.comp (b.continuous_flow_apply s 0))).aestronglyMeasurable
      (fun z => ?_) (fun z hz => hW.supp s hs0 z (fun h => hz (by rw [h, mul_zero])))
    by_cases h : f₀ (b.flow s z 0) = 0
    · rw [h, mul_zero, abs_zero]
      exact mul_nonneg (sq_nonneg _) ((hW.nonneg _).trans (hW.bound 0))
    · have h1 := (norm_vel_le z).trans (hW.supp s hs0 z h)
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hW.nonneg _))]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2) (hW.bound _) (hW.nonneg _)
        (sq_nonneg _ |>.trans (pow_le_pow_left₀ (norm_nonneg _) h1 2))
  calc ∫⁻ z, ∫⁻ r in Icc a s, uglyTerm hE (f₀ := f₀) P R s zh r z
      ≤ ∫⁻ z, ENNReal.ofReal (8 * π / (3 * R)) *
          ENNReal.ofReal (‖z.vel‖ ^ 2 * f₀ (b.flow s z 0)) := lintegral_mono hpt
    _ = ENNReal.ofReal (8 * π / (3 * R)) *
          ENNReal.ofReal (∫ z, ‖z.vel‖ ^ 2 * f₀ (b.flow s z 0)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun z =>
            mul_nonneg (sq_nonneg _) (hW.nonneg _))]
    _ ≤ ENNReal.ofReal (8 * π / (3 * R)) * ENNReal.ofReal Ek := by
        gcongr; exact hW.kin s hs0
    _ = ENNReal.ofReal (8 * π * Ek / (3 * R)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- **Window estimate** ((4.36)–(4.50)) along a characteristic through a support point. -/
theorem window_estimate (hW : FrozenBounds hE f₀ t₀ M₀ Rs Q K Ek) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hFB : ∀ (ρ : Space → ℝ) (A B : ℝ), Measurable ρ → (∀ y, |ρ y| ≤ A) →
      Integrable (fun y => |ρ y| ^ (5 / 3 : ℝ)) → (∫ y, |ρ y| ^ (5 / 3 : ℝ)) ≤ B →
      ∀ x, ‖(1 / (4 * Real.pi)) • ∫ y, ρ y • coulombForce (x - y)‖ ≤
        C₀ * A ^ (4 / 9 : ℝ) * B ^ (1 / 3 : ℝ))
    {P R a s : ℝ} (hP : 0 < P) (hR : 0 < R) (hPQ : P ≤ Q) (ha : 0 ≤ a) (has : a ≤ s)
    (hs : s ≤ t₀) (haK : (s - a) * K ≤ P / 8) {zh : Phase}
    (hzh : f₀ (hE.isC1Field.lip.flow s zh 0) ≠ 0) :
    ‖zh.vel - (hE.isC1Field.lip.flow s zh a).vel‖ ≤
      (s - a) * (C₀ * (2 * M₀ * cBallVol (2 * P)) ^ (4 / 9 : ℝ) * Ek ^ (1 / 3 : ℝ)) +
      1 / (4 * π) * ((s - a) * (2 * (32 * π ^ 2 * M₀ * R * log (4 * Q / P))) +
        8 * π * Ek / (3 * R)) := by
  set b := hE.isC1Field.lip
  set wh := zh.vel
  have hs0 : s ∈ Icc 0 t₀ := ⟨ha.trans has, hs⟩
  have hM₀ : 0 ≤ M₀ := (hW.nonneg 0).trans (hW.bound 0)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hW.field s hs0 0)
  have hlog : 0 ≤ log (4 * Q / P) := Real.log_nonneg (by rw [le_div_iff₀ hP]; linarith)
  have hc0 : (0 : ℝ) ≤ 1 / (4 * π) := by positivity
  have hEk0 : 0 ≤ Ek :=
    (integral_nonneg fun z => mul_nonneg (sq_nonneg _) (hW.nonneg _)).trans (hW.kin s hs0)
  set G₀ := C₀ * (2 * M₀ * cBallVol (2 * P)) ^ (4 / 9 : ℝ) * Ek ^ (1 / 3 : ℝ) with hG₀
  set B₁ := 32 * π ^ 2 * M₀ * R * log (4 * Q / P) with hB₁
  have hB₁0 : 0 ≤ B₁ := by positivity
  have hG0 : 0 ≤ G₀ := mul_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg
    (mul_nonneg (mul_nonneg zero_le_two hM₀) (cBallVol_nonneg _)) _)) (Real.rpow_nonneg hEk0 _)
  -- pointwise bound for `r ∈ [a, s]`
  have hpt : ∀ r ∈ Icc a s, ENNReal.ofReal ‖E r (b.flow s zh r).pos‖ ≤
      ENNReal.ofReal G₀ + ENNReal.ofReal (1 / (4 * π)) *
        (ENNReal.ofReal (2 * B₁) + ∫⁻ z, uglyTerm hE (f₀ := f₀) P R s zh r z) := by
    intro r hr
    have hr0 : r ∈ Icc 0 t₀ := ⟨ha.trans hr.1, hr.2.trans hs⟩
    set x := (b.flow s zh r).pos
    set S : Set Phase := {ζ : Phase | ‖(b.flow r ζ s).vel‖ < P ∨ ‖(b.flow r ζ s).vel - wh‖ < P}
    have hS : MeasurableSet S := by
      have hc : Continuous fun ζ => (b.flow r ζ s).vel :=
        continuous_vel.comp (b.continuous_flow_apply r s)
      exact (measurableSet_lt hc.norm.measurable measurable_const).union
        (measurableSet_lt (hc.sub continuous_const).norm.measurable measurable_const)
    have hSv : ∀ ζ ∈ S, f₀ (b.flow r ζ 0) ≠ 0 →
        ‖ζ.vel‖ ≤ 2 * P ∨ ‖ζ.vel - wh‖ ≤ 2 * P := by
      intro ζ hζ _
      have h1 := vel_flow_sub_le hE hW.field r ζ hr0.1 hr.2 hs
      rw [b.flow_self] at h1
      have h2 : K * (s - r) ≤ K * (s - a) := by gcongr; exact hr.1
      have h3 := norm_le_insert' ζ.vel (b.flow r ζ s).vel
      have h4 := norm_le_insert' (ζ.vel - wh) ((b.flow r ζ s).vel - wh)
      rw [show ζ.vel - wh - ((b.flow r ζ s).vel - wh) = -((b.flow r ζ s).vel - ζ.vel) by abel,
        norm_neg] at h4
      rw [← norm_neg (ζ.vel - _), neg_sub] at h3
      rcases hζ with h | h
      · left; linarith
      · right; linarith
    have hsplit := split_bound hFB (u := fun ζ => f₀ (b.flow r ζ 0))
      ((hW.cont.comp (b.continuous_flow_apply r 0)).measurable) (fun ζ => hW.nonneg _)
      (fun ζ => hW.bound _) (hW.supp r hr0) (hW.lp r hr0) hS hSv x
    have hE' : E r x = (1 / (4 * Real.pi)) •
        ∫ y, (∫ w, f₀ (b.flow r (phase y w) 0)) • coulombForce (x - y) := hW.eq r hr0 x
    rw [hE']
    refine hsplit.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ zero_le') _)
    have hmB : Measurable fun ζ => badTerm M₀ P Q R x 0 ζ + badTerm M₀ P Q R x wh ζ :=
      (measurable_badTerm M₀ P Q R x 0).add (measurable_badTerm M₀ P Q R x wh)
    calc ∫⁻ ζ, ENNReal.ofReal (Sᶜ.indicator (fun ζ => f₀ (b.flow r ζ 0)) ζ) *
          ENNReal.ofReal (invSq (x - ζ.pos))
        ≤ ∫⁻ ζ, (badTerm M₀ P Q R x 0 ζ + badTerm M₀ P Q R x wh ζ) +
            uglyTerm hE (f₀ := f₀) P R s zh r (b.flow r ζ s) :=
          lintegral_mono fun ζ => nonGood_le hE hW hP hR ha hr hs haK hzh ζ
      _ = ENNReal.ofReal (2 * B₁) + ∫⁻ z, uglyTerm hE (f₀ := f₀) P R s zh r z := by
          rw [lintegral_add_left hmB, lintegral_add_left (measurable_badTerm M₀ P Q R x 0),
            lintegral_badTerm hM₀ hP hPQ hR.le, lintegral_badTerm hM₀ hP hPQ hR.le,
            ← ENNReal.ofReal_add hB₁0 hB₁0, two_mul,
            hE.isC1Field.lintegral_comp_flow (trace_charDeriv DE) volume r s]
  -- integrate over the window
  have hcont : Continuous fun r => E r (b.flow s zh r).pos :=
    hE.continuous.comp (continuous_id.prodMk (continuous_pos.comp (b.continuous_flow s zh)))
  have hI : ∫⁻ r in Icc a s, ENNReal.ofReal ‖E r (b.flow s zh r).pos‖ ≤
      ENNReal.ofReal ((s - a) * G₀ + 1 / (4 * π) * ((s - a) * (2 * B₁) +
        8 * π * Ek / (3 * R))) := by
    calc ∫⁻ r in Icc a s, ENNReal.ofReal ‖E r (b.flow s zh r).pos‖
        ≤ ∫⁻ r in Icc a s, (ENNReal.ofReal G₀ + ENNReal.ofReal (1 / (4 * π)) *
            (ENNReal.ofReal (2 * B₁) + ∫⁻ z, uglyTerm hE (f₀ := f₀) P R s zh r z)) :=
          setLIntegral_mono' measurableSet_Icc hpt
      _ = ENNReal.ofReal G₀ * ENNReal.ofReal (s - a) + ENNReal.ofReal (1 / (4 * π)) *
            (ENNReal.ofReal (2 * B₁) * ENNReal.ofReal (s - a) +
              ∫⁻ r in Icc a s, ∫⁻ z, uglyTerm hE (f₀ := f₀) P R s zh r z) := by
          rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left measurable_const, setLIntegral_const, setLIntegral_const,
            Real.volume_Icc]
      _ ≤ ENNReal.ofReal G₀ * ENNReal.ofReal (s - a) + ENNReal.ofReal (1 / (4 * π)) *
            (ENNReal.ofReal (2 * B₁) * ENNReal.ofReal (s - a) +
              ENNReal.ofReal (8 * π * Ek / (3 * R))) := by
          gcongr
          exact lintegral_ugly_le hE hW hP hR ha has hs haK zh
      _ = _ := by
          rw [← ENNReal.ofReal_mul hG0, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hc0,
            ← ENNReal.ofReal_add (by nlinarith [sub_nonneg.2 has]) (by positivity)]
          congr 1; ring
  -- fundamental theorem of calculus along the characteristic
  have hftc : zh.vel - (b.flow s zh a).vel = ∫ r in a..s, E r (b.flow s zh r).pos := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hasDerivAt_flow_vel hE s zh r)
      (hcont.intervalIntegrable a s), b.flow_self]
  have hfin : ∫⁻ r in Icc a s, ENNReal.ofReal ‖E r (b.flow s zh r).pos‖ ≠ ∞ :=
    (hI.trans_lt ENNReal.ofReal_lt_top).ne
  have hRHS : 0 ≤ (s - a) * G₀ + 1 / (4 * π) * ((s - a) * (2 * B₁) + 8 * π * Ek / (3 * R)) := by
    have : 0 ≤ s - a := sub_nonneg.2 has
    positivity
  rw [hftc]
  calc ‖∫ r in a..s, E r (b.flow s zh r).pos‖ ≤ ∫ r in a..s, ‖E r (b.flow s zh r).pos‖ :=
        intervalIntegral.norm_integral_le_integral_norm has
    _ = (∫⁻ r in Ioc a s, ENNReal.ofReal ‖E r (b.flow s zh r).pos‖).toReal := by
        rw [intervalIntegral.integral_of_le has, integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun r => norm_nonneg _) hcont.norm.aestronglyMeasurable]
    _ ≤ (∫⁻ r in Icc a s, ENNReal.ofReal ‖E r (b.flow s zh r).pos‖).toReal :=
        ENNReal.toReal_mono hfin (lintegral_mono_set Ioc_subset_Icc_self)
    _ ≤ _ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hI).trans_eq (ENNReal.toReal_ofReal hRHS)

end Window

end TerminalFieldCoulomb.Glassey
