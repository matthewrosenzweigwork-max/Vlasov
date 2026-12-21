module

public import KineticRiesz.Impl.LaneT.LemEst.GridTwo
public import KineticRiesz.Frozen.Shared.densMeas

/-!
# Second moments on a bounded support

The indicator calculation adapts T's MOM_3 probe to a measure of bounded mass.
The tilt by the square of the weight is absorbed into the density.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneT.LemEst
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

namespace Moments

theorem kerMin_lower {p b s : ℝ} (hp : 0 ≤ p) (hb : 0 < b) (hb1 : b ≤ 1)
    (hs : |s| ≤ 1) : b ^ p ≤ kerMin p (s / b) := by
  unfold kerMin
  split_ifs with h1
  · exact Real.rpow_le_one hb.le hb1 hp
  · have hs0 : 0 < |s / b| := lt_trans one_pos (not_le.mp h1)
    rw [Real.rpow_neg hs0.le, ← one_div, le_div_iff₀ (by positivity),
      ← Real.mul_rpow hb.le hs0.le]
    apply Real.rpow_le_one (by positivity) _ hp
    rwa [abs_div, abs_of_pos hb, mul_div_cancel₀ _ hb.ne']

theorem ofReal_add4 {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) :
    ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c + ENNReal.ofReal e =
      ENNReal.ofReal (a + b + c + e) := by
  rw [ENNReal.ofReal_add (by positivity) he, ENNReal.ofReal_add (by positivity) hc,
    ENNReal.ofReal_add ha hb]

theorem moment_abstract {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) {V : ℝ} (hV : 0 ≤ V) (hν : ν univ ≤ ENNReal.ofReal V)
    {A A' : Set Ω} [DecidablePred (· ∈ A)] [DecidablePred (· ∈ A')] (hA : MeasurableSet A) (hA' : MeasurableSet A') {Λ m a1 a2 : ℝ} (hΛ : 0 ≤ Λ)
    (hm : 0 ≤ m) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (h12 : ν (A ∩ A') ≤ ENNReal.ofReal a1)
    (h1 : ν A ≤ ENNReal.ofReal a2) (h2 : ν A' ≤ ENNReal.ofReal a2) :
    ∫⁻ z, ENNReal.ofReal (Λ * ((if z ∈ A then (1 : ℝ) else 0) + m)) *
        ENNReal.ofReal (Λ * ((if z ∈ A' then (1 : ℝ) else 0) + m)) ∂ν ≤
      ENNReal.ofReal (Λ ^ 2 * (a1 + 2 * m * a2 + m ^ 2 * V)) := by
  have key : ∀ z, ENNReal.ofReal (Λ * ((if z ∈ A then (1 : ℝ) else 0) + m)) *
        ENNReal.ofReal (Λ * ((if z ∈ A' then (1 : ℝ) else 0) + m)) ≤
      (A ∩ A').indicator (fun _ => ENNReal.ofReal (Λ ^ 2)) z +
        A.indicator (fun _ => ENNReal.ofReal (Λ ^ 2 * m)) z +
        A'.indicator (fun _ => ENNReal.ofReal (Λ ^ 2 * m)) z + ENNReal.ofReal (Λ ^ 2 * m ^ 2) := by
    intro z
    by_cases hz : z ∈ A <;> by_cases hz' : z ∈ A' <;>
      simp only [Set.indicator_apply, Set.mem_inter_iff, hz, hz', and_self, ite_true, ite_false,
        and_true, and_false]
    · rw [← ENNReal.ofReal_mul (by positivity),
        ofReal_add4 (by positivity) (by positivity) (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    · simp only [zero_add, add_zero]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    · simp only [zero_add, add_zero]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    · simp only [zero_add, add_zero]
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have hm1 : Measurable ((A ∩ A').indicator (fun _ => ENNReal.ofReal (Λ ^ 2))) :=
    measurable_const.indicator (hA.inter hA')
  have hm2 : Measurable (A.indicator (fun _ => ENNReal.ofReal (Λ ^ 2 * m))) :=
    measurable_const.indicator hA
  have hm3 : Measurable (A'.indicator (fun _ => ENNReal.ofReal (Λ ^ 2 * m))) :=
    measurable_const.indicator hA'
  calc _ ≤ ∫⁻ z, ((A ∩ A').indicator (fun _ => ENNReal.ofReal (Λ ^ 2)) z +
        A.indicator (fun _ => ENNReal.ofReal (Λ ^ 2 * m)) z +
        A'.indicator (fun _ => ENNReal.ofReal (Λ ^ 2 * m)) z + ENNReal.ofReal (Λ ^ 2 * m ^ 2)) ∂ν :=
        lintegral_mono key
    _ = ENNReal.ofReal (Λ ^ 2) * ν (A ∩ A') + ENNReal.ofReal (Λ ^ 2 * m) * ν A +
        ENNReal.ofReal (Λ ^ 2 * m) * ν A' + ENNReal.ofReal (Λ ^ 2 * m ^ 2) * ν univ := by
        have hs3 : Measurable (fun z => (A ∩ A').indicator (fun _ => ENNReal.ofReal (Λ ^ 2)) z +
            A.indicator (fun _ => ENNReal.ofReal (Λ ^ 2 * m)) z +
            A'.indicator (fun _ => ENNReal.ofReal (Λ ^ 2 * m)) z) := (hm1.add hm2).add hm3
        have hs2 : Measurable (fun z => (A ∩ A').indicator (fun _ => ENNReal.ofReal (Λ ^ 2)) z +
            A.indicator (fun _ => ENNReal.ofReal (Λ ^ 2 * m)) z) := hm1.add hm2
        rw [lintegral_add_left hs3, lintegral_add_left hs2,
          lintegral_add_left hm1, lintegral_indicator_const (hA.inter hA'),
          lintegral_indicator_const hA, lintegral_indicator_const hA', lintegral_const]
    _ ≤ ENNReal.ofReal (Λ ^ 2) * ENNReal.ofReal a1 + ENNReal.ofReal (Λ ^ 2 * m) * ENNReal.ofReal a2 +
        ENNReal.ofReal (Λ ^ 2 * m) * ENNReal.ofReal a2 + ENNReal.ofReal (Λ ^ 2 * m ^ 2) * ENNReal.ofReal V := by
        gcongr
    _ = ENNReal.ofReal (Λ ^ 2 * (a1 + 2 * m * a2 + m ^ 2 * V)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ofReal_add4 (by positivity) (by positivity) (by positivity) (by positivity)]
        exact congrArg ENNReal.ofReal (by ring)

noncomputable def bound (B C M V : ℝ) : ℝ :=
  B * (C + 2 * M * C + M ^ 2 * V)

theorem bound_nonneg {B C M V : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hV : 0 ≤ V) : 0 ≤ bound B C M V := by
  unfold bound
  positivity

theorem weighted {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (ρ W : Ω → ℝ) (hr : Measurable ρ) (hρ : ∀ x, 0 ≤ ρ x) (hW : ∀ x, 0 ≤ W x)
    {B C M V Λ a k : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hM : 0 ≤ M) (hV : 0 ≤ V)
    (hΛ : 0 ≤ Λ) (ha : 0 ≤ a) (hak : a ≤ k) (hbound : ∀ x, ρ x * W x ^ 2 ≤ B)
    (hvol : ν {x | ρ x ≠ 0} ≤ ENNReal.ofReal V)
    (P Q : Ω → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : MeasurableSet {x | P x}) (hQ : MeasurableSet {x | Q x})
    (hPQ : ν {x | ρ x ≠ 0 ∧ P x ∧ Q x} ≤ ENNReal.ofReal (C * a * k))
    (h1 : ν {x | ρ x ≠ 0 ∧ P x} ≤ ENNReal.ofReal (C * a))
    (h2 : ν {x | ρ x ≠ 0 ∧ Q x} ≤ ENNReal.ofReal (C * a)) :
    ∫⁻ x, ENNReal.ofReal (Λ * W x * ((if P x then (1 : ℝ) else 0) + M * a)) *
        ENNReal.ofReal (Λ * W x * ((if Q x then (1 : ℝ) else 0) + M * a))
        ∂ν.withDensity (fun x => ENNReal.ofReal (ρ x)) ≤
      ENNReal.ofReal (bound B C M V * Λ ^ 2 * a) * ENNReal.ofReal k := by
  let S := {x | ρ x ≠ 0}
  have hS : MeasurableSet S := (measurableSet_eq_fun hr measurable_const).compl
  have hk := ha.trans hak
  let U := fun x => ENNReal.ofReal (Λ * ((if P x then (1 : ℝ) else 0) + M * a)) *
        ENNReal.ofReal (Λ * ((if Q x then (1 : ℝ) else 0) + M * a))
  apply (lintegral_withDensity_le_lintegral_mul ν hr.ennreal_ofReal _).trans
  calc
    _ ≤ ∫⁻ x, S.indicator (fun z => ENNReal.ofReal B * U z) x ∂ν := by
      apply lintegral_mono
      intro x
      by_cases hx : ρ x = 0
      · simp only [Pi.mul_apply, hx, ENNReal.ofReal_zero, zero_mul, zero_le]
      rw [Set.indicator_of_mem (show x ∈ S from hx)]
      have hρx := hρ x
      have hWx := hW x
      have hp : 0 ≤ (if P x then (1 : ℝ) else 0) + M * a := by split <;> positivity
      have hq : 0 ≤ (if Q x then (1 : ℝ) else 0) + M * a := by split <;> positivity
      simp only [Pi.mul_apply, U, ← ENNReal.ofReal_mul hρx, ← ENNReal.ofReal_mul hB,
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hΛ hWx) hp),
        ← ENNReal.ofReal_mul (mul_nonneg hΛ hp)]
      apply ENNReal.ofReal_le_ofReal
      convert mul_le_mul_of_nonneg_right (hbound x)
        (mul_nonneg (mul_nonneg hΛ hp) (mul_nonneg hΛ hq)) using 1; ring
    _ = ENNReal.ofReal B * ∫⁻ x, U x ∂(ν.restrict S) := by
      rw [lintegral_indicator hS, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal
        (Λ ^ 2 * (C * a * k + 2 * (M * a) * (C * a) + (M * a) ^ 2 * V)) := by
      apply mul_le_mul_right
      let : DecidablePred (· ∈ {x | P x}) := fun x => inferInstanceAs (Decidable (P x))
      let : DecidablePred (· ∈ {x | Q x}) := fun x => inferInstanceAs (Decidable (Q x))
      apply moment_abstract (ν.restrict S) hV _ hP hQ hΛ (mul_nonneg hM ha) (by positivity) (by positivity)
      · rw [Measure.restrict_apply (hP.inter hQ), inter_comm]
        exact hPQ
      · rw [Measure.restrict_apply hP, inter_comm]
        exact h1
      · rw [Measure.restrict_apply hQ, inter_comm]
        exact h2
      · simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter] using hvol
    _ ≤ _ := by
      unfold bound
      rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = B * (Λ ^ 2 * (C * a * k + (2 * M * C + M ^ 2 * V) * a * a)) := by ring
        _ ≤ B * (Λ ^ 2 * (C * a * k + (2 * M * C + M ^ 2 * V) * a * k)) := by gcongr
        _ = _ := by ring

/-- Integrate the estimate with one trajectory fixed in its positivity set. -/
theorem fibre_bound {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν]
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    {V L : ℝ} (hV : 0 ≤ V)
    (hvol : ν {y | g y ≠ 0} ≤ ENNReal.ofReal V)
    {P : Ω × Ω → Prop} (hP : MeasurableSet {z | P z})
    (h : ∀ y, g y ≠ 0 → ν {x | f x ≠ 0 ∧ P (x, y)} ≤ ENNReal.ofReal L) :
    ν.prod ν {z | f z.1 * g z.2 ≠ 0 ∧ P z} ≤ ENNReal.ofReal (V * L) := by
  have hfg : Measurable (fun z : Ω × Ω => f z.1 * g z.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hm : MeasurableSet {z : Ω × Ω | f z.1 * g z.2 ≠ 0 ∧ P z} :=
    (measurableSet_eq_fun hfg measurable_const).compl.inter hP
  have hg' : MeasurableSet {y | g y ≠ 0} := (measurableSet_eq_fun hg measurable_const).compl
  rw [Measure.prod_apply_symm hm]
  calc
    _ ≤ ∫⁻ y, {y | g y ≠ 0}.indicator (fun _ => ENNReal.ofReal L) y ∂ν := by
      apply lintegral_mono
      intro y
      by_cases hy : g y = 0
      · simp [Set.preimage, hy]
      rw [Set.indicator_of_mem (show y ∈ {y | g y ≠ 0} from hy)]
      apply le_trans _ (h y hy)
      exact measure_mono fun x hx => ⟨left_ne_zero_of_mul hx.1, hx.2⟩
    _ ≤ _ := by
      rw [lintegral_indicator_const hg', mul_comm, ENNReal.ofReal_mul hV]
      exact mul_le_mul_left hvol _

variable {d q : ℕ} {hq : 2 * q ≤ d} {c : ℝ} {f₀ h : Phase d → ℝ}

/-- Exponential vanishing absorbs each power in the square of the weight. -/
theorem bump_power (hbump : BumpWith q hq c h f₀) (z : Phase d) (k : ℕ) :
    f₀ z * (h z)⁻¹ ^ k ≤ c * k.factorial := by
  have hc := bump_c_pos hbump
  rw [hbump.2.2.1 z]
  split_ifs with hz
  · have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos _
    have hf := Real.pow_div_factorial_le_exp (h z)⁻¹ (by positivity) k
    rw [div_le_iff₀ hfac] at hf
    rw [neg_div, one_div, Real.exp_neg, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc.le
    rwa [inv_mul_le_iff₀ (Real.exp_pos _)]
  · rw [zero_mul]
    positivity

theorem bump_bound (hbump : BumpWith q hq c h f₀) (z : Phase d) : f₀ z ≤ c := by
  simpa using bump_power hbump z 0

noncomputable def weightBound (c : ℝ) : ℝ := 3 * ((c * 24) * c + (c * 40320) * c + c * (c * 24))

theorem weightBound_nonneg (hc : 0 ≤ c) : 0 ≤ weightBound c := by
  unfold weightBound
  positivity

theorem bump_weight (hbump : BumpWith q hq c h f₀) (z z' : Phase d) :
    f₀ z * f₀ z' * ((h z)⁻¹ ^ 2 + (h z)⁻¹ ^ 4 + (h z')⁻¹ ^ 2) ^ 2 ≤ weightBound c := by
  have hc := bump_c_pos hbump
  have hz := bump_nonneg hbump z
  have hz' := bump_nonneg hbump z'
  have hb4 : ∀ y, f₀ y * (h y)⁻¹ ^ 4 ≤ c * 24 := by
    intro y
    simpa only [show Nat.factorial 4 = 24 from rfl, Nat.cast_ofNat] using bump_power hbump y 4
  have hb8 : f₀ z * (h z)⁻¹ ^ 8 ≤ c * 40320 := by
    simpa only [show Nat.factorial 8 = 40320 from rfl, Nat.cast_ofNat] using bump_power hbump z 8
  have hsq : ∀ x y w : ℝ, (x + y + w) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + w ^ 2) := by
    intro x y w
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - w), sq_nonneg (w - x)]
  calc
    _ ≤ f₀ z * f₀ z' * (3 * (((h z)⁻¹ ^ 2) ^ 2 + ((h z)⁻¹ ^ 4) ^ 2 + ((h z')⁻¹ ^ 2) ^ 2)) :=
      mul_le_mul_of_nonneg_left (hsq _ _ _) (by positivity)
    _ = 3 * ((f₀ z * (h z)⁻¹ ^ 4) * f₀ z' + (f₀ z * (h z)⁻¹ ^ 8) * f₀ z' +
          f₀ z * (f₀ z' * (h z')⁻¹ ^ 4)) := by ring
    _ ≤ _ := by
      unfold weightBound
      exact mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add (mul_le_mul (hb4 z) (bump_bound hbump z') hz' (by positivity))
                    (mul_le_mul hb8 (bump_bound hbump z') hz' (by positivity)))
        (mul_le_mul (bump_bound hbump z) (hb4 z') (by positivity) hc.le)) (by norm_num)

/-- The same one-trajectory volume estimates control the conditional and the joint moments. -/
theorem two (hbump : BumpWith q hq c h f₀) (F G : Phase d → Phase d)
    (hf : Measurable (f₀ ∘ F)) (hg : Measurable (f₀ ∘ G))
    {C M V Λ a k : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hV : 0 ≤ V)
    (hΛ : 0 ≤ Λ) (ha : 0 ≤ a) (hak : a ≤ k)
    (hfvol : volume {x | f₀ (F x) ≠ 0} ≤ ENNReal.ofReal V)
    (hgvol : volume {y | f₀ (G y) ≠ 0} ≤ ENNReal.ofReal V)
    (P Q : Phase d × Phase d → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : MeasurableSet {z | P z}) (hQ : MeasurableSet {z | Q z})
    (hPQ : ∀ y, f₀ (G y) ≠ 0 →
      volume {x | f₀ (F x) ≠ 0 ∧ P (x,y) ∧ Q (x,y)} ≤ ENNReal.ofReal (C * a * k))
    (h1 : ∀ y, f₀ (G y) ≠ 0 → volume {x | f₀ (F x) ≠ 0 ∧ P (x,y)} ≤ ENNReal.ofReal (C * a))
    (h2 : ∀ y, f₀ (G y) ≠ 0 → volume {x | f₀ (F x) ≠ 0 ∧ Q (x,y)} ≤ ENNReal.ofReal (C * a)) :
    (∀ y, 0 < f₀ (G y) →
      ∫⁻ x, ENNReal.ofReal (Λ * ((if P (x,y) then (1 : ℝ) else 0) + M * a)) *
          ENNReal.ofReal (Λ * ((if Q (x,y) then (1 : ℝ) else 0) + M * a))
          ∂(densMeas (f₀ ∘ F)) ≤ ENNReal.ofReal (bound c C M V * Λ ^ 2 * a) * ENNReal.ofReal k) ∧
    (∫⁻ z : Phase d × Phase d, ENNReal.ofReal
        (Λ * ((h (F z.1))⁻¹ ^ 2 + (h (F z.1))⁻¹ ^ 4 + (h (G z.2))⁻¹ ^ 2) *
          ((if P z then (1 : ℝ) else 0) + M * a)) *
        ENNReal.ofReal (Λ * ((h (F z.1))⁻¹ ^ 2 + (h (F z.1))⁻¹ ^ 4 + (h (G z.2))⁻¹ ^ 2) *
          ((if Q z then (1 : ℝ) else 0) + M * a))
          ∂((densMeas (f₀ ∘ F)).prod (densMeas (f₀ ∘ G))) ≤
      ENNReal.ofReal (bound (weightBound c) (V * C) M (V * V) * Λ ^ 2 * a) * ENNReal.ofReal k) := by
  have hc := (bump_c_pos hbump).le
  constructor
  · intro y hy
    have hmy : Measurable fun x : Phase d => (x,y) := measurable_id.prodMk measurable_const
    have hbound : ∀ x, (f₀ ∘ F) x * (1 : ℝ) ^ 2 ≤ c := by
      intro x
      simpa only [Function.comp_apply, one_pow, mul_one] using bump_bound hbump (F x)
    simpa only [mul_one, densMeas] using weighted volume (f₀ ∘ F) (fun _ => 1)
      hf (fun x => bump_nonneg hbump (F x)) (fun _ => zero_le_one) hc hC hM hV hΛ ha hak
      hbound hfvol (fun x => P (x,y)) (fun x => Q (x,y))
      (hP.preimage hmy) (hQ.preimage hmy) (hPQ y hy.ne') (h1 y hy.ne') (h2 y hy.ne')
  · let ρ := fun z : Phase d × Phase d => f₀ (F z.1) * f₀ (G z.2)
    have hρ : Measurable ρ := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
    have hρ0 : ∀ z, 0 ≤ ρ z := fun z =>
      mul_nonneg (bump_nonneg hbump (F z.1)) (bump_nonneg hbump (G z.2))
    let ν := (volume : Measure (Phase d)).prod (volume : Measure (Phase d))
    have hρvol : ν {z | ρ z ≠ 0} ≤ ENNReal.ofReal (V * V) := by
      calc _ ≤ ν ({x | f₀ (F x) ≠ 0} ×ˢ {y | f₀ (G y) ≠ 0}) :=
              measure_mono fun z hz => ⟨left_ne_zero_of_mul hz, right_ne_zero_of_mul hz⟩
           _ ≤ _ := by
             rw [show ν = volume.prod volume from rfl, Measure.prod_prod, ENNReal.ofReal_mul hV]
             exact mul_le_mul' hfvol hgvol
    have hpair : ν {z | ρ z ≠ 0 ∧ P z ∧ Q z} ≤ ENNReal.ofReal (V * C * a * k) := by
      rw [mul_assoc V C a, mul_assoc V]
      exact fibre_bound volume hf hg hV hgvol (hP.inter hQ) hPQ
    have hsingle : ∀ (R : Phase d × Phase d → Prop), MeasurableSet {z | R z} →
        (∀ y, f₀ (G y) ≠ 0 → volume {x | f₀ (F x) ≠ 0 ∧ R (x,y)} ≤ ENNReal.ofReal (C * a)) →
        ν {z | ρ z ≠ 0 ∧ R z} ≤ ENNReal.ofReal (V * C * a) := by
      intro R hR hr
      rw [mul_assoc V]
      exact fibre_bound volume hf hg hV hgvol hR hr
    have hmeas : (densMeas (f₀ ∘ F)).prod (densMeas (f₀ ∘ G)) =
        ν.withDensity (fun z => ENNReal.ofReal (ρ z)) := by
      unfold densMeas
      rw [prod_withDensity hf.ennreal_ofReal hg.ennreal_ofReal]
      apply congrArg (fun D => ν.withDensity D)
      funext z
      exact (ENNReal.ofReal_mul (bump_nonneg hbump (F z.1))).symm
    rw [hmeas]
    exact weighted ν ρ (fun z => (h (F z.1))⁻¹ ^ 2 + (h (F z.1))⁻¹ ^ 4 + (h (G z.2))⁻¹ ^ 2)
      hρ hρ0 (by intro z; positivity) (weightBound_nonneg hc) (mul_nonneg hV hC) hM
      (mul_nonneg hV hV) hΛ ha hak (fun z => bump_weight hbump (F z.1) (G z.2)) hρvol P Q
      hP hQ hpair (hsingle P hP h1) (hsingle Q hQ h2)

end Moments
end KineticRiesz.Impl.LaneT.LemEst
