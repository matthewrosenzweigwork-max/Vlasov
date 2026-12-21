module

public import KineticRiesz.Pro.ClassTransfer

/-! The source power gain in TC-16 is uniform in the label count,
in the law of the initial representatives, and in the choice of survivor
set and flow. We choose the gain before the stopping exponent. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA.ThClass KineticRiesz.Impl.LaneF
variable {d q n : ℕ} {hq : 2 * q ≤ d} {a b A r : ℝ}

lemma cast_pow_one_le (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ (n : ℝ≥0∞) ^ x := by
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hx,
      ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by exact_mod_cast hn) hx)

lemma max_rate (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (B C : ℝ≥0∞) :
    1 + (n : ℝ≥0∞) ^ x * ((n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) ^ (2 / r) * C) + B) ≤
      (n : ℝ≥0∞) ^ (x + (2 / r - 1)) * (1 + (C + B)) := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hnt := ENNReal.natCast_ne_top n
  have hy : 0 ≤ 2 / r - 1 := sub_nonneg.mpr
    ((le_div_iff₀ (by linarith : 0 < r)).mpr (by linarith))
  have he : (n : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞) ^ (2 / r) = (n : ℝ≥0∞) ^ (2 / r - 1) := by
    rw [sub_eq_add_neg, ENNReal.rpow_add _ _ hn0 hnt, ENNReal.rpow_neg, ENNReal.rpow_one, mul_comm]
  rw [← mul_assoc (n : ℝ≥0∞)⁻¹, he, mul_add _ 1, mul_one]
  refine add_le_add (cast_pow_one_le hn (add_nonneg hx hy)) ?_
  rw [ENNReal.rpow_add _ _ hn0 hnt, mul_assoc, mul_add _ C]
  exact mul_le_mul_right (add_le_add le_rfl (le_mul_of_one_le_left' (cast_pow_one_le hn hy))) _

lemma absorb_powers (hn : 0 < n) (T C : ℝ≥0∞) (x y : ℝ) {R : ℝ} (hR : 0 < R) :
    T * ((n : ℝ≥0∞) ^ x * ((n : ℝ≥0∞) ^ y * C)) / ENNReal.ofReal ((n : ℝ) ^ (2 * R)) =
      (n : ℝ≥0∞) ^ (x + y - 2 * R) * (T * C) := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hnt := ENNReal.natCast_ne_top n
  rw [← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity : 0 ≤ 2 * R),
    ENNReal.ofReal_natCast, sub_eq_add_neg, ENNReal.rpow_add _ _ hn0 hnt,
    ENNReal.rpow_add _ _ hn0 hnt, ENNReal.rpow_neg, div_eq_mul_inv]
  ac_rfl

theorem tc16 (hq : 2 * q ≤ d) {s β η lam A' A'' R θ : ℝ} (hp : 2 ≤ d - q)
    (he : orbitExcess d q s < 1 / 4)
    (hP : PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ)
    {Rr M : ℝ} (hRr : 0 ≤ Rr) (hM : 0 ≤ M) (V T : ℝ) (hT : 0 ≤ T) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (l : ℝ) (n : ℕ) (f : ℝ → Fin n → Phase d → ℝ)
      (ν : Measure (Fin n → Phase d)) [SFinite ν]
      (Y : ℝ → (Fin n → Phase d) → Fin n → Phase d) (S : Set (Fin n → Phase d)),
      0 < n → MeasurableSet S →
      Measurable (fun p : (Fin n → Phase d) × ℝ => Y p.2 p.1) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ j, Measurable (f t j)) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ j, IsProbabilityMeasure (densMeas (f t j))) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ j y, f t j y ≤ M) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ j y, f t j y ≠ 0 → ‖y.2‖ ≤ V) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ j y, f t j y ≠ 0 → ∀ k, planeRadius q hq k y.1 ≤ Rr) →
      (∀ t ∈ Icc (0 : ℝ) T, (ν.restrict S).map (Y t) ≤ (n : ℝ≥0∞) ^ (3 * l) • Measure.pi (fun j => densMeas (f t j))) →
      (∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j →
        (n : ℝ) ^ (-A) < gridDist q hq (Y t x i).1 (Y t x j).1) →
      let a := ((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s
      ν {x | x ∈ S ∧ (n : ℝ) ^ (2 * R) < ∫ t in (0 : ℝ)..T, lambdaValue hq a (Y t x)} ≤
        (n : ℝ≥0∞) ^ (3 * l - γ) * C := by
  let a := ((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s
  obtain ⟨b, r, hb, hba, hr, hr', hbr, hgap⟩ :=
    lambda_exponents hp (le_max_right _ _) he hP
  have hR := hP.2.2.2.2.2.2.2.2.1
  have hA : 0 ≤ A := by
    linarith [hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1]
  let y := A * (a + 1 - b) + (2 / r - 1)
  obtain ⟨B, C, hB, hC, h⟩ := lambda_bad_bound hq hA (R := V) hRr hM hb hba hr hr' hbr
  refine ⟨2 * R - y, sub_pos.mpr hgap, ENNReal.ofReal T * (1 + (C + B)),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.one_ne_top, ENNReal.add_ne_top.mpr ⟨hC, hB⟩⟩), ?_⟩
  intro l n f ν _ Y S hn hS hY hm hp' hfm hfR hfr hlaw hsep
  have hu : 0 < (n : ℝ) ^ (2 * R) := by positivity
  refine (h n f ν Y S T _ _ hn hT hu hS hY hm hp' hfm hfR hfr hlaw hsep).trans ?_
  have hmax := max_rate hn (mul_nonneg hA (sub_nonneg.mpr hba)) hr hr' B C
  refine (ENNReal.div_le_div_right (mul_le_mul_right (mul_le_mul_right hmax _) _) _).trans_eq ?_
  rw [absorb_powers hn _ _ _ _ hR, show 3 * l - (2 * R - y) = 3 * l + y - 2 * R by ring]
  rfl

end KineticRiesz.Pro.Class
