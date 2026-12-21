module
public import KineticRiesz.Pro.ClassLambdaFinish
public import KineticRiesz.Pro.CorEqualStop

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid
open MeasureTheory Set Filter Topology
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open scoped ENNReal NNReal

variable {d q : ℕ} {A : ℝ}

theorem ordinary_lambda_exponents {p : ℕ} {e A R : ℝ}
    (hp : 2 ≤ p) (he0 : 0 ≤ e) (he : e < 1 / 4)
    (hA : 0 < A) (hR : 0 < R)
    (h2 : p = 2 → (1+A*e)/2 < R) (h3 : 3 ≤ p → (1+e)/(p:ℝ) < R) :
    let a := (p : ℝ) / 2 + e
    ∃ b r : ℝ, 0 ≤ b ∧ b ≤ a + 1 ∧ 1 ≤ r ∧ r ≤ 2 ∧ b * r < p ∧
      A * (a + 1 - b) + (2 / r - 1) < 2 * R := by
  intro a
  rcases hp.eq_or_lt with hp | hp
  · subst p
    have haa : a = 1 + e := by unfold a; norm_num
    have hgap := h2 rfl
    let ζ := min 1 ((2 * R - 1 - A * e) / (2 * A))
    have hζ : 0 < ζ := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
    have hζ1 : ζ ≤ 1 := min_le_left _ _
    have hζ2 : ζ * (2 * A) ≤ 2 * R - 1 - A * e :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    refine ⟨2 - ζ, 1, by linarith, by linarith, le_rfl, by norm_num, ?_, ?_⟩
    · norm_num; linarith
    · rw [haa]; nlinarith
  · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    have hpa : a + 1 < p := by unfold a; linarith
    have ha : 0 < a + 1 := by unfold a; linarith
    have hr : 1 < (p : ℝ) / (a + 1) := (lt_div_iff₀ ha).mpr (by linarith)
    have hr2 : (p : ℝ) / (a + 1) ≤ 2 := (div_le_iff₀ ha).mpr (by unfold a; linarith)
    have hgap := (div_lt_iff₀ (by linarith : (0 : ℝ) < p)).mp (h3 (by omega))
    have hR' : 0 < 2 * R + 1 := by positivity
    have hx : 2 / (2 * R + 1) < (p : ℝ) / (a + 1) := by
      rw [div_lt_div_iff₀ hR' ha]; unfold a; linarith
    obtain ⟨r, hr0, hr1⟩ := exists_between (max_lt hr hx)
    obtain ⟨hr', hr''⟩ := max_lt_iff.mp hr0
    have hrp : 0 < r := by linarith
    have h1 := (div_lt_iff₀ hR').mp hr''
    have h2' : 2 / r < 2 * R + 1 := (div_lt_iff₀ hrp).mpr (by linarith)
    refine ⟨a + 1, r, ha.le, le_rfl, hr'.le, hr1.le.trans hr2, ?_, ?_⟩
    · rw [mul_comm]; exact (lt_div_iff₀ ha).mp hr1
    · rw [sub_self, mul_zero, zero_add]; linarith

theorem ordinary_lambda_tail (hq : 2 * q ≤ d) {s R : ℝ} (hp : 2 ≤ d - q)
    (he : orbitExcess d q s < 1 / 4)
    (hApos : 0 < A) (hR : 0 < R)
    (h2 : d-q = 2 → (1+A*orbitExcess d q s)/2 < R)
    (h3 : 3 ≤ d-q → (1+orbitExcess d q s)/((d-q:ℕ):ℝ) < R)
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
    ordinary_lambda_exponents hp (le_max_right _ _) he hApos hR h2 h3
  have hA : 0 ≤ A := hApos.le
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

end KineticRiesz.Pro.EqualGrid
