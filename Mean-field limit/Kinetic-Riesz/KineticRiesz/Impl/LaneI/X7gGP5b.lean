module

public import KineticRiesz.Impl.LaneK.X7gGP4c
public import KineticRiesz.Impl.LaneK.X7gGP5a
public import KineticRiesz.Impl.LaneK.X7gJoint
public import KineticRiesz.Impl.LaneD.X7gDyad
public import KineticRiesz.Frozen.Shared.IsProbDensity

/-!
# X7g node GP.5, helper H-b: the per-step velocity bound (source l.8818-8868)

For one stopping subinterval `[a₁, a₁ + Δ]` on which every characteristic moves by at most `1` and whose initial
velocities are within `A - 2` of the start, the velocity change of any target characteristic is at most
`C₁ (Δ + Δ^σ A^σ)`, `σ = s/(d-1)`, with `C₁` depending only on `d, s, M₀, E₀, N₀`. Route: the velocity bridge (H-a),
a split of the labels into the small group `{min < 4}` and the dyadic groups `W = 4·2^k`, GP.4c on each group (mass
`M₁ = 1` from `IsProbDensity`), and the dyadic sum of GP.4d.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gGP5b

open Set MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Every nonnegative real is either below `4` or in a dyadic block `[4·2^k, 2·4·2^k)`. -/
theorem cover_aux {m : ℝ} (hm : 0 ≤ m) :
    m < 4 ∨ ∃ k : ℕ, 4 * 2 ^ k ≤ m ∧ m < 2 * (4 * 2 ^ k) := by
  by_cases h : m < 4
  · exact Or.inl h
  · right
    have h4 : 1 ≤ m / 4 := by
      rw [le_div_iff₀ (by norm_num)]
      linarith [not_lt.1 h]
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near h4 (by norm_num : (1 : ℝ) < 2)
    refine ⟨k, ?_, ?_⟩
    · have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).1 hk1
      linarith
    · have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)).1 hk2
      rw [pow_succ] at this
      linarith

/-- **H-b (per-step bound).** -/
theorem per_step {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    (hsr : s ≤ 3 * ((d : ℝ) - 1) / ((d : ℝ) + 2)) (M₀ E₀ N₀ : ℝ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ f₀ : Phase d → ℝ, IsProbDensity f₀ → (∀ z, f₀ z ≤ M₀) →
      HasCompactSupport f₀ →
      (∫ z, ‖z.2‖ ^ 2 * f₀ z) +
        (∫ q : Phase d × Phase d, rieszPotential s (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2)) ≤ E₀ →
      ((∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal N₀) →
      ∀ (b : ℝ), 0 < b → ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 b f →
      ∀ Φ : ℝ → Phase d → Phase d, IsSmoothCharFlow s 1 f 0 b Φ →
      ∀ (a₁ Δ A : ℝ) (z₀ : Phase d), 0 ≤ Δ → 2 ≤ A → Icc a₁ (a₁ + Δ) ⊆ Icc (0 : ℝ) b →
        (∀ t ∈ Icc a₁ (a₁ + Δ), ∀ z, ‖(Φ t z).2 - (Φ a₁ z).2‖ ≤ 1) →
        (∀ z, ‖(Φ a₁ z).2 - z.2‖ ≤ A - 2) →
        ‖(Φ (a₁ + Δ) z₀).2 - (Φ a₁ z₀).2‖ ≤
          C₁ * (Δ + Δ ^ (s / ((d : ℝ) - 1)) * A ^ (s / ((d : ℝ) - 1))) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set σ : ℝ := s / ((d : ℝ) - 1) with hσ
  have hσ0 : 0 < σ := div_pos hs0 hd1
  have hσ1 : σ < 1 := by
    rw [hσ, div_lt_one hd1]
    linarith
  have hexp : ((d : ℝ) + 3) * σ - 3 ≤ σ := by
    have h2 : ((d : ℝ) + 2) * σ ≤ 3 := by
      have h3 := (le_div_iff₀ (by linarith : (0 : ℝ) < (d : ℝ) + 2)).1 hsr
      rw [hσ, ← mul_div_assoc, div_le_iff₀ hd1]
      linarith
    linarith
  obtain ⟨K, hK0, hK⟩ := KineticRiesz.Impl.LaneD.X7g.globalP_dyadic_sum (d := d) hσ0 hσ1 hexp
  obtain ⟨C, hC⟩ := KineticRiesz.Impl.LaneK.X7gGP4c.gp4c_export d s hs0 hsd M₀ E₀ N₀ 1
  refine ⟨|C| * (1 + K), by positivity, ?_⟩
  intro f₀ hprob hM₀ hc₀ hE₀ hN₀ b hb f hf Φ hΦ a₁ Δ A z₀ hΔ hA2 hI hstop hA
  obtain ⟨hf0, hint, hmass⟩ := hprob
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  have hM1 : (∫⁻ z, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hf0), hmass]
  have hCW := fun W (hW : 4 ≤ W) =>
    hC f₀ hf0 hM₀ hc₀ hE₀ hN₀ hM1 b hb f hf Φ hΦ a₁ Δ A W z₀ hΔ hI hstop hA hW
  have ha₁ : a₁ ∈ Icc (0 : ℝ) b := hI ⟨le_rfl, by linarith⟩
  have hab : a₁ + Δ ∈ Icc (0 : ℝ) b := hI ⟨by linarith, le_rfl⟩
  have hbridge := KineticRiesz.Impl.LaneK.X7gGP5a.velocity_bridge hs0 hsd hc₀ hf0 hb hf hΦ
    ha₁.1 (by linarith : a₁ ≤ a₁ + Δ) hab.2 z₀
  -- notation
  set I : Set ℝ := Icc a₁ (a₁ + Δ) with hIdef
  set g : ℝ → Phase d → ℝ≥0∞ := fun t z =>
    ENNReal.ofReal (‖rieszForce s ((Φ t z).1 - (Φ t z₀).1)‖ * f₀ z) with hgdef
  set gp : ℝ → Phase d → ℝ≥0∞ := fun t z => g (KineticRiesz.Impl.LaneK.X7gJoint.pr b hb t) z with hgpdef
  set mn : Phase d → ℝ := fun z => min ‖(Φ a₁ z).2‖ ‖(Φ a₁ z).2 - (Φ a₁ z₀).2‖ with hmn
  set S : Set (Phase d) := {z | mn z < 4} with hSdef
  set G : ℕ → Set (Phase d) := fun k => {z | 4 * 2 ^ k ≤ mn z ∧ mn z < 2 * (4 * 2 ^ k)} with hGdef
  have hcover : ∀ t, ∫⁻ z, g t z ≤ (∫⁻ z in S, g t z) + ∑' k, ∫⁻ z in G k, g t z := by
    intro t
    have hsub : (univ : Set (Phase d)) ⊆ S ∪ ⋃ k, G k := by
      intro z _
      rcases cover_aux (le_min (norm_nonneg _) (norm_nonneg _) : 0 ≤ mn z) with h | ⟨k, hk1, hk2⟩
      · exact Or.inl h
      · exact Or.inr (mem_iUnion.2 ⟨k, hk1, hk2⟩)
    calc ∫⁻ z, g t z = ∫⁻ z in univ, g t z := (setLIntegral_univ _).symm
      _ ≤ ∫⁻ z in S ∪ ⋃ k, G k, g t z := lintegral_mono_set hsub
      _ ≤ (∫⁻ z in S, g t z) + ∫⁻ z in ⋃ k, G k, g t z := lintegral_union_le _ _ _
      _ ≤ (∫⁻ z in S, g t z) + ∑' k, ∫⁻ z in G k, g t z := by
        gcongr
        exact lintegral_iUnion_le _ _
  have hrew : ∀ t ∈ I, ((∫⁻ z in S, g t z) + ∑' k, ∫⁻ z in G k, g t z) =
      ((∫⁻ z in S, gp t z) + ∑' k, ∫⁻ z in G k, gp t z) := by
    intro t ht
    have h1 := KineticRiesz.Impl.LaneK.X7gJoint.lintegral_group_pr (s := s) (f₀ := f₀) (Φ := Φ)
      hb z₀ S (hI ht)
    have h2 : ∑' k, ∫⁻ z in G k, g t z = ∑' k, ∫⁻ z in G k, gp t z :=
      tsum_congr fun k => KineticRiesz.Impl.LaneK.X7gJoint.lintegral_group_pr (s := s)
        (f₀ := f₀) (Φ := Φ) hb z₀ (G k) (hI ht)
    exact congrArg₂ (· + ·) h1 h2
  have hmeas : ∀ G' : Set (Phase d), Measurable (fun t => ∫⁻ z in G', gp t z) := fun G' =>
    KineticRiesz.Impl.LaneK.X7gJoint.measurable_group_time hs hb hf hΦ z₀ G'
  have hcongr : ∀ G' : Set (Phase d), ∫⁻ t in I, ∫⁻ z in G', gp t z = ∫⁻ t in I, ∫⁻ z in G', g t z :=
    fun G' => setLIntegral_congr_fun measurableSet_Icc fun t ht =>
      (KineticRiesz.Impl.LaneK.X7gJoint.lintegral_group_pr (s := s) (f₀ := f₀) (Φ := Φ)
        hb z₀ G' (hI ht)).symm
  have h1 : ∫⁻ t in I, ∫⁻ z, g t z ≤
      ∫⁻ t in I, ((∫⁻ z in S, gp t z) + ∑' k, ∫⁻ z in G k, gp t z) :=
    setLIntegral_mono' measurableSet_Icc fun t ht => (hcover t).trans_eq (hrew t ht)
  have h2 : ∫⁻ t in I, ((∫⁻ z in S, gp t z) + ∑' k, ∫⁻ z in G k, gp t z) =
      (∫⁻ t in I, ∫⁻ z in S, gp t z) + ∑' k, ∫⁻ t in I, ∫⁻ z in G k, gp t z := by
    rw [lintegral_add_left (hmeas S),
      lintegral_tsum (fun k => (hmeas (G k)).aemeasurable)]
  -- bounds from GP.4c
  have hCnn : 0 ≤ |C| := abs_nonneg C
  have hS : ∫⁻ t in I, ∫⁻ z in S, gp t z ≤ ENNReal.ofReal (|C| * Δ) := by
    rw [hcongr S]
    exact (hCW 4 le_rfl).2.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) hΔ))
  set x : ℕ → ℝ := fun k => (Δ * (min (4 * 2 ^ k : ℝ) A) ^ d) ^ σ * (4 * 2 ^ k : ℝ) ^ (-3 + 3 * σ)
    with hxdef
  have hx0 : ∀ k, 0 ≤ x k := fun k => by
    have h4 : (0 : ℝ) ≤ 4 * 2 ^ k := by positivity
    exact mul_nonneg
      (Real.rpow_nonneg (mul_nonneg hΔ (pow_nonneg (le_min h4 (by linarith)) d)) _)
      (Real.rpow_nonneg h4 _)
  obtain ⟨hsum, hKle⟩ := hK Δ A hΔ (by linarith)
  have hG' : ∀ k, ∫⁻ t in I, ∫⁻ z in G k, gp t z ≤ ENNReal.ofReal (|C| * x k) := fun k => by
    rw [hcongr (G k)]
    refine (hCW (4 * 2 ^ k) (by have := one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 2); linarith)).1.trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (hx0 k)
  have hsumE : ∑' k, ∫⁻ t in I, ∫⁻ z in G k, gp t z ≤
      ENNReal.ofReal (|C| * (K * Δ ^ σ * A ^ σ)) := by
    calc ∑' k, ∫⁻ t in I, ∫⁻ z in G k, gp t z ≤ ∑' k, ENNReal.ofReal (|C| * x k) :=
          ENNReal.tsum_le_tsum hG'
      _ = ENNReal.ofReal (∑' k, |C| * x k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hCnn (hx0 k))
            (by exact hsum.mul_left _)).symm
      _ = ENNReal.ofReal (|C| * ∑' k, x k) := by rw [tsum_mul_left]
      _ ≤ ENNReal.ofReal (|C| * (K * Δ ^ σ * A ^ σ)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hKle hCnn)
  have hfinal : ENNReal.ofReal ‖(Φ (a₁ + Δ) z₀).2 - (Φ a₁ z₀).2‖ ≤
      ENNReal.ofReal (|C| * Δ) + ENNReal.ofReal (|C| * (K * Δ ^ σ * A ^ σ)) :=
    hbridge.trans (h1.trans (h2.le.trans (add_le_add hS hsumE)))
  have hp : 0 ≤ Δ ^ σ * A ^ σ :=
    mul_nonneg (Real.rpow_nonneg hΔ _) (Real.rpow_nonneg (by linarith) _)
  have hr1 : 0 ≤ |C| * Δ := mul_nonneg hCnn hΔ
  have hr2 : 0 ≤ |C| * (K * Δ ^ σ * A ^ σ) :=
    mul_nonneg hCnn (by
      have := mul_nonneg hK0 hp
      linarith [mul_assoc K (Δ ^ σ) (A ^ σ)])
  rw [← ENNReal.ofReal_add hr1 hr2] at hfinal
  have hle := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hr1 hr2)).1 hfinal
  have e : |C| * (1 + K) * (Δ + Δ ^ σ * A ^ σ) =
      |C| * Δ + |C| * (K * Δ ^ σ * A ^ σ) + (|C| * (Δ ^ σ * A ^ σ) + |C| * K * Δ) := by ring
  have hn1 : 0 ≤ |C| * (Δ ^ σ * A ^ σ) := mul_nonneg hCnn hp
  have hn2 : 0 ≤ |C| * K * Δ := mul_nonneg (mul_nonneg hCnn hK0) hΔ
  rw [e]
  linarith

end KineticRiesz.Impl.LaneI.X7gGP5b
