module

public import KineticRiesz.Frozen.LaneF.CompField
public import KineticRiesz.Impl.LaneF.FieldUnif

/-!
# lem:est LE-8g (lane AH, helper for lane A): `C⁰` contraction of the Picard map

Proves `le8g_contract` (statement byte-copied from Workers/A/shared/LE8g_contract.lean.txt, sha256 057099be, NO added
hypothesis) as `le8g_contract_holds`.  The `0 ≤ f₀` amendment offered by the coordinator is not used:
`densMeas = withDensity ofReal`, so the field of a density is the integral against `max (f₀ ∘ Y) 0`
(`FieldUnif.integral_densMeas_kernel`), and `|max a 0 - max b 0| ≤ |a - b|`.
* `back_src`: backward Gronwall with an exponential source.  For `f σ = γ₁ (t - σ) - γ₂ (t - σ)` the comparison
  function `c (e^{Kσ} - e^{-bσ}) + ε e^{(K+1)σ}`, `c = a e^{bt}/(K + b)`, is a strict fence (Mathlib
  `image_norm_le_of_norm_deriv_right_lt_deriv_boundary`), and `ε → 0`.
* `species_gap`: the phase field `(v, G u x)` is `(1 + L)`-Lipschitz with gap `‖G - G'‖ ≤ a e^{bu}`, so
  `‖Y t 0 y - Y' t 0 y‖ ≤ e^{(1+L)T} a e^{bt} / b`.
* `field_diff_le`: the gap of two density fields is `E * fieldConst` for a sup gap `E` of the densities.
-/

set_option autoImplicit false

@[expose] public section

open Set
open scoped NNReal

namespace KineticRiesz.Impl.LaneAH.LemEstContract

theorem hasDerivAt_exp_mul (k σ : ℝ) :
    HasDerivAt (fun σ : ℝ => Real.exp (k * σ)) (k * Real.exp (k * σ)) σ := by
  have := ((hasDerivAt_id σ).const_mul k).exp
  simpa [mul_comm] using this

/-- **Backward Gronwall with an exponential source.** Two trajectories of fields `V`, `V'` on `[0,t]`
that agree at time `t`, with `V u` `K`-Lipschitz and `‖V u - V' u‖ ≤ a e^{b u}`, satisfy
`‖γ₁ 0 - γ₂ 0‖ ≤ a e^{b t} e^{K t} / (K + b)`. -/
theorem back_src {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {V V' : ℝ → X → X}
    {K : ℝ≥0} {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 < b)
    (hV : ∀ u ∈ Icc 0 t, LipschitzWith K (V u))
    (hVV : ∀ u ∈ Icc 0 t, ∀ x, ‖V u x - V' u x‖ ≤ a * Real.exp (b * u))
    {γ₁ γ₂ : ℝ → X} (h₁ : ∀ u ∈ Icc 0 t, HasDerivWithinAt γ₁ (V u (γ₁ u)) (Icc 0 t) u)
    (h₂ : ∀ u ∈ Icc 0 t, HasDerivWithinAt γ₂ (V' u (γ₂ u)) (Icc 0 t) u) (h0 : γ₁ t = γ₂ t) :
    ‖γ₁ 0 - γ₂ 0‖ ≤ a * Real.exp (b * t) * Real.exp (K * t) / (K + b) := by
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have hKb : 0 < (K : ℝ) + b := by linarith
  set c : ℝ := a * Real.exp (b * t) / (K + b) with hc
  have hc0 : 0 ≤ c := div_nonneg (mul_nonneg ha (Real.exp_pos _).le) hKb.le
  have hcK : a * Real.exp (b * t) = c * (K + b) := by rw [hc]; field_simp
  have hmap : MapsTo (fun σ : ℝ => t - σ) (Icc 0 t) (Icc 0 t) := fun σ hσ =>
    ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have hder : ∀ {γ : ℝ → X} {W : ℝ → X → X}, (∀ u ∈ Icc 0 t, HasDerivWithinAt γ (W u (γ u)) (Icc 0 t) u) →
      ∀ σ ∈ Icc (0 : ℝ) t, HasDerivWithinAt (fun σ => γ (t - σ)) (-W (t - σ) (γ (t - σ))) (Icc 0 t) σ :=
    fun {γ W} hγ σ hσ => by
      have h1 := (hγ (t - σ) (hmap hσ)).scomp σ
        (((hasDerivAt_id σ).const_sub t).hasDerivWithinAt) hmap
      simpa [Function.comp_def] using h1
  set f : ℝ → X := fun σ => γ₁ (t - σ) - γ₂ (t - σ) with hf
  set f' : ℝ → X := fun σ => -V (t - σ) (γ₁ (t - σ)) - -V' (t - σ) (γ₂ (t - σ)) with hf'
  have hfd : ∀ σ ∈ Icc (0 : ℝ) t, HasDerivWithinAt f (f' σ) (Icc 0 t) σ := fun σ hσ =>
    (hder h₁ σ hσ).sub (hder h₂ σ hσ)
  have hbound : ∀ σ ∈ Icc (0 : ℝ) t,
      ‖f' σ‖ ≤ K * ‖f σ‖ + a * Real.exp (b * t) * Real.exp ((-b) * σ) := by
    intro σ hσ
    have hu : t - σ ∈ Icc (0 : ℝ) t := hmap hσ
    set p := γ₁ (t - σ)
    set q := γ₂ (t - σ)
    have e : f' σ = (V (t - σ) q - V (t - σ) p) + (V' (t - σ) q - V (t - σ) q) := by
      simp only [hf']; abel
    have h1 : ‖V (t - σ) q - V (t - σ) p‖ ≤ K * ‖f σ‖ := by
      have := (hV _ hu).dist_le_mul q p
      rw [dist_eq_norm, dist_eq_norm] at this
      refine this.trans (le_of_eq ?_)
      rw [norm_sub_rev q p]
    have h2 : ‖V' (t - σ) q - V (t - σ) q‖ ≤ a * Real.exp (b * t) * Real.exp ((-b) * σ) := by
      rw [norm_sub_rev]
      refine (hVV _ hu q).trans (le_of_eq ?_)
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have key : ∀ ε : ℝ, 0 < ε → ‖f t‖ ≤ c * (Real.exp (K * t) - Real.exp ((-b) * t)) +
      ε * Real.exp ((K + 1) * t) := by
    intro ε hε
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary (f := f) (f' := f')
      (B := fun σ => c * (Real.exp (K * σ) - Real.exp ((-b) * σ)) + ε * Real.exp ((K + 1) * σ))
      (B' := fun σ => c * (K * Real.exp (K * σ) - (-b) * Real.exp ((-b) * σ)) +
        ε * ((K + 1) * Real.exp ((K + 1) * σ)))
      (fun σ hσ => (hfd σ hσ).continuousWithinAt)
      (fun σ hσ => (hfd σ (Ico_subset_Icc_self hσ)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hσ))
      ?_ (fun σ => ?_) (fun σ hσ hEq => ?_) ⟨ht, le_rfl⟩
    · have : f 0 = 0 := by simp [hf, h0]
      rw [this, norm_zero]
      simp only [mul_zero, Real.exp_zero, sub_self, zero_add]
      simpa using hε.le
    · exact (((hasDerivAt_exp_mul K σ).sub (hasDerivAt_exp_mul (-b) σ)).const_mul c).add
        ((hasDerivAt_exp_mul (K + 1) σ).const_mul ε)
    · have h1 := hbound σ (Ico_subset_Icc_self hσ)
      rw [hEq] at h1
      have h3 := mul_pos hε (Real.exp_pos ((K + 1) * σ))
      have e2 : a * Real.exp (b * t) * Real.exp ((-b) * σ) =
          c * (K + b) * Real.exp ((-b) * σ) := by rw [hcK]
      refine lt_of_le_of_lt h1 ?_
      rw [e2]
      nlinarith [h3, hK0]
  have hfin : ‖f t‖ ≤ c * (Real.exp (K * t) - Real.exp ((-b) * t)) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key (ε / Real.exp ((K + 1) * t)) (div_pos hε (Real.exp_pos _))
    rwa [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at this
  have hft : f t = γ₁ 0 - γ₂ 0 := by simp [hf]
  rw [hft] at hfin
  refine hfin.trans ?_
  have : 0 ≤ c * Real.exp ((-b) * t) := mul_nonneg hc0 (Real.exp_pos _).le
  have e3 : a * Real.exp (b * t) * Real.exp (K * t) / (K + b) = c * Real.exp (K * t) := by
    rw [hc]; ring
  rw [e3]
  nlinarith [this]

section Main

open MeasureTheory
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

variable {d : ℕ}

/-- Gap of the densities' fields through the gap of the densities. -/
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

/-- Pointwise gap of the backward maps `Y_{t,0}` for two fields with an exponentially growing gap. -/
theorem species_gap {G G' : ℝ → Pos d → Pos d} {Y Y' : ℝ → ℝ → Phase d → Phase d} {T : ℝ}
    {L : ℝ≥0} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hid : ∀ t ∈ Icc (0 : ℝ) T, Y t t = id) (hid' : ∀ t ∈ Icc (0 : ℝ) T, Y' t t = id)
    (hder : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u' => Y t u' z) ((Y t u z).2, G u (Y t u z).1) (Icc 0 T) u)
    (hder' : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u' => Y' t u' z) ((Y' t u z).2, G' u (Y' t u z).1) (Icc 0 T) u)
    (hLip : ∀ u ∈ Icc (0 : ℝ) T, LipschitzWith L (G u))
    (hgap : ∀ u ∈ Icc (0 : ℝ) T, ∀ x, ‖G u x - G' u x‖ ≤ a * Real.exp (b * u)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ y, ‖Y t 0 y - Y' t 0 y‖ ≤
      Real.exp ((1 + L) * T) * (a * Real.exp (b * t) / b) := by
  intro t ht y
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hsub : ∀ u ∈ Icc (0 : ℝ) t, u ∈ Icc (0 : ℝ) T := fun u hu => ⟨hu.1, hu.2.trans ht.2⟩
  have hV : ∀ u ∈ Icc (0 : ℝ) t, LipschitzWith (1 + L) (fun p : Phase d => (p.2, G u p.1)) :=
    fun u hu =>
      (LipschitzWith.prod_snd.prodMk ((hLip u (hsub u hu)).comp LipschitzWith.prod_fst)).weaken
        (max_le le_self_add (by rw [mul_one]; exact le_add_self))
  have hVV : ∀ u ∈ Icc (0 : ℝ) t, ∀ p : Phase d,
      ‖((p.2, G u p.1) : Phase d) - (p.2, G' u p.1)‖ ≤ a * Real.exp (b * u) := fun u hu p => by
    rw [Prod.mk_sub_mk, sub_self, norm_prod_le_iff]
    exact ⟨by simpa using mul_nonneg ha (Real.exp_pos (b * u)).le, hgap u (hsub u hu) p.1⟩
  have h1 : ∀ u ∈ Icc (0 : ℝ) t, HasDerivWithinAt (fun u' => Y t u' y)
      ((fun (u : ℝ) (p : Phase d) => (p.2, G u p.1)) u (Y t u y)) (Icc 0 t) u := fun u hu =>
    (hder y t ht u (hsub u hu)).mono (Icc_subset_Icc_right ht.2)
  have h2 : ∀ u ∈ Icc (0 : ℝ) t, HasDerivWithinAt (fun u' => Y' t u' y)
      ((fun (u : ℝ) (p : Phase d) => (p.2, G' u p.1)) u (Y' t u y)) (Icc 0 t) u := fun u hu =>
    (hder' y t ht u (hsub u hu)).mono (Icc_subset_Icc_right ht.2)
  have h0 : Y t t y = Y' t t y := by
    rw [hid t ht, hid' t ht]
  have hmain := back_src (V := fun u (p : Phase d) => (p.2, G u p.1))
    (V' := fun u (p : Phase d) => (p.2, G' u p.1)) (K := 1 + L) ht.1 ha hb hV
    (fun u hu p => hVV u hu p) h1 h2 h0
  have hK : (((1 + L : ℝ≥0)) : ℝ) = 1 + L := by push_cast; ring
  rw [hK] at hmain
  refine hmain.trans ?_
  have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
  have hnum : a * Real.exp (b * t) * Real.exp ((1 + L) * t) ≤
      a * Real.exp (b * t) * Real.exp ((1 + L) * T) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 (by linarith)))
      (mul_nonneg ha (Real.exp_pos _).le)
  have hn0 : 0 ≤ a * Real.exp (b * t) * Real.exp ((1 + L) * T) :=
    mul_nonneg (mul_nonneg ha (Real.exp_pos _).le) (Real.exp_pos _).le
  calc a * Real.exp (b * t) * Real.exp ((1 + L) * t) / (1 + L + b)
      ≤ a * Real.exp (b * t) * Real.exp ((1 + L) * T) / (1 + L + b) :=
        div_le_div_of_nonneg_right hnum (by linarith)
    _ ≤ a * Real.exp (b * t) * Real.exp ((1 + L) * T) / b :=
        div_le_div_of_nonneg_left hn0 hb (by linarith)
    _ = Real.exp ((1 + L) * T) * (a * Real.exp (b * t) / b) := by ring

end Main

end KineticRiesz.Impl.LaneAH.LemEstContract

open Set MeasureTheory
open scoped NNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

def le8g_contract : Prop :=
  ∀ (d n : ℕ) (s : ℝ), 1 ≤ d → 0 ≤ s → s + 1 < d →
  ∀ (f₀ : Phase d → ℝ) (ω : Fin n → ℝ) (G G' : Fin n → ℝ → Pos d → Pos d)
    (Y Y' : Fin n → ℝ → ℝ → Phase d → Phase d) (T : ℝ) (L Λ : ℝ≥0) (Af R a b : ℝ),
    0 ≤ a → 0 < b → Measurable f₀ → (∀ z, |f₀ z| ≤ Af) → LipschitzWith Λ f₀ →
    -- flow clauses of Y for G (as in LE-8c)
    (∀ i, ∀ t ∈ Icc (0 : ℝ) T, Y i t t = id) →
    (∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, ∀ w ∈ Icc (0 : ℝ) T, Y i u w ∘ Y i t u = Y i t w) →
    (∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, Continuous (Y i t u)) →
    (∀ i z, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u' => Y i t u' z) ((Y i t u z).2, G i u (Y i t u z).1) (Icc 0 T) u) →
    -- flow clauses of Y' for G'
    (∀ i, ∀ t ∈ Icc (0 : ℝ) T, Y' i t t = id) →
    (∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, ∀ w ∈ Icc (0 : ℝ) T, Y' i u w ∘ Y' i t u = Y' i t w) →
    (∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, Continuous (Y' i t u)) →
    (∀ i z, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u' => Y' i t u' z) ((Y' i t u z).2, G' i u (Y' i t u z).1) (Icc 0 T) u) →
    -- Lipschitz field, exponential field gap, common support radius of the densities
    (∀ i, ∀ u ∈ Icc (0 : ℝ) T, LipschitzWith L (G i u)) →
    (∀ i, ∀ u ∈ Icc (0 : ℝ) T, ∀ x, ‖G i u x - G' i u x‖ ≤ a * Real.exp (b * u)) →
    (∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ y, f₀ (Y i t 0 y) ≠ 0 → ‖y‖ ≤ R) →
    (∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ y, f₀ (Y' i t 0 y) ≠ 0 → ‖y‖ ≤ R) →
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      ‖compField s f₀ ω Y t x - compField s f₀ ω Y' t x‖ ≤
        (∑ j, |ω j|) * ((Λ * fieldConst d s R) * (Real.exp ((1 + L) * T) * (a * Real.exp (b * t) / b)))

/-- **LE-8g.** `C⁰` contraction of the Picard map in the exponential-envelope form. -/
theorem le8g_contract_holds : le8g_contract := by
  intro d n s hd hs hsd f₀ ω G G' Y Y' T L Λ Af R a b ha hb hmeas hAf hΛ hid1 _ hcont1 hder1
    hid2 _ hcont2 hder2 hLip hgap hR1 hR2 t ht x
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hgapY := fun i => KineticRiesz.Impl.LaneAH.LemEstContract.species_gap ha hb (hid1 i) (hid2 i)
    (hder1 i) (hder2 i) (hLip i) (hgap i)
  set E₀ : ℝ := Real.exp ((1 + L) * T) * (a * Real.exp (b * t) / b) with hE₀
  have hspecies : ∀ j, ‖∫ y, rieszForce s (x - y.1) ∂(densMeas (compDens f₀ Y j t)) -
      ∫ y, rieszForce s (x - y.1) ∂(densMeas (compDens f₀ Y' j t))‖ ≤
      (Λ * E₀) * fieldConst d s R := fun j => by
    refine KineticRiesz.Impl.LaneAH.LemEstContract.field_diff_le hd hs hsd (Af := Af) (E := Λ * E₀)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ x
    · exact hmeas.comp (hcont1 j t ht 0 h0).measurable
    · exact hmeas.comp (hcont2 j t ht 0 h0).measurable
    · exact fun y => hAf _
    · exact fun y => hAf _
    · intro y
      have h1 := hΛ.dist_le_mul (Y j t 0 y) (Y' j t 0 y)
      rw [Real.dist_eq, dist_eq_norm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hgapY j t ht y) Λ.coe_nonneg)
    · exact fun y hy => hR1 j t ht y hy
    · exact fun y hy => hR2 j t ht y hy
  unfold compField
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ j, (ω j • ∫ y, rieszForce s (x - y.1) ∂(densMeas (compDens f₀ Y j t)) -
          ω j • ∫ y, rieszForce s (x - y.1) ∂(densMeas (compDens f₀ Y' j t)))‖
      ≤ ∑ j, ‖ω j • ∫ y, rieszForce s (x - y.1) ∂(densMeas (compDens f₀ Y j t)) -
          ω j • ∫ y, rieszForce s (x - y.1) ∂(densMeas (compDens f₀ Y' j t))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j, |ω j| * ((Λ * E₀) * fieldConst d s R) := Finset.sum_le_sum fun j _ => by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hspecies j) (abs_nonneg _)
    _ = (∑ j, |ω j|) * ((Λ * fieldConst d s R) * (Real.exp ((1 + L) * T) *
          (a * Real.exp (b * t) / b))) := by
        rw [← Finset.sum_mul, hE₀]; ring
