import Mathlib
import TerminalFieldCoulomb.Frozen.IsC1VlasovPoissonSolution
import TerminalFieldCoulomb.Frozen.HasLocallyBoundedSupport
import TerminalFieldCoulomb.Glassey.Classical.SolutionRegularity

/-!
# Uniqueness of `C¹` Vlasov–Poisson solutions with locally bounded support

supporting estimate `g_uniqueness` (Glassey Thm 4.1.1, uniqueness clause; SOURCE_GAP: not proved in the
source). Route: both solutions are constant along their own characteristics; the characteristic
fields are Lipschitz in `x`; the difference of the fields is controlled by the sup of the
difference of the densities; a Grönwall bound on the difference of the backward characteristics
over a short window of fixed length `h` gives `sup |F - G| ≤ ½ sup |F - G|` on the window, and
the windows are stepped through `[0, T]`.

The result holds for every coupling constant `c`, in particular `c = 1/(4π)` (eq. (4.1)).
-/

namespace TerminalFieldCoulomb.Glassey

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal

theorem norm_zero_phase (v : Space) : ‖phase 0 v‖ = ‖v‖ :=
  WithLp.norm_toLp_snd (p := 2) (α := Space) (y := v)

theorem charField_sub (E₁ E₂ : ℝ → Space → Space) (s : ℝ) (y : Phase) :
    charField E₁ s y - charField E₂ s y = phase 0 (E₁ s y.pos - E₂ s y.pos) := by
  simp only [charField, phase_sub, sub_self]

/-- Uniqueness on `[0, T]` for two `C¹` solutions with support in `‖x‖, ‖v‖ ≤ R` on `[0, T]`. -/
theorem eq_of_isC1Bounded (c : ℝ) {F G : ℝ → Phase → ℝ} {T R : ℝ} (hT : 0 ≤ T)
    (hF : IsC1Bounded F T R) (hG : IsC1Bounded G T R)
    (hFeq : ∀ t ∈ Icc 0 T, ∀ x v, fderivWithin ℝ (fun p : ℝ × Phase => F p.1 p.2)
      (Ici 0 ×ˢ univ) (t, phase x v) (1, phase v (c • coulombField F t x)) = 0)
    (hGeq : ∀ t ∈ Icc 0 T, ∀ x v, fderivWithin ℝ (fun p : ℝ × Phase => G p.1 p.2)
      (Ici 0 ×ˢ univ) (t, phase x v) (1, phase v (c • coulombField G t x)) = 0)
    (h0 : F 0 = G 0) : ∀ t ∈ Icc 0 T, F t = G t := by
  -- characteristic flows
  set bF := (hF.isLipSpaceField_clampField hT c).isLipField
  set bG := (hG.isLipSpaceField_clampField hT c).isLipField
  have hconst : ∀ {u : ℝ → Phase → ℝ} (hu : IsC1Bounded u T R)
      (_ : ∀ t ∈ Icc 0 T, ∀ x v, fderivWithin ℝ (fun p : ℝ × Phase => u p.1 p.2)
        (Ici 0 ×ˢ univ) (t, phase x v) (1, phase v (c • coulombField u t x)) = 0),
      ∀ r ∈ Icc 0 T, ∀ z, ∀ s ∈ Icc 0 T,
        u s ((hu.isLipSpaceField_clampField hT c).isLipField.flow r z s) = u r z := by
    intro u hu hueq r hr z s hs
    refine transport_const hu.contDiffOn _ (fun t ht z => ?_) hr z s hs
    have := hueq t ht z.pos z.vel
    simp only [charField, clampField_of_mem ht]
    exact this
  -- constants
  obtain ⟨MF, hMF0, hMF⟩ := hF.exists_bound
  obtain ⟨MG, hMG0, hMG⟩ := hG.exists_bound
  obtain ⟨Λ, hΛ0, hΛ⟩ := hF.exists_lipschitz
  obtain ⟨K, hK⟩ := bF.exists_lipschitz_Icc 0 T
  set C₁ := cBallVol R * kernelConst (R + 1) with hC₁
  have hC₁0 : 0 ≤ C₁ := mul_nonneg (cBallVol_nonneg R) (kernelConst_nonneg _)
  set A := Λ * (|c| * C₁) * Real.exp (K * T) with hA
  have hA0 : 0 ≤ A := by positivity
  set h := 1 / (2 * (A + 1)) with hh
  have hh0 : 0 < h := by positivity
  have hAh : A * h ≤ 1 / 2 := by
    rw [hh, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- one contraction step on a window `[t₁, t₁ + h] ∩ [0, T]`
  have step : ∀ t₁ ∈ Icc 0 T, F t₁ = G t₁ → ∀ η, 0 ≤ η →
      (∀ r ∈ Icc t₁ (t₁ + h) ∩ Icc 0 T, ∀ z, |F r z - G r z| ≤ η) →
      ∀ r ∈ Icc t₁ (t₁ + h) ∩ Icc 0 T, ∀ z, |F r z - G r z| ≤ η / 2 := by
    intro t₁ ht₁ hFG η hη0 hη r hr z
    set γF := bF.flow r z
    set γG := bG.flow r z
    have e1 : F r z = F t₁ (γF t₁) := (hconst hF hFeq r hr.2 z t₁ ht₁).symm
    have e2 : G r z = F t₁ (γG t₁) := by
      rw [hFG]; exact (hconst hG hGeq r hr.2 z t₁ ht₁).symm
    have hsub : Icc t₁ r ⊆ Icc t₁ (t₁ + h) ∩ Icc 0 T := fun s hs =>
      ⟨⟨hs.1, hs.2.trans hr.1.2⟩, ⟨ht₁.1.trans hs.1, hs.2.trans hr.2.2⟩⟩
    have hgr := norm_le_gronwallBound_Icc (γ := fun s => γF s - γG s)
      (γ' := fun s => charField (clampField c F T) s (γF s) -
        charField (clampField c G T) s (γG s))
      (δ := 0) (K := K) (ε := |c| * C₁ * η) (a := t₁) (b := r) (t₀ := r)
      ⟨hr.1.1, le_rfl⟩
      (fun s _ => ((bF.hasDerivAt_flow r z s).sub (bG.hasDerivAt_flow r z s)).hasDerivWithinAt)
      (by simp [γF, γG])
      (fun s hs => by
        have hs' := hsub hs
        have e : charField (clampField c F T) s (γF s) - charField (clampField c G T) s (γG s) =
            (charField (clampField c F T) s (γF s) - charField (clampField c F T) s (γG s)) +
              (charField (clampField c F T) s (γG s) -
                charField (clampField c G T) s (γG s)) := by abel
        rw [e]
        have h1 : ‖charField (clampField c F T) s (γF s) -
            charField (clampField c F T) s (γG s)‖ ≤ K * ‖γF s - γG s‖ := by
          have := (hK s hs'.2).dist_le_mul (γF s) (γG s)
          rwa [dist_eq_norm, dist_eq_norm] at this
        have h2 : ‖charField (clampField c F T) s (γG s) -
            charField (clampField c G T) s (γG s)‖ ≤ |c| * C₁ * η := by
          rw [charField_sub, norm_zero_phase, clampField_of_mem hs'.2,
            clampField_of_mem hs'.2, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
          have := field_diff_le hF hG hs'.2 hs'.2 (hη s hs') (γG s).pos
          calc _ ≤ η * cBallVol R * kernelConst (R + 1) := this
            _ = C₁ * η := by rw [hC₁]; ring
        exact (norm_add_le _ _).trans (add_le_add h1 h2)) t₁ ⟨le_rfl, hr.1.1⟩
    have hb := gronwallBound_le_mul_exp (δ := 0) (x := |t₁ - r|)
      (mul_nonneg (mul_nonneg (abs_nonneg c) hC₁0) hη0) K.2
    have habs : |t₁ - r| ≤ h := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hr.1.1])]; linarith [hr.1.2]
    have habsT : |t₁ - r| ≤ T := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hr.1.1])]; linarith [hr.2.2, ht₁.1]
    have hw : ‖γF t₁ - γG t₁‖ ≤ |c| * C₁ * η * h * Real.exp (K * T) := by
      refine hgr.trans (hb.trans ?_)
      rw [zero_add]
      have hexp : Real.exp (K * |t₁ - r|) ≤ Real.exp (K * T) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left habsT K.2)
      have : 0 ≤ |c| * C₁ * η := by positivity
      calc |c| * C₁ * η * |t₁ - r| * Real.exp (K * |t₁ - r|)
          ≤ |c| * C₁ * η * h * Real.exp (K * T) := by gcongr
        _ = _ := rfl
    rw [e1, e2]
    calc |F t₁ (γF t₁) - F t₁ (γG t₁)| ≤ Λ * ‖γF t₁ - γG t₁‖ := hΛ t₁ ht₁ _ _
      _ ≤ Λ * (|c| * C₁ * η * h * Real.exp (K * T)) := mul_le_mul_of_nonneg_left hw hΛ0
      _ = (A * h) * η := by rw [hA]; ring
      _ ≤ 1 / 2 * η := mul_le_mul_of_nonneg_right hAh hη0
      _ = η / 2 := by ring
  -- iterate the contraction
  have window : ∀ t₁ ∈ Icc 0 T, F t₁ = G t₁ → ∀ r ∈ Icc t₁ (t₁ + h) ∩ Icc 0 T, F r = G r := by
    intro t₁ ht₁ hFG
    have hn : ∀ n : ℕ, ∀ r ∈ Icc t₁ (t₁ + h) ∩ Icc 0 T, ∀ z,
        |F r z - G r z| ≤ (MF + MG) / 2 ^ n := by
      intro n
      induction n with
      | zero =>
        intro r hr z
        rw [pow_zero, div_one]
        exact (abs_sub _ _).trans (add_le_add (hMF r hr.2 z) (hMG r hr.2 z))
      | succ n ih =>
        have := step t₁ ht₁ hFG ((MF + MG) / 2 ^ n) (by positivity) ih
        intro r hr z
        rw [pow_succ, ← div_div]
        exact this r hr z
    intro r hr
    funext z
    by_contra hne
    have hpos : 0 < |F r z - G r z| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one (show 0 < |F r z - G r z| / (MF + MG + 1) by
      positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
    have h1 := hn n r hr z
    have h2 : (MF + MG) / 2 ^ n < |F r z - G r z| := by
      have key : (1 / 2 : ℝ) ^ n * (MF + MG + 1) < |F r z - G r z| := by
        rwa [lt_div_iff₀ (by positivity)] at hn'
      have h4 : (MF + MG) / 2 ^ n ≤ (1 / 2 : ℝ) ^ n * (MF + MG + 1) := by
        rw [one_div_pow, div_mul_eq_mul_div, one_mul]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    linarith
  -- step through `[0, T]`
  have hk : ∀ k : ℕ, ∀ t ∈ Icc 0 T, t ≤ k * h → F t = G t := by
    intro k
    induction k with
    | zero =>
      intro t ht hkt
      have : t = 0 := le_antisymm (by simpa using hkt) ht.1
      rw [this]; exact h0
    | succ k ih =>
      intro t ht hkt
      by_cases hle : t ≤ k * h
      · exact ih t ht hle
      · push Not at hle
        have hk0 : 0 ≤ (k : ℝ) * h := by positivity
        have ht₁ : (k : ℝ) * h ∈ Icc 0 T := ⟨hk0, hle.le.trans ht.2⟩
        refine window _ ht₁ (ih _ ht₁ le_rfl) t ⟨⟨hle.le, ?_⟩, ht⟩
        push_cast at hkt; linarith
  intro t ht
  obtain ⟨k, hk'⟩ := exists_nat_ge (T / h)
  refine hk k t ht ?_
  rw [div_le_iff₀ hh0] at hk'
  linarith [ht.2]

/-- **Uniqueness (supporting estimate `g_uniqueness`).** Two `C¹` solutions of the Vlasov–Poisson system
(frozen form, any coupling constant `c`) with the same initial datum and locally bounded
phase-space support coincide for all `t ≥ 0`. -/
theorem vp_uniqueness (c : ℝ) (F₀ : Phase → ℝ) {F G : ℝ → Phase → ℝ}
    (hF : IsC1VlasovPoissonSolution c F₀ F) (hFs : HasLocallyBoundedSupport F)
    (hG : IsC1VlasovPoissonSolution c F₀ G) (hGs : HasLocallyBoundedSupport G) :
    ∀ t, 0 ≤ t → G t = F t := by
  intro t ht
  obtain ⟨RF, hRF⟩ := hFs t
  obtain ⟨RG, hRG⟩ := hGs t
  set R := max RF RG
  have hBF : IsC1Bounded F t R := ⟨hF.1, fun s hs x v hne => by
    have := hRF s hs x v hne
    exact ⟨this.1.trans (le_max_left _ _), this.2.trans (le_max_left _ _)⟩⟩
  have hBG : IsC1Bounded G t R := ⟨hG.1, fun s hs x v hne => by
    have := hRG s hs x v hne
    exact ⟨this.1.trans (le_max_right _ _), this.2.trans (le_max_right _ _)⟩⟩
  have h0 : F 0 = G 0 := by rw [hF.2.1, hG.2.1]
  exact (eq_of_isC1Bounded c ht hBF hBG (fun s hs x v => hF.2.2.2.2 s hs.1 x v)
    (fun s hs x v => hG.2.2.2.2 s hs.1 x v) h0 t ⟨ht, le_rfl⟩).symm

end TerminalFieldCoulomb.Glassey

namespace TerminalFieldCoulomb.Glassey

open Set

/-- (4.4) for the frozen class: every value of a solution at time `t ≥ 0` is a value of the
initial datum (it is `F₀` at the foot of the backward characteristic). -/
theorem vp_exists_initial_value (c : ℝ) (F₀ : Phase → ℝ) {F : ℝ → Phase → ℝ}
    (hF : IsC1VlasovPoissonSolution c F₀ F) (hFs : HasLocallyBoundedSupport F) :
    ∀ t, 0 ≤ t → ∀ z, ∃ y, F t z = F₀ y := by
  intro t ht z
  obtain ⟨R, hR⟩ := hFs t
  have hB : IsC1Bounded F t R := ⟨hF.1, hR⟩
  set b := (hB.isLipSpaceField_clampField ht c).isLipField
  refine ⟨b.flow t z 0, ?_⟩
  have := transport_const hB.contDiffOn b (fun s hs z => by
      have := hF.2.2.2.2 s hs.1 z.pos z.vel
      simp only [charField, clampField_of_mem hs]
      exact this) ⟨ht, le_rfl⟩ z 0 ⟨le_rfl, ht⟩
  rw [← this, hF.2.1]

/-- (4.4): nonnegativity and the bounds `inf F₀ ≤ F ≤ sup F₀` are propagated. -/
theorem vp_bounds_of_initial (c : ℝ) (F₀ : Phase → ℝ) {F : ℝ → Phase → ℝ}
    (hF : IsC1VlasovPoissonSolution c F₀ F) (hFs : HasLocallyBoundedSupport F) {m M : ℝ}
    (hm : ∀ z, m ≤ F₀ z) (hM : ∀ z, F₀ z ≤ M) : ∀ t, 0 ≤ t → ∀ z, m ≤ F t z ∧ F t z ≤ M := by
  intro t ht z
  obtain ⟨y, hy⟩ := vp_exists_initial_value c F₀ hF hFs t ht z
  rw [hy]; exact ⟨hm y, hM y⟩

end TerminalFieldCoulomb.Glassey
