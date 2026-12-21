module

public import KineticRiesz.Impl.LaneD.LocalLimitClass
public import KineticRiesz.Impl.LaneD.ParamInt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# lem:local, node L5 (ε → 0), part F: state derivatives and products in the time classes (lane F)

Source: proof of lem:local, l.9802-9804 (bootstrap for joint smoothness).

* `eq_add_integral_of_Dt`: `φ t z = φ a z + ∫_a^t ψ u z du` on `[a, b]`;
* `Dt.fderiv`: the time derivative commutes with the state derivative;
* `TD.fderiv`: the classes are closed under the state derivative;
* `TD.bilinear`: a bilinear combination of classes `M₁`, `M₂` lies in any class `M` with
  `m₁ + m₂ ≤ m` (product rule in time, Leibniz bound in the state).

Proof-internal helpers; no frozen statement.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.LocalLimit

open Set Filter Topology MeasureTheory
open KineticRiesz.LaneA.LocalFlow
open scoped ContDiff

variable {X F G H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {a b : ℝ} {M M₁ M₂ : Set ℝ}

omit [NormedSpace ℝ X] [ProperSpace X] in
/-- The fundamental theorem of calculus within `[a, b]`. -/
theorem eq_add_integral_of_Dt {φ ψ : ℝ → X → F} (hD : Dt a b φ ψ)
    (hψ : Continuous (fun p : ℝ × X => ψ p.1 p.2)) {t : ℝ} (ht : t ∈ Icc a b) (z : X) :
    φ t z = φ a z + ∫ u in a..t, ψ u z := by
  have hc : Continuous (fun u => ψ u z) := hψ.comp (continuous_id.prodMk continuous_const)
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    (f := fun u => φ u z) (f' := fun u => ψ u z)
    (fun u hu => ((hD u (hsub hu) z).continuousWithinAt).mono hsub)
    (fun u hu => ((hD u ⟨hu.1.le, hu.2.le.trans ht.2⟩ z).hasDerivAt
      (Icc_mem_nhds hu.1 (lt_of_lt_of_le hu.2 ht.2))).hasDerivWithinAt)
    (hc.intervalIntegrable _ _)
  rw [h]
  abel

/-- The time derivative commutes with the state derivative. -/
theorem Dt.fderiv {φ ψ : ℝ → X → F} (hD : Dt a b φ ψ) (hφ : ∀ t, ContDiff ℝ ∞ (φ t))
    (hψ : IsJC ψ) : Dt a b (fun t => _root_.fderiv ℝ (φ t)) (fun t => _root_.fderiv ℝ (ψ t)) := by
  have hψd : ∀ u, Differentiable ℝ (ψ u) := fun u => (hψ.1 u).differentiable (by simp)
  have hψ' : Continuous (fun p : ℝ × X => _root_.fderiv ℝ (ψ p.1) p.2) := (isJC_fderiv hψ).continuous
  have key : ∀ t ∈ Icc a b, ∀ z,
      _root_.fderiv ℝ (φ t) z = _root_.fderiv ℝ (φ a) z + ∫ u in a..t, _root_.fderiv ℝ (ψ u) z := by
    intro t ht z
    have e : φ t = fun y => φ a y + ∫ u in a..t, ψ u y :=
      funext fun y => eq_add_integral_of_Dt hD hψ.continuous ht y
    rw [e]
    exact (((hφ a).differentiable (by simp) z).hasFDerivAt.add
      (KineticRiesz.Impl.LaneD.ParamInt.hasFDerivAt_integral_param hψd hψ.continuous hψ' a t z)).fderiv
  intro t ht z
  have hc : Continuous (fun u => _root_.fderiv ℝ (ψ u) z) := hψ'.comp (continuous_id.prodMk continuous_const)
  have hI := ((hc.integral_hasStrictDerivAt a t).hasDerivAt.const_add
    (_root_.fderiv ℝ (φ a) z)).hasDerivWithinAt (s := Icc a b)
  exact hI.congr (fun u hu => key u hu z) (key t ht z)

omit [ProperSpace X] [CompleteSpace F] in
theorem Gr.fderiv {φ : ℝ → X → F} (h : Gr M φ) : Gr M (fun t => _root_.fderiv ℝ (φ t)) := by
  intro m hm k
  obtain ⟨C, hC⟩ := h m hm (k + 1)
  exact ⟨C, fun t z => by rw [norm_iteratedFDeriv_fderiv]; exact hC t z⟩

theorem TD.fderiv {n : ℕ} :
    ∀ {φ : ℝ → X → F}, TD a b M n φ → TD a b M n (fun t => _root_.fderiv ℝ (φ t)) := by
  induction n with
  | zero => intro φ h; exact ⟨isJC_fderiv h.1, h.2.fderiv⟩
  | succ n ih =>
    intro φ h
    obtain ⟨h1, h2, ψ, hψ, hT⟩ := h
    exact ⟨isJC_fderiv h1, h2.fderiv, fun t => _root_.fderiv ℝ (ψ t), hψ.fderiv h1.1 hT.isJC, ih hT⟩

omit [ProperSpace X] [CompleteSpace F] in
theorem Gr.bilinear (Bl : F →L[ℝ] G →L[ℝ] H) {M : Set ℝ}
    (hM : ∀ m ∈ M, ∃ m₁ ∈ M₁, ∃ m₂ ∈ M₂, m₁ + m₂ ≤ m) {φ : ℝ → X → F} {χ : ℝ → X → G}
    (hφ : ∀ t, ContDiff ℝ ∞ (φ t)) (hχ : ∀ t, ContDiff ℝ ∞ (χ t)) (h₁ : Gr M₁ φ)
    (h₂ : Gr M₂ χ) : Gr M (fun t z => Bl (φ t z) (χ t z)) := by
  intro m hm k
  obtain ⟨m₁, hm₁, m₂, hm₂, hle⟩ := hM m hm
  choose C₁ hC₁ using fun i => h₁ m₁ hm₁ i
  choose C₂ hC₂ using fun i => h₂ m₂ hm₂ i
  refine ⟨‖Bl‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C₁ i * C₂ (k - i), fun t z => ?_⟩
  have hw := weight_pos z
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (φ t) z‖ * ‖iteratedFDeriv ℝ (k - i) (χ t) z‖ ≤
        (k.choose i : ℝ) * C₁ i * C₂ (k - i) * (1 + ‖z‖) ^ m := by
    intro i _
    have h1 := hC₁ i t z
    have h2 := hC₂ (k - i) t z
    have c1 := nonneg_of_bound (hC₁ i)
    have c2 := nonneg_of_bound (hC₂ (k - i))
    have hch : (0 : ℝ) ≤ k.choose i := Nat.cast_nonneg _
    calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (φ t) z‖ * ‖iteratedFDeriv ℝ (k - i) (χ t) z‖
        ≤ (k.choose i : ℝ) * (C₁ i * (1 + ‖z‖) ^ m₁) * (C₂ (k - i) * (1 + ‖z‖) ^ m₂) := by
          gcongr
      _ = (k.choose i : ℝ) * C₁ i * C₂ (k - i) * (1 + ‖z‖) ^ (m₁ + m₂) := by
          rw [Real.rpow_add hw]; ring
      _ ≤ (k.choose i : ℝ) * C₁ i * C₂ (k - i) * (1 + ‖z‖) ^ m :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_weight z) hle)
            (mul_nonneg (mul_nonneg hch c1) c2)
  calc ‖iteratedFDeriv ℝ k (fun z => Bl (φ t z) (χ t z)) z‖
      ≤ ‖Bl‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (φ t) z‖ *
          ‖iteratedFDeriv ℝ (k - i) (χ t) z‖ :=
        Bl.norm_iteratedFDeriv_le_of_bilinear (hφ t) (hχ t) z (le_top_nat k)
    _ ≤ ‖Bl‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C₁ i * C₂ (k - i) * (1 + ‖z‖) ^ m :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = _ := by rw [← Finset.sum_mul]; ring

omit [ProperSpace X] [CompleteSpace F] in
theorem TD.bilinear (Bl : F →L[ℝ] G →L[ℝ] H) {M : Set ℝ}
    (hM : ∀ m ∈ M, ∃ m₁ ∈ M₁, ∃ m₂ ∈ M₂, m₁ + m₂ ≤ m) {n : ℕ} :
    ∀ {φ : ℝ → X → F} {χ : ℝ → X → G}, TD a b M₁ n φ → TD a b M₂ n χ →
      TD a b M n (fun t z => Bl (φ t z) (χ t z)) := by
  induction n with
  | zero =>
    intro φ χ h h'
    exact ⟨isJC_bilinear Bl h.1 h'.1, Gr.bilinear Bl hM h.1.1 h'.1.1 h.2 h'.2⟩
  | succ n ih =>
    intro φ χ h h'
    have hn := TD.of_succ h
    have hn' := TD.of_succ h'
    obtain ⟨h1, h2, ψ, hψ, hT⟩ := h
    obtain ⟨h1', h2', ψ', hψ', hT'⟩ := h'
    refine ⟨isJC_bilinear Bl h1 h1', Gr.bilinear Bl hM h1.1 h1'.1 h2 h2',
      fun t z => Bl (φ t z) (ψ' t z) + Bl (ψ t z) (χ t z), fun t ht z => ?_,
      TD.add (ih hn hT') (ih hT hn')⟩
    exact ContinuousLinearMap.hasDerivWithinAt_of_bilinear (B := Bl) (hψ t ht z) (hψ' t ht z)

end KineticRiesz.Impl.LaneD.LocalLimit
