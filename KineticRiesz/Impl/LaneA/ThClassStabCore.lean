module

public import KineticRiesz.Impl.LaneA.ThClassStabEst
public import KineticRiesz.Impl.LaneA.ThClassStabCollide
public import KineticRiesz.Impl.LaneA.ThClassStabField
public import KineticRiesz.Frozen.LaneF.SelfForce
public import KineticRiesz.Frozen.LaneF.AngAvgForce
public import KineticRiesz.Frozen.LaneF.GridWeight
public import KineticRiesz.Frozen.LaneF.GridDist
public import KineticRiesz.Frozen.LaneF.NoiseOK
public import KineticRiesz.Frozen.LaneF.ArrayMap
public import KineticRiesz.Frozen.Shared.phaseRotation

/-!
# th:class TC-19 layer 6c (author A): the stability argument at a fixed `N` (source l.4823-4865)

`tc19_core` is TC-19 for one `N`, with every numeric input explicit: eq:forcebound at each time (`hFBt`, already with
`ε_n² ≤ ε²`), the eq:noise bound of `𝒜(0)` (`hA0num`), the rate integral (`hKnum`), the output bound `Bx` with
`Bx < ε thr` (barrier `M = ε n^{-A-2}`, PRD-58/P58-2), `Bx ≤ E2 = e^{-n^θ/2}`, `4 E2 ≤ n^{-A}` and `C_d thr ≤ δ/π`.
`accR` is the eq:reps acceleration and `wdotA` the deformation acceleration `ẇ` of eq:forcebound, both written as in
the interface text with its `let`s inlined.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology MeasureTheory

namespace KineticRiesz.Impl.LaneA.ThClassStab

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.ThClassWithinGrid
  KineticRiesz.Impl.LaneA.ThClassSubmult

variable {d q : ℕ}

/-- The eq:reps acceleration of representative `i` (interface text, `Jr` inlined). -/
noncomputable def accR (s : ℝ) (hq : 2 * q ≤ d) (N : ℕ) {ng : ℕ} (sd : Fin ng → Fin q → ℕ)
    (exc : Finset (Fin ng)) (X : Fin ng → Pos d) (i : Fin ng) : Pos d :=
  selfForce s q hq N (sd i) (X i) +
    ∑ j ∈ Finset.univ.erase i, gridWeight N sd j •
      (if i ∉ exc ∧ j ∉ exc then
        (Fintype.card (GridIdx (sd j)) : ℝ)⁻¹ •
          ∑ α' : GridIdx (sd j), rieszForce s (X i - planeRotation q hq (gridAngle α') (X j))
      else angAvgForce s q hq (X i) (X j))

/-- The deformation acceleration `ẇ_i(α)` of eq:forcebound (interface text, `x` inlined). -/
noncomputable def wdotA (s : ℝ) (hq : 2 * q ≤ d) (N : ℕ) {ng : ℕ} (sd : Fin ng → Fin q → ℕ)
    (exc : Finset (Fin ng)) (X : Fin ng → Pos d) (y : (i : Fin ng) → GridIdx (sd i) → Pos d)
    (i : Fin ng) (α : GridIdx (sd i)) : Pos d :=
  planeRotation q hq (-gridAngle α)
      ((N : ℝ)⁻¹ • ∑ b ∈ (Finset.univ : Finset (Σ j, GridIdx (sd j))).erase ⟨i, α⟩,
        rieszForce s (planeRotation q hq (gridAngle α) (X i + y i α) -
          planeRotation q hq (gridAngle b.2) (X b.1 + y b.1 b.2))) -
    accR s hq N sd exc X i

theorem integral_mono_right {K : ℝ → ℝ} (hK : Continuous K) (hK0 : ∀ x, 0 ≤ K x) {t T : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ T) : ∫ τ in (0 : ℝ)..t, K τ ≤ ∫ τ in (0 : ℝ)..T, K τ := by
  have h1 : (∫ τ in (0 : ℝ)..t, K τ) + ∫ τ in t..T, K τ = ∫ τ in (0 : ℝ)..T, K τ :=
    intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hK.intervalIntegrable 0 t)
      (hK.intervalIntegrable t T)
  have h2 := intervalIntegral.integral_nonneg (μ := volume) ht fun τ _ => hK0 τ
  have := ht0
  linarith

/-- `stab_est` with the initial value and the rate integral bounded on `[0,T] ⊇ [0,b]`. -/
theorem apriori_bound {ng : ℕ} {sd : Fin ng → Fin q → ℕ} {b T nR ε C C₀ η thr A0b Kint : ℝ}
    (Λ : ℝ → ℝ) (y w F : ℝ → (i : Fin ng) → GridIdx (sd i) → Pos d)
    (hnR : 0 < nR) (hε : 0 < ε) (hεR : ε ≤ nR) (hC : 0 ≤ C) (hC₀1 : 1 ≤ C₀) (hCC₀ : C ≤ C₀)
    (hη : 0 ≤ η) (hΛc : Continuous Λ) (hΛ0 : ∀ t, 0 ≤ Λ t) (hb0 : 0 ≤ b) (hbT : b ≤ T)
    (hy : ∀ i α, ∀ t ∈ Icc 0 b, HasDerivWithinAt (fun τ => y τ i α) (w t i α) (Icc 0 b) t)
    (hw : ∀ i α, ∀ t ∈ Icc 0 b, HasDerivWithinAt (fun τ => w τ i α) (F t i α) (Icc 0 b) t)
    (hF : ∀ t ∈ Icc 0 b, ∑ i, anorm (1 - C₀ * ε * t) 1 (y t i) ≤ thr →
      ∑ i, anorm (1 - C₀ * ε * t) 0 (F t i) ≤
        C * Λ t * ∑ i, anorm (1 - C₀ * ε * t) 0 (y t i) +
          C * ε ^ 2 * ∑ i, anorm (1 - C₀ * ε * t) 2 (y t i) + η)
    (hA0 : stabA nR ε C₀ y w 0 ≤ A0b)
    (hKint : ∫ τ in (0 : ℝ)..T, (nR + C₀ * ε + C * nR⁻¹ * Λ τ) ≤ Kint)
    (hB : (A0b + η * T) * Real.exp Kint < ε * thr) :
    ∀ t ∈ Icc 0 b, stabA nR ε C₀ y w t ≤ (A0b + η * T) * Real.exp Kint := by
  have hK : Continuous (fun τ => nR + C₀ * ε + C * nR⁻¹ * Λ τ) :=
    continuous_const.add (continuous_const.mul hΛc)
  have hK0 : ∀ τ, 0 ≤ nR + C₀ * ε + C * nR⁻¹ * Λ τ := by
    intro τ
    have : 0 ≤ C₀ * ε := by positivity
    have : 0 ≤ C * nR⁻¹ * Λ τ := mul_nonneg (mul_nonneg hC (inv_nonneg.2 hnR.le)) (hΛ0 τ)
    linarith
  have hS0 : 0 ≤ stabA nR ε C₀ y w 0 := by
    rw [stabA_split]
    have h1 : 0 ≤ ∑ i, anorm (1 - C₀ * ε * 0) 0 (y 0 i) := Finset.sum_nonneg fun i _ => anorm_nonneg _ _ _
    have h2 : 0 ≤ ∑ i, anorm (1 - C₀ * ε * 0) 1 (y 0 i) := Finset.sum_nonneg fun i _ => anorm_nonneg _ _ _
    have h3 : 0 ≤ ∑ i, anorm (1 - C₀ * ε * 0) 0 (w 0 i) := Finset.sum_nonneg fun i _ => anorm_nonneg _ _ _
    positivity
  have hmono : ∀ t, 0 ≤ t → t ≤ T → (stabA nR ε C₀ y w 0 + η * t) *
      Real.exp (∫ τ in (0 : ℝ)..t, (nR + C₀ * ε + C * nR⁻¹ * Λ τ)) ≤ (A0b + η * T) * Real.exp Kint := by
    intro t ht0 htT
    apply mul_le_mul (add_le_add hA0 (mul_le_mul_of_nonneg_left htT hη))
      (Real.exp_le_exp.2 ((integral_mono_right hK hK0 ht0 htT).trans hKint)) (Real.exp_pos _).le
    nlinarith [mul_nonneg hη (hb0.trans hbT)]
  have hM := lt_of_le_of_lt (hmono b hb0 hbT) hB
  intro t ht
  exact (stab_est Λ y w F hnR hε hεR hC hC₀1 hCC₀ hη hΛc hΛ0 hy hw hF hM t ht).trans
    (hmono t ht.1 (ht.2.trans hbT))

/-- Pointwise consequences of a small `𝒜`. -/
theorem stabA_bounds {ng : ℕ} {sd : Fin ng → Fin q → ℕ} (hS : ∀ i l, 0 < sd i l) {nR ε C₀ t : ℝ}
    (y w : ℝ → (i : Fin ng) → GridIdx (sd i) → Pos d) (hnR : 1 ≤ nR) (hε : 0 ≤ ε)
    (hρ : 0 ≤ 1 - C₀ * ε * t) (i : Fin ng) (α : GridIdx (sd i)) :
    ‖y t i α‖ ≤ stabA nR ε C₀ y w t ∧ ‖w t i α‖ ≤ stabA nR ε C₀ y w t ∧
      ε * anorm (1 - C₀ * ε * t) 1 (y t i) ≤ stabA nR ε C₀ y w t := by
  have hY0 : 0 ≤ ∑ i, anorm (1 - C₀ * ε * t) 0 (y t i) := Finset.sum_nonneg fun i _ => anorm_nonneg _ _ _
  have hY1 : 0 ≤ ∑ i, anorm (1 - C₀ * ε * t) 1 (y t i) := Finset.sum_nonneg fun i _ => anorm_nonneg _ _ _
  have hW0 : 0 ≤ ∑ i, anorm (1 - C₀ * ε * t) 0 (w t i) := Finset.sum_nonneg fun i _ => anorm_nonneg _ _ _
  have hsy : anorm (1 - C₀ * ε * t) 0 (y t i) ≤ ∑ i, anorm (1 - C₀ * ε * t) 0 (y t i) :=
    Finset.single_le_sum (f := fun i => anorm (1 - C₀ * ε * t) 0 (y t i)) (fun i _ => anorm_nonneg _ _ _)
      (Finset.mem_univ i)
  have hs1 : anorm (1 - C₀ * ε * t) 1 (y t i) ≤ ∑ i, anorm (1 - C₀ * ε * t) 1 (y t i) :=
    Finset.single_le_sum (f := fun i => anorm (1 - C₀ * ε * t) 1 (y t i)) (fun i _ => anorm_nonneg _ _ _)
      (Finset.mem_univ i)
  have hsw : anorm (1 - C₀ * ε * t) 0 (w t i) ≤ ∑ i, anorm (1 - C₀ * ε * t) 0 (w t i) :=
    Finset.single_le_sum (f := fun i => anorm (1 - C₀ * ε * t) 0 (w t i)) (fun i _ => anorm_nonneg _ _ _)
      (Finset.mem_univ i)
  have hpy := norm_le_anorm (hS i) hρ (y t i) α
  have hpw := norm_le_anorm (hS i) hρ (w t i) α
  rw [stabA_split]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hε hY1]
  · nlinarith [mul_nonneg hε hY1]
  · nlinarith [mul_le_mul_of_nonneg_left hs1 hε]

theorem norm_phaseRotation (hq : 2 * q ≤ d) (a : Fin q → ℝ) (z : Phase d) :
    ‖phaseRotation q hq a z‖ = ‖z‖ := by
  simp only [phaseRotation, Prod.norm_def, norm_planeRotation]

theorem idx_add_sub {S : Fin q → ℕ} (hS : ∀ l, 0 < S l) (γ γ' : GridIdx S) : γ + (γ' - γ) = γ' := by
  funext l
  have : NeZero (S l) := ⟨(hS l).ne'⟩
  simp only [Pi.add_apply, Pi.sub_apply]
  exact add_sub_cancel (γ l) (γ' l)

theorem one_le_abs_shortRep {S : ℕ} (k : Fin S) (hk : k.val ≠ 0) : (1 : ℝ) ≤ |(shortRep k : ℝ)| := by
  have h : (shortRep k) ≠ 0 := by
    unfold shortRep; have := k.isLt; split_ifs <;> omega
  have := Int.one_le_abs h
  exact_mod_cast this

end KineticRiesz.Impl.LaneA.ThClassStab
