module

public import KineticRiesz.Impl.LaneA.ThClassStabDini
public import KineticRiesz.Impl.LaneA.ThClassBetween
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# th:class TC-19 layer 3 (author A): the analytic-norm Gronwall estimate (source l.4831-4851)

Abstract deformations `y, w, F : ℝ → (i : Fin n) → GridIdx (sd i) → Pos d` with `ẏ = w`, `ẇ = F` on `[0,b]`.
With `ρ(t) = 1 - C₀ ε t` and `𝒜 = n^R Y₀ + ε Y₁ + W₀` (`stabA`), the source computes
`𝒜'₊ ≤ n^R W₀ + ε W₁ + ∑|ẇ_i|_{ρ,0} - C₀ ε (n^R (Y₁ - Y₀) + ε (Y₂ - Y₁) + (W₁ - W₀))`; with eq:forcebound
(`hF`, needed only while `Y₁ ≤ thr`) and `C₀ ≥ max(C,1)`, `ε ≤ n^R`, this is `≤ K 𝒜 + η` with
`K = n^R + C₀ ε + C n^{-R} Λ`. `stab_est` is the resulting bound `𝒜(t) ≤ (𝒜(0) + η t) exp ∫₀ᵗ K`, valid as long
as `(𝒜(0) + η b) exp ∫₀ᵇ K < ε thr` (which keeps `Y₁ ≤ thr`, the source's "precluding a first exit").
Here `nR` stands for `n^R` and `ε` for `ε_n` (`ε² = ε_n²` of eq:self).
-/

set_option autoImplicit false

@[expose] public section

open Filter Topology Set Finset

namespace KineticRiesz.Impl.LaneA.ThClassStab

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneA.ThClassSubmult
  KineticRiesz.Impl.LaneA.ThClassBetween

variable {d q : ℕ}

/-- `𝒜(t) = n^R Y₀ + ε Y₁ + W₀` at `ρ(t) = 1 - C₀ ε t` (l.4831). -/
noncomputable def stabA {ng : ℕ} {sd : Fin ng → Fin q → ℕ} (nR ε C₀ : ℝ)
    (y w : ℝ → (i : Fin ng) → GridIdx (sd i) → Pos d) (t : ℝ) : ℝ :=
  ∑ i, (nR * anorm (1 - C₀ * ε * t) 0 (y t i) + ε * anorm (1 - C₀ * ε * t) 1 (y t i) +
    anorm (1 - C₀ * ε * t) 0 (w t i))

theorem anorm_zero_eq {S : Fin q → ℕ} (ρ : ℝ) (v : GridIdx S → Pos d) :
    anorm ρ 0 v = ∑ k, Real.exp (ρ * freqL1 k) * ‖gridDFT v k‖ := by
  simp only [anorm, pow_zero, mul_one]

theorem anorm_one_eq {S : Fin q → ℕ} (ρ : ℝ) (v : GridIdx S → Pos d) :
    anorm ρ 1 v = ∑ k, Real.exp (ρ * freqL1 k) * (1 + (freqL1 k : ℝ)) * ‖gridDFT v k‖ := by
  simp only [anorm, pow_one]

theorem stabA_eq {ng : ℕ} {sd : Fin ng → Fin q → ℕ} (nR ε C₀ : ℝ)
    (y w : ℝ → (i : Fin ng) → GridIdx (sd i) → Pos d) (t : ℝ) :
    stabA nR ε C₀ y w t = ∑ i, ∑ k,
      (Real.exp ((1 - C₀ * ε * t) * freqL1 k) * (nR + ε * (1 + (freqL1 k : ℝ))) *
          ‖gridDFT (y t i) k‖ +
        Real.exp ((1 - C₀ * ε * t) * freqL1 k) * ‖gridDFT (w t i) k‖) := by
  unfold stabA
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [anorm_zero_eq, anorm_zero_eq, anorm_one_eq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The Fourier coefficients of a differentiable grid function are differentiable. -/
theorem hasDerivWithinAt_gridDFT {S : Fin q → ℕ} {u u' : ℝ → GridIdx S → Pos d} {s : Set ℝ} {t : ℝ}
    (h : ∀ α, HasDerivWithinAt (fun τ => u τ α) (u' t α) s t) (k : GridIdx S) :
    HasDerivWithinAt (fun τ => gridDFT (u τ) k) (gridDFT (u' t) k) s t := by
  have hp : HasDerivWithinAt u (u' t) s t := hasDerivWithinAt_pi.2 h
  have := (LinearMap.toContinuousLinearMap (dftL (d := d) k)).hasFDerivAt.comp_hasDerivWithinAt t hp
  exact this

/-- `Icc a b` derivatives are right derivatives at interior-left points. -/
theorem hasDerivWithinAt_Ici_of_Icc' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {f' : E} {a b t : ℝ} (ht : t ∈ Ico a b) (h : HasDerivWithinAt f f' (Icc a b) t) :
    HasDerivWithinAt f f' (Ici t) t :=
  h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- The per-mode inequality behind the source's collection of terms (l.4843-4849). -/
theorem mode_ineq {nR ε C C₀ e κ a b : ℝ} (hε : 0 ≤ ε) (hεR : ε ≤ nR)
    (hC₀1 : 1 ≤ C₀) (hCC₀ : C ≤ C₀) (he : 0 ≤ e) (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    e * (nR + ε * (1 + κ)) * b + a * (-(C₀ * ε * κ) * (e * (nR + ε * (1 + κ)))) +
        b * (-(C₀ * ε * κ) * e) ≤
      (nR + C₀ * ε) * (e * b) + C₀ * ε * nR * (e * a) - C * ε ^ 2 * (e * (1 + κ) ^ 2 * a) := by
  have hb1 : ε * (1 + κ) ≤ C₀ * ε * (1 + κ) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hε hC₀1) (by linarith)
  have hbpart : e * (nR + ε * (1 + κ)) * b + b * (-(C₀ * ε * κ) * e) ≤ (nR + C₀ * ε) * (e * b) := by
    have : e * b * (ε * (1 + κ) - C₀ * ε * κ - C₀ * ε) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg he hb); nlinarith
    nlinarith
  have h1 : C * ε ≤ C₀ * nR := mul_le_mul hCC₀ hεR hε (by linarith)
  have h2 : C * ε ^ 2 * (1 + κ) ≤ C₀ * ε * nR * (1 + κ) := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hε (by linarith : (0 : ℝ) ≤ 1 + κ))
    nlinarith
  have h3 : C * ε ^ 2 * (κ * (1 + κ)) ≤ C₀ * ε ^ 2 * (κ * (1 + κ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC₀ (sq_nonneg ε))
      (mul_nonneg hκ (by linarith))
  have hapart : C * ε ^ 2 * (1 + κ) ^ 2 ≤ C₀ * ε * nR * (1 + κ) + C₀ * ε * κ * (nR + ε * (1 + κ)) -
      C₀ * ε * nR * κ := by nlinarith
  have hea : 0 ≤ e * a := mul_nonneg he ha
  have := mul_le_mul_of_nonneg_left hapart hea
  nlinarith

/-- The weight `e^{ρ(t)κ}`, `ρ(t) = 1 - C₀ ε t`. -/
noncomputable def pw (C₀ ε κ t : ℝ) : ℝ := Real.exp ((1 - C₀ * ε * t) * κ)

theorem pw_pos (C₀ ε κ t : ℝ) : 0 < pw C₀ ε κ t := Real.exp_pos _

theorem hasDerivAt_pw (C₀ ε κ t : ℝ) :
    HasDerivAt (fun τ => pw C₀ ε κ τ) (-(C₀ * ε * κ) * pw C₀ ε κ t) t := by
  have h1 : HasDerivAt (fun τ : ℝ => (1 - C₀ * ε * τ) * κ) (-(C₀ * ε * κ)) t := by
    have h := (((hasDerivAt_id t).const_mul (C₀ * ε)).const_sub 1).mul_const κ
    exact h.congr_deriv (by ring)
  have := h1.exp
  unfold pw
  convert this using 1
  ring

theorem hasDerivAt_pw_mul (C₀ ε κ c t : ℝ) :
    HasDerivAt (fun τ => pw C₀ ε κ τ * c) (-(C₀ * ε * κ) * (pw C₀ ε κ t * c)) t := by
  have := (hasDerivAt_pw C₀ ε κ t).mul_const c
  convert this using 1; ring

theorem stabA_eq' {ng : ℕ} {sd : Fin ng → Fin q → ℕ} (nR ε C₀ : ℝ)
    (y w : ℝ → (i : Fin ng) → GridIdx (sd i) → Pos d) :
    stabA nR ε C₀ y w = fun t => ∑ i, ∑ k,
      (pw C₀ ε (freqL1 k) t * (nR + ε * (1 + (freqL1 k : ℝ))) * ‖gridDFT (y t i) k‖ +
        pw C₀ ε (freqL1 k) t * ‖gridDFT (w t i) k‖) := by
  funext t; rw [stabA_eq]; rfl

/-- The upper Dini bound for `𝒜` (product rule on each mode, `d⁺‖û‖ ≤ ‖û'‖`). -/
noncomputable def stabD {ng : ℕ} {sd : Fin ng → Fin q → ℕ} (nR ε C₀ : ℝ)
    (y w F : ℝ → (i : Fin ng) → GridIdx (sd i) → Pos d) (t : ℝ) : ℝ :=
  ∑ i, ∑ k,
    ((pw C₀ ε (freqL1 k) t * (nR + ε * (1 + (freqL1 k : ℝ))) * ‖gridDFT (w t i) k‖ +
        ‖gridDFT (y t i) k‖ *
          (-(C₀ * ε * (freqL1 k : ℝ)) * (pw C₀ ε (freqL1 k) t * (nR + ε * (1 + (freqL1 k : ℝ)))))) +
      (pw C₀ ε (freqL1 k) t * ‖gridDFT (F t i) k‖ +
        ‖gridDFT (w t i) k‖ * (-(C₀ * ε * (freqL1 k : ℝ)) * pw C₀ ε (freqL1 k) t)))

theorem hdy_of {ng : ℕ} {sd : Fin ng → Fin q → ℕ} {b : ℝ}
    (y w : ℝ → (i : Fin ng) → GridIdx (sd i) → Pos d)
    (hy : ∀ i α, ∀ t ∈ Icc 0 b, HasDerivWithinAt (fun τ => y τ i α) (w t i α) (Icc 0 b) t) :
    ∀ i k, ∀ t ∈ Icc 0 b,
      HasDerivWithinAt (fun τ => gridDFT (y τ i) k) (gridDFT (w t i) k) (Icc 0 b) t :=
  fun i k t ht => hasDerivWithinAt_gridDFT (u := fun τ => y τ i) (u' := fun τ => w τ i)
    (fun α => hy i α t ht) k

theorem stab_dini {ng : ℕ} {sd : Fin ng → Fin q → ℕ} {b nR ε C₀ : ℝ}
    (y w F : ℝ → (i : Fin ng) → GridIdx (sd i) → Pos d)
    (hy : ∀ i α, ∀ t ∈ Icc 0 b, HasDerivWithinAt (fun τ => y τ i α) (w t i α) (Icc 0 b) t)
    (hw : ∀ i α, ∀ t ∈ Icc 0 b, HasDerivWithinAt (fun τ => w τ i α) (F t i α) (Icc 0 b) t) (hnR : 0 ≤ nR) (hε : 0 ≤ ε) :
    ∀ x ∈ Ico 0 b, DiniLe (stabA nR ε C₀ y w) x (stabD nR ε C₀ y w F x) := by
  have hdy := hdy_of y w hy
  have hdw := hdy_of w F hw
  have hc0 : ∀ (k : ℕ), 0 ≤ nR + ε * (1 + (k : ℝ)) := fun k => by positivity
  intro x hx
  rw [stabA_eq']
  have hxI : x ∈ Icc 0 b := Ico_subset_Icc_self hx
  refine DiniLe.sum _ fun i _ => DiniLe.sum _ fun k _ => ?_
  have h1 := DiniLe.weight_mul (hasDerivAt_pw_mul C₀ ε (freqL1 k) (nR + ε * (1 + (freqL1 k : ℝ))) x
    ).hasDerivWithinAt (fun z => mul_nonneg (pw_pos _ _ _ _).le (hc0 _))
    (DiniLe.norm_comp (hasDerivWithinAt_Ici_of_Icc' hx (hdy i k x hxI)))
  have h2 := DiniLe.weight_mul (hasDerivAt_pw C₀ ε (freqL1 k) x).hasDerivWithinAt
    (fun z => (pw_pos _ _ _ _).le)
    (DiniLe.norm_comp (hasDerivWithinAt_Ici_of_Icc' hx (hdw i k x hxI)))
  exact h1.add h2

theorem stab_cont {ng : ℕ} {sd : Fin ng → Fin q → ℕ} {b nR ε C₀ : ℝ}
    (y w F : ℝ → (i : Fin ng) → GridIdx (sd i) → Pos d)
    (hy : ∀ i α, ∀ t ∈ Icc 0 b, HasDerivWithinAt (fun τ => y τ i α) (w t i α) (Icc 0 b) t)
    (hw : ∀ i α, ∀ t ∈ Icc 0 b, HasDerivWithinAt (fun τ => w τ i α) (F t i α) (Icc 0 b) t) : ContinuousOn (stabA nR ε C₀ y w) (Icc 0 b) := by
  have hdy := hdy_of y w hy
  have hdw := hdy_of w F hw
  rw [stabA_eq']
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun k _ => ?_
  have hc1 : Continuous (fun τ => pw C₀ ε (freqL1 k) τ * (nR + ε * (1 + (freqL1 k : ℝ)))) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_pw_mul C₀ ε _ _ t).continuousAt
  have hc2 : Continuous (fun τ => pw C₀ ε (freqL1 k) τ) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_pw C₀ ε _ t).continuousAt
  have hcy : ContinuousOn (fun τ => gridDFT (y τ i) k) (Icc 0 b) := fun t ht =>
    (hdy i k t ht).continuousWithinAt
  have hcw : ContinuousOn (fun τ => gridDFT (w τ i) k) (Icc 0 b) := fun t ht =>
    (hdw i k t ht).continuousWithinAt
  exact (hc1.continuousOn.mul hcy.norm).add (hc2.continuousOn.mul hcw.norm)

theorem stabA_split {ng : ℕ} {sd : Fin ng → Fin q → ℕ} (nR ε C₀ : ℝ)
    (y w : ℝ → (i : Fin ng) → GridIdx (sd i) → Pos d) (t : ℝ) :
    stabA nR ε C₀ y w t = nR * ∑ i, anorm (1 - C₀ * ε * t) 0 (y t i) +
      ε * ∑ i, anorm (1 - C₀ * ε * t) 1 (y t i) + ∑ i, anorm (1 - C₀ * ε * t) 0 (w t i) := by
  simp only [stabA, Finset.sum_add_distrib, Finset.mul_sum]

/-- The collected Dini bound (l.4843-4849), before using eq:forcebound. -/
theorem stabD_le {ng : ℕ} {sd : Fin ng → Fin q → ℕ} {nR ε C C₀ : ℝ}
    (y w F : ℝ → (i : Fin ng) → GridIdx (sd i) → Pos d) (x : ℝ)
    (hε : 0 ≤ ε) (hεR : ε ≤ nR) (hC₀1 : 1 ≤ C₀) (hCC₀ : C ≤ C₀) :
    stabD nR ε C₀ y w F x ≤ (nR + C₀ * ε) * ∑ i, anorm (1 - C₀ * ε * x) 0 (w x i) +
      C₀ * ε * nR * ∑ i, anorm (1 - C₀ * ε * x) 0 (y x i) -
      C * ε ^ 2 * ∑ i, anorm (1 - C₀ * ε * x) 2 (y x i) +
      ∑ i, anorm (1 - C₀ * ε * x) 0 (F x i) := by
  have hsumeq : (nR + C₀ * ε) * ∑ i, anorm (1 - C₀ * ε * x) 0 (w x i) +
        C₀ * ε * nR * ∑ i, anorm (1 - C₀ * ε * x) 0 (y x i) -
        C * ε ^ 2 * ∑ i, anorm (1 - C₀ * ε * x) 2 (y x i) +
        ∑ i, anorm (1 - C₀ * ε * x) 0 (F x i) =
      ∑ i, ∑ k, ((nR + C₀ * ε) * (pw C₀ ε (freqL1 k) x * ‖gridDFT (w x i) k‖) +
        C₀ * ε * nR * (pw C₀ ε (freqL1 k) x * ‖gridDFT (y x i) k‖) -
        C * ε ^ 2 * (pw C₀ ε (freqL1 k) x * (1 + (freqL1 k : ℝ)) ^ 2 * ‖gridDFT (y x i) k‖) +
        pw C₀ ε (freqL1 k) x * ‖gridDFT (F x i) k‖) := by
    simp only [anorm, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [pw]; ring
  rw [hsumeq, stabD]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
  have hm := mode_ineq (e := pw C₀ ε (freqL1 k) x) (κ := (freqL1 k : ℝ))
    (a := ‖gridDFT (y x i) k‖) (b := ‖gridDFT (w x i) k‖) hε hεR hC₀1 hCC₀
    (pw_pos _ _ _ _).le (Nat.cast_nonneg _) (norm_nonneg _) (norm_nonneg _)
  linarith

/-- Final algebra: `(n^R + C₀ε)W₀ + C₀ε n^R Y₀ + CΛY₀ + η ≤ K 𝒜 + η`. -/
theorem collect_le {nR ε C C₀ Λ Y0 Y1 Y2 W0 SF η : ℝ} (hnR : 0 < nR) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hC₀ : 0 ≤ C₀) (hΛ : 0 ≤ Λ) (hY0 : 0 ≤ Y0) (hY1 : 0 ≤ Y1) (hW0 : 0 ≤ W0)
    (hSF : SF ≤ C * Λ * Y0 + C * ε ^ 2 * Y2 + η) :
    (nR + C₀ * ε) * W0 + C₀ * ε * nR * Y0 - C * ε ^ 2 * Y2 + SF ≤
      (nR + C₀ * ε + C * nR⁻¹ * Λ) * (nR * Y0 + ε * Y1 + W0) + η := by
  have hinv : C * nR⁻¹ * Λ * (nR * Y0) = C * Λ * Y0 := by field_simp
  have hp1 : 0 ≤ C * nR⁻¹ * Λ * (ε * Y1 + W0) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC (inv_nonneg.2 hnR.le)) hΛ) (by positivity)
  have hp2 : 0 ≤ (nR + C₀ * ε) * (nR * Y0 + ε * Y1) - C₀ * ε * nR * Y0 := by
    have : (nR + C₀ * ε) * (nR * Y0 + ε * Y1) - C₀ * ε * nR * Y0 =
        nR * (nR * Y0) + (nR + C₀ * ε) * (ε * Y1) := by ring
    rw [this]
    have : 0 ≤ C₀ * ε := by positivity
    positivity
  have hexp : (nR + C₀ * ε + C * nR⁻¹ * Λ) * (nR * Y0 + ε * Y1 + W0) =
      (nR + C₀ * ε) * W0 + (nR + C₀ * ε) * (nR * Y0 + ε * Y1) + C * nR⁻¹ * Λ * (nR * Y0) +
        C * nR⁻¹ * Λ * (ε * Y1 + W0) := by ring
  rw [hexp, hinv]
  linarith

/-- **TC-19 Gronwall core** (l.4831-4851). -/
theorem stab_est {ng : ℕ} {sd : Fin ng → Fin q → ℕ} {b nR ε C C₀ η thr : ℝ} (Λ : ℝ → ℝ)
    (y w F : ℝ → (i : Fin ng) → GridIdx (sd i) → Pos d)
    (hnR : 0 < nR) (hε : 0 < ε) (hεR : ε ≤ nR) (hC : 0 ≤ C) (hC₀1 : 1 ≤ C₀) (hCC₀ : C ≤ C₀)
    (hη : 0 ≤ η) (hΛc : Continuous Λ) (hΛ0 : ∀ t, 0 ≤ Λ t)
    (hy : ∀ i α, ∀ t ∈ Icc 0 b, HasDerivWithinAt (fun τ => y τ i α) (w t i α) (Icc 0 b) t)
    (hw : ∀ i α, ∀ t ∈ Icc 0 b, HasDerivWithinAt (fun τ => w τ i α) (F t i α) (Icc 0 b) t)
    (hF : ∀ t ∈ Icc 0 b, ∑ i, anorm (1 - C₀ * ε * t) 1 (y t i) ≤ thr →
      ∑ i, anorm (1 - C₀ * ε * t) 0 (F t i) ≤
        C * Λ t * ∑ i, anorm (1 - C₀ * ε * t) 0 (y t i) +
          C * ε ^ 2 * ∑ i, anorm (1 - C₀ * ε * t) 2 (y t i) + η)
    (hM : (stabA nR ε C₀ y w 0 + η * b) *
        Real.exp (∫ τ in (0 : ℝ)..b, (nR + C₀ * ε + C * nR⁻¹ * Λ τ)) < ε * thr) :
    ∀ t ∈ Icc 0 b, stabA nR ε C₀ y w t ≤
      (stabA nR ε C₀ y w 0 + η * t) * Real.exp (∫ τ in (0 : ℝ)..t, (nR + C₀ * ε + C * nR⁻¹ * Λ τ)) := by
  have hY0 : ∀ t, 0 ≤ ∑ i, anorm (1 - C₀ * ε * t) 0 (y t i) := fun t =>
    Finset.sum_nonneg fun i _ => anorm_nonneg _ _ _
  have hY1 : ∀ t, 0 ≤ ∑ i, anorm (1 - C₀ * ε * t) 1 (y t i) := fun t =>
    Finset.sum_nonneg fun i _ => anorm_nonneg _ _ _
  have hW0 : ∀ t, 0 ≤ ∑ i, anorm (1 - C₀ * ε * t) 0 (w t i) := fun t =>
    Finset.sum_nonneg fun i _ => anorm_nonneg _ _ _
  have hbd : ∀ x ∈ Ico 0 b, stabA nR ε C₀ y w x ≤ ε * thr →
      stabD nR ε C₀ y w F x ≤ (nR + C₀ * ε + C * nR⁻¹ * Λ x) * stabA nR ε C₀ y w x + η := by
    intro x hx hxM
    have hYthr : ∑ i, anorm (1 - C₀ * ε * x) 1 (y x i) ≤ thr := by
      have h1 : ε * ∑ i, anorm (1 - C₀ * ε * x) 1 (y x i) ≤ ε * thr := by
        have := stabA_split nR ε C₀ y w x
        nlinarith [hY0 x, hW0 x]
      exact le_of_mul_le_mul_left h1 hε
    have hFx := hF x (Ico_subset_Icc_self hx) hYthr
    rw [stabA_split nR ε C₀ y w x]
    exact (stabD_le y w F x hε.le hεR hC₀1 hCC₀).trans
      (collect_le hnR hε.le hC (by linarith) (hΛ0 x) (hY0 x) (hY1 x) (hW0 x) hFx)
  have hK : Continuous (fun τ => nR + C₀ * ε + C * nR⁻¹ * Λ τ) :=
    continuous_const.add (continuous_const.mul hΛc)
  have hK0 : ∀ τ, 0 ≤ nR + C₀ * ε + C * nR⁻¹ * Λ τ := by
    intro τ
    have : 0 ≤ C₀ * ε := by positivity
    have : 0 ≤ C * nR⁻¹ * Λ τ := mul_nonneg (mul_nonneg hC (inv_nonneg.2 hnR.le)) (hΛ0 τ)
    linarith
  have hA0 : 0 ≤ stabA nR ε C₀ y w 0 := by
    rw [stabA_split]
    have := hY0 0; have := hY1 0; have := hW0 0
    positivity
  exact gronwall_touch (D := stabD nR ε C₀ y w F) (stab_cont y w F hy hw) hK hK0 hη hA0
    (stab_dini y w F hy hw hnR.le hε.le) hbd hM

end KineticRiesz.Impl.LaneA.ThClassStab
