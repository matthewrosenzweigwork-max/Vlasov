module

public import KineticRiesz.Impl.LaneA.ThClassContour
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# th:class TC-17a layer 2b (author A): Fourier decay on the box from holomorphy in one angular coordinate

Suppose `ψ` is holomorphic in coordinate `ℓ` on the strip `|Im ζ_ℓ| ≤ η`, with the other coordinates real, and is
`2π`-periodic in `ζ_ℓ`. Suppose also that `‖ψ‖ ≤ G(Re ζ)` on the strip. Then
`‖∫_{[0,2π]^q} e^{-ik·α} ψ(α) dα‖ ≤ e^{-η|k_ℓ|} ∫ G`. This is the contour displacement of eq:strip (l.4676-4683)
in coordinate `ℓ` only. Mathlib plus layer 2 (ThClassContour).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Complex intervalIntegral

namespace KineticRiesz.Impl.LaneA.ThClassStrip

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- The real point `α`, with coordinate `ℓ` moved by `c i`. -/
noncomputable def cshift {n : ℕ} (α : Fin n → ℝ) (l : Fin n) (c : ℝ) : Fin n → ℂ :=
  Function.update (fun j => (α j : ℂ)) l ((α l : ℂ) + c * I)

theorem cshift_zero {n : ℕ} (α : Fin n → ℝ) (l : Fin n) : cshift α l 0 = fun j => (α j : ℂ) := by
  simp [cshift]

omit [CompleteSpace V] in
theorem norm_fourier_box_le {m : ℕ} (l : Fin (m + 1)) (k : Fin (m + 1) → ℤ) {η : ℝ} (hη : 0 ≤ η)
    {ψ : (Fin (m + 1) → ℂ) → V} {G : (Fin (m + 1) → ℝ) → ℝ}
    (hdiff : ∀ (α : Fin (m + 1) → ℝ) (c : ℝ), |c| ≤ η → DifferentiableAt ℂ ψ (cshift α l c))
    (hper : ∀ z : Fin (m + 1) → ℂ, ψ (Function.update z l (z l + 2 * Real.pi)) = ψ z)
    (hGc : ContinuousOn G (tbox (m + 1)))
    (hbound : ∀ α ∈ tbox (m + 1), ∀ c : ℝ, |c| ≤ η → ‖ψ (cshift α l c)‖ ≤ G α) :
    ‖∫ α in tbox (m + 1), Complex.exp (-((∑ j, (k j : ℝ) * α j : ℝ) : ℂ) * I) • ψ (fun j => (α j : ℂ))‖ ≤
      Real.exp (-(η * |(k l : ℝ)|)) * ∫ α in tbox (m + 1), G α := by
  have hbox : IsCompact (tbox (m + 1)) := isCompact_univ_pi fun _ => isCompact_Icc
  have hcof : Continuous fun α : Fin (m + 1) → ℝ => fun j => (α j : ℂ) :=
    continuous_pi fun j => continuous_ofReal.comp (continuous_apply j)
  have hψc : Continuous fun α : Fin (m + 1) → ℝ => ψ (fun j => (α j : ℂ)) := by
    refine continuous_iff_continuousAt.2 fun α => ?_
    have := (hdiff α 0 (by simpa using hη)).continuousAt
    rw [cshift_zero] at this
    exact this.comp hcof.continuousAt
  have hF : IntegrableOn (fun α : Fin (m + 1) → ℝ =>
      Complex.exp (-((∑ j, (k j : ℝ) * α j : ℝ) : ℂ) * I) • ψ (fun j => (α j : ℂ))) (tbox (m + 1)) := by
    refine (Continuous.continuousOn ?_).integrableOn_compact hbox
    refine Continuous.smul ?_ hψc
    fun_prop
  refine norm_box_le_of_slices l (Real.exp_pos _).le hF (hGc.integrableOn_compact hbox) ?_
  intro rest hrest
  set β : Fin (m + 1) → ℝ := l.insertNth 0 rest with hβ
  have hβl : β l = 0 := by simp [hβ]
  have hins : ∀ t : ℝ, l.insertNth t rest = Function.update β l t := by
    intro t; rw [hβ, Fin.update_insertNth]
  set A : ℝ := ∑ j, (k j : ℝ) * β j with hA
  have hsum : ∀ t : ℝ, ∑ j, (k j : ℝ) * Function.update β l t j = A + (k l : ℝ) * t := by
    intro t
    rw [hA, Fin.sum_univ_succAbove _ l, Fin.sum_univ_succAbove _ l, hβl]
    simp only [Function.update_self, mul_zero, zero_add]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.update_of_ne (Fin.succAbove_ne l i)]
  set z₀ : Fin (m + 1) → ℂ := fun j => (β j : ℂ) with hz₀
  have hz : ∀ (t : ℝ) (w : ℂ), Function.update (fun j => ((Function.update β l t j : ℝ) : ℂ)) l w =
      Function.update z₀ l w := by
    intro t w; funext j
    rcases eq_or_ne j l with rfl | hj
    · simp
    · simp [Function.update_of_ne hj, hz₀]
  have hreal : ∀ t : ℝ, (fun j => ((Function.update β l t j : ℝ) : ℂ)) = Function.update z₀ l (t : ℂ) := by
    intro t
    rw [← hz t (t : ℂ)]
    funext j
    rcases eq_or_ne j l with rfl | hj
    · simp
    · simp [Function.update_of_ne hj]
  set h : ℂ → V := fun ζ => Complex.exp (-((A : ℂ) + (k l : ℂ) * ζ) * I) • ψ (Function.update z₀ l ζ) with hh
  have hF_eq : ∀ t : ℝ, Complex.exp (-((∑ j, (k j : ℝ) * (l.insertNth t rest : Fin (m + 1) → ℝ) j : ℝ) : ℂ) * I) •
      ψ (fun j => (((l.insertNth t rest : Fin (m + 1) → ℝ) j : ℝ) : ℂ)) = h t := by
    intro t
    rw [hins, hsum, hreal, hh]
    push_cast; rfl
  set c : ℝ := if 0 ≤ (k l : ℝ) then -η else η with hc
  have hcη : |c| = η := by
    rw [hc]; split_ifs <;> simp [abs_of_nonneg hη]
  have hkc : (k l : ℝ) * c = -(η * |(k l : ℝ)|) := by
    rw [hc]; split_ifs with h0
    · rw [abs_of_nonneg h0]; ring
    · rw [abs_of_neg (not_le.1 h0)]; ring
  -- the point `update z₀ l ζ` is a `cshift`
  have hpt : ∀ ζ : ℂ, Function.update z₀ l ζ = cshift (Function.update β l ζ.re) l ζ.im := by
    intro ζ
    rw [cshift, hz]
    simp [Complex.re_add_im]
  have hd : DifferentiableOn ℂ h (uIcc (0 : ℝ) (2 * Real.pi) ×ℂ uIcc (0 : ℝ) c) := by
    intro ζ hζ
    have him : |ζ.im| ≤ η := by
      rw [← hcη]
      have := hζ.2
      rw [Set.mem_preimage, Set.mem_uIcc] at this
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
    have hψd : DifferentiableAt ℂ (fun ζ => ψ (Function.update z₀ l ζ)) ζ := by
      have h1 := hdiff (Function.update β l ζ.re) ζ.im him
      rw [← hpt] at h1
      exact h1.comp ζ (hasFDerivAt_update z₀ ζ).differentiableAt
    refine DifferentiableAt.differentiableWithinAt ?_
    exact DifferentiableAt.smul (by fun_prop) hψd
  have hper' : ∀ y : ℝ, h ((2 * Real.pi : ℝ) + y * I) = h (y * I) := by
    intro y
    have he : Complex.exp (-((A : ℂ) + (k l : ℂ) * ((2 * Real.pi : ℝ) + y * I)) * I) =
        Complex.exp (-((A : ℂ) + (k l : ℂ) * (y * I)) * I) := by
      have : -((A : ℂ) + (k l : ℂ) * ((2 * Real.pi : ℝ) + y * I)) * I =
          -((A : ℂ) + (k l : ℂ) * (y * I)) * I + ((-(k l) : ℤ) : ℂ) * (2 * Real.pi * I) := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hp : ψ (Function.update z₀ l ((2 * Real.pi : ℝ) + y * I)) = ψ (Function.update z₀ l (y * I)) := by
      have := hper (Function.update z₀ l (y * I))
      rw [Function.update_idem, Function.update_self] at this
      rw [← this]; congr 2; push_cast; ring
    simp only [hh, he, hp]
  have hshift := intervalIntegral_eq_shift hd hper'
  have hGs : ContinuousOn (fun t : ℝ => G (Function.update β l t)) (uIcc 0 (2 * Real.pi)) := by
    refine hGc.comp ((continuous_const (y := β)).update l continuous_id :
      Continuous fun t : ℝ => Function.update β l t).continuousOn ?_
    intro t ht
    rw [uIcc_of_le (by positivity)] at ht
    rw [← hins]
    intro j _
    rcases Fin.eq_self_or_eq_succAbove l j with rfl | ⟨i, rfl⟩
    · simpa using ht
    · simpa using hrest i (mem_univ _)
  calc ‖∫ t in (0 : ℝ)..2 * Real.pi, Complex.exp (-((∑ j, (k j : ℝ) * (l.insertNth t rest : Fin (m + 1) → ℝ) j : ℝ) : ℂ) * I) •
          ψ (fun j => (((l.insertNth t rest : Fin (m + 1) → ℝ) j : ℝ) : ℂ))‖
      = ‖∫ t in (0 : ℝ)..2 * Real.pi, h (t + c * I)‖ := by
        rw [← hshift]; congr 1; exact intervalIntegral.integral_congr fun t _ => hF_eq t
    _ ≤ ∫ t in (0 : ℝ)..2 * Real.pi, Real.exp (-(η * |(k l : ℝ)|)) * G (Function.update β l t) := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by positivity) ?_
          ((hGs.intervalIntegrable).const_mul _)
        refine Filter.Eventually.of_forall fun t ht => ?_
        have htI : t ∈ Icc (0 : ℝ) (2 * Real.pi) := Ioc_subset_Icc_self ht
        have hmem : Function.update β l t ∈ tbox (m + 1) := by
          rw [← hins]
          intro j _
          rcases Fin.eq_self_or_eq_succAbove l j with rfl | ⟨i, rfl⟩
          · simpa using htI
          · simpa using hrest i (mem_univ _)
        have hb := hbound _ hmem c hcη.le
        have hp2 : cshift (Function.update β l t) l c = Function.update z₀ l ((t : ℂ) + c * I) := by
          rw [cshift, hz]; simp
        rw [hp2] at hb
        rw [hh]
        simp only
        rw [norm_smul, Complex.norm_exp]
        have hre : (-((A : ℂ) + (k l : ℂ) * ((t : ℂ) + c * I)) * I).re = -(η * |(k l : ℝ)|) := by
          rw [← hkc]; simp
        rw [hre]
        exact mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = Real.exp (-(η * |(k l : ℝ)|)) * ∫ t in (0 : ℝ)..2 * Real.pi, G (l.insertNth t rest) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        exact intervalIntegral.integral_congr fun t _ => by rw [hins]

end KineticRiesz.Impl.LaneA.ThClassStrip
