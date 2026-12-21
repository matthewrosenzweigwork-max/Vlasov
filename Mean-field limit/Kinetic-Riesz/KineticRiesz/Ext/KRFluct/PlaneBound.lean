module
public import KineticRiesz.Ext.KRFluct.Plane
public import KineticRiesz.Ext.KRField.SourceMoment

/-! Uniform Fourier force moment. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open KineticRiesz.Impl.LaneE.Criterion (isProbabilityMeasure_densMeas_sol measurable_kernel)
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
theorem kick_norm (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ N, 2 ≤ N → ∀ t ∈ Icc (0:ℝ) T, ∀ ξ : PhaseE d,
      ∀ L : ℂ →L[ℝ] ℝ, ‖L‖ ≤ 1 →
      eLpNorm (kick K (f t) (L ∘ plane ξ)) (ENNReal.ofReal (7/5)) (prodLaw (f t) N) ≤
        M * ENNReal.ofReal (1+‖ξ‖^2) := by
  obtain ⟨A,hA,hfA⟩ := centeredForce_control hd hK2 hs hKb hr hw hf hsol hZ
  obtain ⟨B,hB,hfB⟩ := source_moment hd hK2 hs hKb hr hw hf hsol hZ
  obtain ⟨C,hC,hD⟩ := planeDeriv_norm_le d
  refine ⟨32 * (A * ENNReal.ofReal (C+1)) + B, by finiteness, ?_⟩
  intro N hN t ht ξ L hL
  have := isProbabilityMeasure_densMeas_sol hf hsol ht
  have : IsProbabilityMeasure (prodLaw (f t) N) := by unfold prodLaw; infer_instance
  let ν := 1 + ‖ξ‖^2
  have hν : 1 ≤ ν := le_add_of_nonneg_right (sq_nonneg _)
  have hν0 : 0 < ν := zero_lt_one.trans_le hν
  let g := L ∘ plane ξ
  have hg : ContDiff ℝ 1 g := contDiff_projected_plane L ξ
  have hg1 (x : Phase d) : |g x| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    have hh := L.le_opNorm (plane ξ x)
    rw [plane, Complex.norm_exp_ofReal_mul_I,mul_one] at hh
    exact hh.trans hL
  have hg2 (x : Phase d) : |g x| ≤ (C+1) * ν ∧ ‖fderiv ℝ g x‖ ≤ (C+1) * ν := by
    refine ⟨(hg1 x).trans (one_le_mul_of_one_le_of_one_le (by linarith) hν), ?_⟩
    rw [show g = L ∘ plane ξ from rfl, projected_plane_deriv]
    refine (L.opNorm_comp_le (planeDeriv ξ x)).trans ?_
    calc _ ≤ 1 * (C * ν) := by gcongr; exact hD ξ x
      _ ≤ _ := by nlinarith
  obtain ⟨_,hcent,hNorm⟩ := hfA t ht g _ hg (fun x => (hg2 x).2)
  have hp : 1 ≤ ENNReal.ofReal (7/5) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hp2 : ENNReal.ofReal (7/5) ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  rw [kick_eq hd hK2 hs hKb hr hw hf hsol hZ ⟨t,ht⟩ g hg hg2 hN, add_mul]
  refine (eLpNorm_add_le hp).trans (add_le_add ?_ ?_)
  · refine (residual_eLpNorm N hN hcent (p := 7/5) (by norm_num) (by norm_num)).trans ?_
    have hr : (N:ℝ) ^ (2 / ((7:ℝ)/5) - 3 / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have he : ENNReal.ofReal (32 * (N:ℝ) ^ (2 / ((7:ℝ)/5) - 3 / 2)) ≤ 32 := by
      refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 32))).trans ?_
      norm_num
    refine (mul_le_mul' he hNorm).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C+1)]
    simp only [mul_assoc,ν]
  · refine (eLpNorm_le_eLpNorm_of_exponent_le hp2).trans ((hfB t ht g hg hg1 N).trans ?_)
    exact le_mul_of_one_le_right' (by simpa using ENNReal.ofReal_le_ofReal hν)
