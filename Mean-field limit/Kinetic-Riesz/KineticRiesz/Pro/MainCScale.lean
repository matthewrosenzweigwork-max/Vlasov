module
public import KineticRiesz.Pro.MainCDyadic
public import KineticRiesz.Pro.MainCTail
public import KineticRiesz.Pro.MainCQuantitative

/-! Cancellation of the retained-scale force in the unmatched statistic. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneE.Criterion

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

noncomputable def finiteKernel (K : Pos d → Pos d) (χ : Pos d → ℝ)
    (f : ℝ → Phase d → ℝ) (i k : ℕ) (a : ℕ → ℝ → Phase d → Phase d → ℝ)
    (t : ℝ) (z y : Phase d) : ℝ :=
  fluct (Kfar K χ ((2 : ℝ) ^ (-(i : ℝ)))) (f t) z y +
    ∑ j ∈ Finset.Ico i k, a j t z y

noncomputable def scaleForce (K : Pos d → Pos d) (χ : Pos d → ℝ)
    (f : ℝ → Phase d → ℝ) (a : ℕ → ℝ → Phase d → Phase d → ℝ)
    (μ : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) (Z : Config d N) : ℝ :=
  ustat (fluct (Kr K χ ((2 : ℝ) ^ (-(j : ℝ)))) (f t)) Z - ustat (a j t) Z - μ j t

theorem finite_ustat (K : Pos d → Pos d) (χ : Pos d → ℝ) (f : ℝ → Phase d → ℝ)
    (i k : ℕ) (a : ℕ → ℝ → Phase d → Phase d → ℝ) (t : ℝ) (Z : Config d N) :
    ustat (finiteKernel K χ f i k a t) Z =
      ustat (fluct (Kfar K χ ((2 : ℝ) ^ (-(i : ℝ)))) (f t)) Z +
        ∑ j ∈ Finset.Ico i k, ustat (a j t) Z := by
  unfold finiteKernel ustat
  rw [Finset.sum_add_distrib, mul_add]
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum]

theorem unmatched_eq {T : ℝ} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hχ : IsRadialCutoff χ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {i k : ℕ} (hi : i ≤ k) (a : ℕ → ℝ → Phase d → Phase d → ℝ)
    (μ : ℕ → ℝ → ℝ) (Z : Config d N) :
    ustat (fluct K (f t)) Z - ustat (finiteKernel K χ f i k a t) Z -
      (∑ j ∈ Finset.Ico i k, scaleForce K χ f a μ j t Z) =
    ustat (fluct (near K χ ((2 : ℝ) ^ (-(k : ℝ)))) (f t)) Z +
      ∑ j ∈ Finset.Ico i k, μ j t := by
  rw [dyadic_identity hsol hχ ht hi, finite_ustat]
  simp only [scaleForce, Finset.sum_sub_distrib]
  ring

theorem unmatched_tendsto (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) {T : ℝ≥0}
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hχ : IsRadialCutoff χ)
    {c : ℝ} (hc : 0 < c) (hcd : 1 < c * ((d : ℝ) - (1 + s)))
    {i : ℕ} {k : ℕ → ℕ} (hi : ∀ N, i ≤ k N)
    (hR : ∀ᶠ N in atTop, (2 : ℝ) ^ (-((k N : ℕ) : ℝ)) ≤ (N : ℝ) ^ (-c))
    (a : ℕ → ℕ → ℝ → Phase d → Phase d → ℝ) (μ : ℕ → ℕ → ℝ → ℝ) {M : ℝ}
    (hμ : ∀ N, ∀ t ∈ Icc (0 : ℝ) T, |∑ j ∈ Finset.Ico i (k N), μ N j t| ≤ M) :
    Tendsto (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z,
      ENNReal.ofReal (|ustat (fluct K (f t)) Z - ustat (finiteKernel K χ f i (k N) (a N) t) Z -
        (∑ j ∈ Finset.Ico i (k N), scaleForce K χ f (a N) (μ N) j t Z)| - M)
          ∂prodLaw (f t) N) atTop (𝓝 0) := by
  have htail := tail_tendsto hd hK2 hs hKb hr hw hf₀ hT hsol hχ hc hcd
    (r := fun N => (2 : ℝ) ^ (-((k N : ℕ) : ℝ))) (hR.mono fun N h => ⟨by positivity,h⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun N => ?_)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  refine lintegral_mono fun Z => ?_
  rw [unmatched_eq hsol hχ ht (hi N), Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mpr
    ((abs_add_le _ _).trans (add_le_add le_rfl (hμ N t ht))))

#print axioms unmatched_tendsto
end KineticRiesz.Pro.MainC
