module
public import KineticRiesz.Pro.MainCAE
public import KineticRiesz.Pro.MainCVarying

/-! Per-scale contribution of the transport error and of the clipping event.
The error on the right is computed from primitives and kernels, not prescribed. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
noncomputable section

theorem clipped_error {l : ℝ} (hl : 0 < l) (u V G : ℝ) :
    |V - clipSlope l u * G| ≤ |V - G| + if l < |u| then |V| else 0 := by
  have h := slope_mem l u
  split_ifs with hlt
  · rw [show V - clipSlope l u * G =
        clipSlope l u * (V - G) + (1 - clipSlope l u) * V by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h.1, abs_of_nonneg (sub_nonneg.mpr h.2)]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) h.2)
      (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ h.1))
  · rw [slope_one hl (le_of_not_gt hlt), one_mul, add_zero]

def residual (s : Finset ℕ) (l S V G : ℕ → ℝ) (M U W : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (|U - W - ∑ j ∈ s, V j| - M) +
    ∑ j ∈ s, ENNReal.ofReal (|V j - G j| + if l j < |S j| then |V j| else 0)

theorem excess_le {s : Finset ℕ} {l : ℕ → ℝ} (hl : ∀ j ∈ s, 0 < l j)
    (S V G : ℕ → ℝ) (M U W a : ℝ) :
    ENNReal.ofReal (|U - ∑ j ∈ s, clipSlope (l j) (S j) * G j| - (a + M)) ≤
      ENNReal.ofReal (|W| - a) + residual s l S V G M U W := by
  let R := U - W - ∑ j ∈ s, V j
  let E := fun j => |V j - G j| + if l j < |S j| then |V j| else 0
  have he : U - ∑ j ∈ s, clipSlope (l j) (S j) * G j =
      W + (R + ∑ j ∈ s, (V j - clipSlope (l j) (S j) * G j)) := by
    rw [Finset.sum_sub_distrib]
    unfold R
    ring
  have hE : ∀ j ∈ s, 0 ≤ E j := by
    intro j _
    unfold E
    split_ifs <;> positivity
  have hh : |U - ∑ j ∈ s, clipSlope (l j) (S j) * G j| ≤ |W| + (|R| + ∑ j ∈ s, E j) := by
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans
      (add_le_add le_rfl ?_)))
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj =>
      clipped_error (hl j hj) (S j) (V j) (G j))
  refine le_trans (ENNReal.ofReal_le_ofReal (show
    |U - ∑ j ∈ s, clipSlope (l j) (S j) * G j| - (a + M) ≤
    (|W| - a) + (|R| - M + ∑ j ∈ s, E j) by linarith)) ?_
  refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl (ENNReal.ofReal_add_le.trans ?_))
  rw [ENNReal.ofReal_sum_of_nonneg hE]
  exact le_rfl

theorem limsup_add_enn {W U V : ℕ → ℝ≥0∞} (h : ∀ᶠ n in atTop, W n ≤ U n + V n) :
    limsup W atTop ≤ limsup U atTop + limsup V atTop := by
  rw [← tsub_le_iff_right, limsup_eq_iInf_iSup_of_nat (u := U)]
  refine le_iInf fun i => ?_
  rw [tsub_le_iff_right, ← tsub_le_iff_left, limsup_eq_iInf_iSup_of_nat (u := V)]
  refine le_iInf fun j => ?_
  rw [tsub_le_iff_left]
  refine limsup_le_of_le (h := ?_)
  filter_upwards [h, eventually_ge_atTop i, eventually_ge_atTop j] with n hn hi hj
  exact hn.trans (add_le_add (le_iSup₂_of_le n hi le_rfl) (le_iSup₂_of_le n hj le_rfl))

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

def scaleResidual (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ) {N : ℕ}
    (D : Finset ℕ) (l : ℕ → ℝ) (S : ℕ → ℝ × Config d N → ℝ)
    (V : ℕ → ℝ → Config d N → ℝ) (b : ℝ → Phase d → Phase d → ℝ)
    (M t : ℝ) (Z : Config d N) : ℝ≥0∞ :=
  residual D l (fun j => S j (t,Z)) (fun j => V j t Z)
    (fun j => material K (S j) t Z) M (ustat (fluct K (f t)) Z) (ustat (b t) Z)

theorem integral_excess_le (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT : 0 < (T : ℝ))
    (hsol : IsWeightedCharSol K w f₀ T f Φ) {N : ℕ} (hN : 2 ≤ N)
    {D : Finset ℕ} {l : ℕ → ℝ} (hl : ∀ j ∈ D, 0 < l j)
    {S : ℕ → ℝ × Config d N → ℝ}
    (hS : ∀ j ∈ D, LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ univ) (S j))
    (V : ℕ → ℝ → Config d N → ℝ) (b : ℝ → Phase d → Phase d → ℝ)
    (hm : Measurable (fun p : ℝ × Phase d × Phase d => b p.1 p.2.1 p.2.2))
    (a M : ℝ) :
    ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z, ENNReal.ofReal
      (|logDerivAlong (newtonField K) (corrected f D l S) t Z| - (a + M))
        ∂prodLaw (f t) N ≤
    (∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z, ENNReal.ofReal (|ustat (b t) Z| - a) ∂prodLaw (f t) N) +
    ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z, scaleResidual K f D l S V b M t Z ∂prodLaw (f t) N := by
  obtain ⟨F,hFm,hF⟩ := ustat_time_extension hsol hf₀ N b hm a
  have hfc : (∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z,
      ENNReal.ofReal (|ustat (b t) Z| - a) ∂prodLaw (f t) N) =
      ∫⁻ t in Icc (0 : ℝ) T, F t := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hF t ht).symm
  rw [hfc, ← lintegral_add_left hFm]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    log_corrected_ae hd hK2 hs hKb hr hw hf₀ hT hsol hN l hS] with t ht hZ
  have hu : Measurable (fun Z : Config d N => ustat (b t) Z) := by
    unfold ustat
    have hcoord : ∀ i, Measurable (fun Z : Config d N => Z i) := fun i => measurable_pi_apply i
    have ht' : Measurable (fun _ : Config d N => t) := measurable_const
    exact measurable_const.mul (Finset.measurable_sum _ fun r _ =>
      hm.comp (ht'.prodMk ((hcoord r.1).prodMk (hcoord r.2))))
  have ha : Measurable (fun Z : Config d N => ENNReal.ofReal (|ustat (b t) Z| - a)) := ((continuous_abs.measurable.comp hu).sub_const a).ennreal_ofReal
  rw [hF t ht, ← lintegral_add_left ha]
  apply lintegral_mono_ae
  filter_upwards [hZ] with Z h
  rw [h]
  exact excess_le hl (fun j => S j (t,Z)) (fun j => V j t Z)
    (fun j => material K (S j) t Z) M _ _ a

#print axioms integral_excess_le
#print axioms limsup_add_enn
end
end KineticRiesz.Pro.MainC
