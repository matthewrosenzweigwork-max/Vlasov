module

public import KineticRiesz.Pro.ThMainWeight
public import KineticRiesz.Impl.LaneE.FlowFinLip
public import KineticRiesz.Impl.LaneA.LemEstAngMom
public import KineticRiesz.Impl.LaneC.ThmMainEasyImpliesLength

/-! Smooth compactly supported data satisfy the length hypotheses of thm:main. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz MeasureTheory Set
open scoped ENNReal NNReal
variable {d : ℕ}

theorem compact_Cb {g : Phase d → ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hc : HasCompactSupport g) : IsCb2Half d g := by
  obtain ⟨C,hC,hb⟩ := Impl.LaneE.N6Top.exists_bound_upto hg hc 3
  have hg3 : ContDiff ℝ (2+1 : ℕ) g := by exact_mod_cast contDiff_infty.1 hg 3
  have hg2 : ContDiff ℝ 2 g := hg3.of_le (by norm_num)
  let H : ℝ≥0 := ⟨2*C, by positivity⟩
  refine ⟨hg2, ⟨C, fun z => ⟨?_,?_,hb 2 (by decide) z⟩⟩, ⟨H, ?_⟩⟩
  · simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hb 0 (by decide) z
  · simpa only [norm_iteratedFDeriv_one] using hb 1 (by decide) z
  · intro x y
    have hL := Impl.LaneE.FlowFin.norm_sub_iteratedFDeriv_mv hg3 (hb 3 le_rfl) x y
    have h : ‖iteratedFDeriv ℝ 2 g x - iteratedFDeriv ℝ 2 g y‖ ≤
        2*C * ‖x-y‖ ^ (1/2 : ℝ) := by
      rcases le_total ‖x-y‖ 1 with h|h
      · exact hL.trans (mul_le_mul (by linarith) (Real.self_le_rpow_of_le_one
          (norm_nonneg _) h (by norm_num)) (norm_nonneg _) (by positivity))
      · refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
          (Real.one_le_rpow h (by norm_num)))
        exact (norm_sub_le _ _).trans (by linarith [hb 2 (by decide) x, hb 2 (by decide) y])
    simp only [edist_dist, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h

theorem compact_length {f : Phase d → ℝ} (hf : IsProbDensity f)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hcs : HasCompactSupport f) :
    ∃ w, IsAdmissibleWeight w ∧ IsLengthAdmissible w f := by
  obtain ⟨w,hw,hw'⟩ := exists_wt d
  let g := fun z => f z / w z
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro hcs fun z hz => ?_
    simp [g, image_eq_zero_of_notMem_tsupport hz]
  have hgs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := hsm.div hw' (fun z => (hw.1 z).ne')
  refine ⟨w,hw,Impl.LaneC.thm_main_easy_implies_length w f hw
    ⟨g,fun z => div_nonneg (hf.1 z) (hw.1 z).le,compact_Cb hgs hgc,?_,hf.2.2⟩⟩
  intro z
  exact (mul_div_cancel₀ _ (hw.1 z).ne').symm

#print axioms compact_length
