module
public import KineticRiesz.Pro.MainPSpatial
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

namespace Fine

theorem line_window {G : ℝ → Config d N → ℝ} (hG : Family G)
    {z v : Config d N} {D : ℝ → ℝ} (hh : 0 < h) (ht : 0 ≤ t)
    (hd : ∀ᵐ u ∂volume.restrict (Ioc (max (t-h) 0) t),
      HasDerivAt (fun r : ℝ => G u (z + (r-1) • v)) (D u) 1) :
    IntervalIntegrable (fun u => (1-(t-u)/h)*D u) volume (max (t-h) 0) t ∧
    HasDerivAt (fun r : ℝ => window (fun u => G u (z + (r-1) • v)) h t)
      (∫ u in max (t-h) 0..t, (1-(t-u)/h)*D u) 1 := by
  let l := max (t-h) 0
  have hlt : l ≤ t := max_le (sub_le_self _ hh.le) ht
  let f (r : ℝ) := z + (r-1) • v
  have hf : LocallyLipschitz f := (show ContDiff ℝ 1 f by unfold f; fun_prop).locallyLipschitz
  have hC : IsCompact (Icc (0:ℝ) 2) := isCompact_Icc
  obtain ⟨L,hL⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hC
  obtain ⟨A,hA⟩ := hG.lip _ (isCompact_Icc (a := l) (b := t)) _ (hC.image hf.continuous)
  let w (u : ℝ) := if u ∈ Ioc l t then 1-(t-u)/h else 0
  have hb (u) : |w u| ≤ 1 := by
    unfold w
    split
    · rename_i hu
      have h1 : (t-u)/h ≤ 1 := (div_le_iff₀ hh).mpr (by
        linarith [(le_max_left (t-h) 0).trans hu.1.le])
      have h0 : 0 ≤ (t-u)/h := div_nonneg (sub_nonneg.mpr hu.2) hh.le
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · simp
  let μ := volume.restrict (Ioc l t)
  have hc (r) : Continuous (fun u => G u (f r)) := hG.cont.comp (continuous_id.prodMk continuous_const)
  have he (r) : (fun u => w u * G u (f r)) =ᵐ[μ] fun u => (1-(t-u)/h)*G u (f r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simp only [w,ite_eq_left hu]
  have hi (r) : Integrable (fun u => w u * G u (f r)) μ :=
    ((show Continuous fun u => (1-(t-u)/h)*G u (f r) from
      (by fun_prop : Continuous fun u => 1-(t-u)/h).mul (hc r)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self).congr (he r).symm
  have hLi (r) (hr : r ∈ Icc (0:ℝ) 2) (s) (hs : s ∈ Icc (0:ℝ) 2) (u) :
      |w u * G u (f r) - w u * G u (f s)| ≤ (A:ℝ) * L * |r-s| := by
    by_cases hu : u ∈ Ioc l t
    · rw [← mul_sub,abs_mul,← Real.dist_eq,← Real.dist_eq,mul_assoc]
      exact (mul_le_of_le_one_left dist_nonneg (hb _)).trans
        (((hA u (Ioc_subset_Icc_self hu)).dist_le_mul _ (mem_image_of_mem _ hr) _
          (mem_image_of_mem _ hs)).trans (mul_le_mul_of_nonneg_left (hL.dist_le_mul _ hr _ hs) A.2))
    · simp only [w,ite_eq_right hu,zero_mul,sub_self,abs_zero]; positivity
  have hm : ∀ᵐ u ∂μ, HasDerivAt (fun r => w u * G u (f r)) ((1-(t-u)/h)*D u) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,hd] with u hu hud
    simpa only [w,ite_eq_left hu] using hud.const_mul (1-(t-u)/h)
  obtain ⟨hi',hd'⟩ := deriv_lip_integral (ν := μ) (τ := 2) (t := 1)
    (F := fun r u => w u * G u (f r)) (by constructor <;> norm_num)
    (fun r _ => hi r) hLi hm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlt,intervalIntegral.integral_of_le hlt]
  refine ⟨hi',hd'.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)⟩
  change (∫ u in l..t, (1-(t-u)/h)*G u (f r)) = _
  rw [intervalIntegral.integral_of_le hlt]
  exact integral_congr_ae (he r).symm

#print axioms line_window
end Fine
end KineticRiesz.Pro.MainC
