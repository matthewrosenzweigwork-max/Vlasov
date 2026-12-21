module
public import KineticRiesz.Pro.MainCMid
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ H α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}


theorem integrated_FTC {l r : ℝ} (hlr : l ≤ r) {W G : ℝ → ℝ → ℝ}
    (hW : ∀ a, ContinuousOn (W a) (Icc l r))
    (hG : ContinuousOn (Function.uncurry G) (Icc (0:ℝ) 1 ×ˢ Icc l r))
    (hd : ∀ a, ∀ u ∈ Icc l r, HasDerivAt (fun b => W b u) (G a u) a) :
    (∫ u in l..r, W 1 u) - (∫ u in l..r, W 0 u) =
      ∫ a in (0:ℝ)..1, ∫ u in l..r, G a u := by
  have hi : Integrable (Function.uncurry G)
      ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioc l r))) := by
    rw [Measure.prod_restrict]
    exact (hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp only [intervalIntegral.integral_of_le hlr,
    intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)]
  rw [integral_integral_swap hi,←integral_sub ((hW 1).integrableOn_compact isCompact_Icc
    |>.mono_set Ioc_subset_Icc_self) ((hW 0).integrableOn_compact isCompact_Icc
    |>.mono_set Ioc_subset_Icc_self)]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  have hu' := Ioc_subset_Icc_self hu
  have hc : ContinuousOn (fun a => G a u) (Icc (0:ℝ) 1) :=
    hG.comp (continuous_id.prodMk continuous_const).continuousOn (fun a ha => ⟨ha,hu'⟩)
  rw [←intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hd a u hu')
    (hc.intervalIntegrable_of_Icc zero_le_one)).symm

#print axioms integrated_FTC
end KineticRiesz.Pro.MainC
