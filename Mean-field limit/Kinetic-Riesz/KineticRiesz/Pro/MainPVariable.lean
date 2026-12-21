module
public import KineticRiesz.Pro.MainPDef
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiating a triangular time integral with an additional moving parameter. -/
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

theorem slope_window {g : ℝ → ℝ → ℝ} (hg : ∀ t, Continuous (g t)) (hh : 0 < h)
    {C : ℝ} (hl : ∀ u ∈ Icc (0:ℝ) T, ∀ v ∈ Icc (0:ℝ) T,
      |g v u - g t u| ≤ C * |v-t|)
    (ht : t ∈ Ioo (0:ℝ) T) {D : ℝ → ℝ}
    (hd : ∀ᵐ u ∂volume.restrict (Ioc (max (t-h) 0) t), HasDerivAt (fun v => g v u) (D u) t) :
    HasDerivAt (fun v => window (g v) h v - window (g t) h v)
      (∫ u in max (t-h) 0..t, (1-(t-u)/h) * D u) t := by
  let l (v : ℝ) := max (v-h) 0
  let E (v : ℝ) := Ioc (l v) v
  let μ := volume.restrict (Icc (0:ℝ) T)
  have hs (v) (hv : v ∈ Icc (0:ℝ) T) : E v ⊆ Icc (0:ℝ) T :=
    fun u hu => ⟨(le_max_right _ _).trans hu.1.le,hu.2.trans hv.2⟩
  have hlt (v) (hv : v ∈ Icc (0:ℝ) T) : l v ≤ v :=
    max_le (sub_le_self _ hh.le) hv.1
  have hw (v) (hv : v ∈ Icc (0:ℝ) T) {F : ℝ → ℝ} :
      (∫ u, (E v).indicator F u ∂μ) = ∫ u in l v..v, F u := by
    rw [integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le (hlt v hv)]
    unfold μ
    rw [Measure.restrict_restrict_of_subset (hs v hv)]
  let q (v u : ℝ) := (E v).indicator (fun u => (1-(v-u)/h) * slope (fun v => g v u) t v) u
  have he (v) (hv : v ∈ Icc (0:ℝ) T) :
      slope (fun v => window (g v) h v - window (g t) h v) t v = ∫ u, q v u ∂μ := by
    have hc (x) : Continuous fun u => (1-(v-u)/h)*g x u := by have := hg x; fun_prop
    unfold q
    rw [hw v hv,slope_def_field,sub_self,sub_zero,window,window,
      ← intervalIntegral.integral_sub ((hc v).intervalIntegrable _ _) ((hc t).intervalIntegrable _ _),
      div_eq_mul_inv,← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [slope_def_field,div_eq_mul_inv]; ring
  let p := (E t).indicator fun u => (1-(t-u)/h)*D u
  have ht' := Ioo_subset_Icc_self ht
  have hn : ∀ᶠ v in 𝓝[≠] t, v ∈ Icc (0:ℝ) T :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  have hi : IsFiniteMeasure μ := by unfold μ; infer_instance
  have lim : Tendsto (fun v => ∫ u, q v u ∂μ) (𝓝[≠] t) (𝓝 (∫ u, p u ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_ (integrable_const _) ?_
    · refine Eventually.of_forall fun v => Measurable.aestronglyMeasurable ?_
      have hsl : Continuous fun u => slope (fun v => g v u) t v := by
        simp only [slope_def_field]
        exact ((hg v).sub (hg t)).div_const _
      exact (show Continuous fun u => (1-(v-u)/h) * slope (fun v => g v u) t v by
        exact (by fun_prop : Continuous fun u => 1-(v-u)/h).mul hsl).measurable.indicator measurableSet_Ioc
    · filter_upwards [hn,self_mem_nhdsWithin] with v hv hv'
      have hvt : 0 < |v-t| := abs_pos.mpr (sub_ne_zero.mpr (show v ≠ t from hv'))
      have hc : 0 ≤ C := nonneg_of_mul_nonneg_left
        ((abs_nonneg _).trans (hl t ht' v hv)) hvt
      refine ae_of_all _ fun u => ?_
      by_cases hu : u ∈ E v
      · unfold q; rw [indicator_of_mem hu,Real.norm_eq_abs,abs_mul,slope_def_field,abs_div]
        have h1 : (v-u)/h ≤ 1 := (div_le_iff₀ hh).mpr (by
          linarith [(le_max_left (v-h) 0).trans hu.1.le])
        have h0 : 0 ≤ (v-u)/h := div_nonneg (sub_nonneg.mpr hu.2) hh.le
        exact (mul_le_of_le_one_left (by positivity) (abs_le.mpr ⟨by linarith,by linarith⟩)).trans
          ((div_le_iff₀ hvt).mpr (hl u (hs _ hv hu) v hv))
      · unfold q; rw [indicator_of_notMem hu,norm_zero]; exact hc
    · have hcl : Continuous l := (continuous_id.sub continuous_const).max continuous_const
      have hdi : ∀ᵐ u ∂μ, u ∈ E t → HasDerivAt (fun v => g v u) (D u) t := by
        refine (ae_restrict_iff' measurableSet_Ioc).mp ?_
        unfold μ
        rw [Measure.restrict_restrict_of_subset (hs t ht')]
        exact hd
      filter_upwards [hdi, show ∀ᵐ u ∂μ, u ≠ l t from ae_restrict_of_ae (by rw [ae_iff]; simp),
        show ∀ᵐ u ∂μ, u ≠ t from ae_restrict_of_ae (by rw [ae_iff]; simp)] with u hu hnu hnt
      by_cases hm : u ∈ E t
      · have hu' := hasDerivAt_iff_tendsto_slope.mp (hu hm)
        have hf : Continuous fun v => 1-(v-u)/h := by fun_prop
        unfold p; rw [ indicator_of_mem hm]
        refine ((hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hu').congr' ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hcl.continuousAt.eventually (gt_mem_nhds hm.1)),
          mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (lt_of_le_of_ne hm.2 hnt))] with v hv hw
        unfold q
        rw [indicator_of_mem (show u ∈ E v from ⟨hv,hw.le⟩)]
      · have hu' : ∀ᶠ v in 𝓝 t, u ∉ E v := by
          rcases lt_or_gt_of_ne hnu with h1|h1
          · filter_upwards [hcl.continuousAt.eventually (lt_mem_nhds h1)] with v hv
            exact fun hm' => not_lt_of_ge (le_of_lt hv) hm'.1
          · have h2 : t < u := lt_of_not_ge (fun h2 => hm ⟨h1,h2⟩)
            filter_upwards [gt_mem_nhds h2] with v hv
            exact fun hm' => not_lt_of_ge hm'.2 hv
        unfold p; rw [indicator_of_notMem hm]
        exact tendsto_const_nhds.congr'
          ((hu'.filter_mono nhdsWithin_le_nhds).mono fun v hv =>
            (indicator_of_notMem hv _).symm)
  unfold p at lim
  rw [hw t ht'] at lim
  exact hasDerivAt_iff_tendsto_slope.mpr (lim.congr' (hn.mono fun v hv => (he v hv).symm))

#print axioms slope_window
end Fine
end KineticRiesz.Pro.MainC
