module

public import KineticRiesz.Impl.LaneD.X7gEnergy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Set Filter KineticRiesz
open KineticRiesz.Impl.LaneD
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The position drift of a kinetic flow is bounded in the original
initial coordinates. Using ( |v| \le 1+|v|^2 ) instead of the
square-root bound gives the same small-window limit with the energy
bound in lem:gavg. -/
theorem position_drift_of_energy {s B a b : ℝ} (hs : 0 < s) (hsd : s + 1 < d)
    (hB : 0 < B) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ B)
    {g : Phase d → ℝ} (hg : IsProbDensity g) (hgc : HasCompactSupport g)
    {F : ℝ → Phase d → ℝ} (hF : IsSmoothRieszSol s 1 g 0 B F)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 F 0 B Φ)
    {L : ℝ≥0} {ψ : Pos d → ℝ} (hψ : LipschitzWith L ψ) :
    |(∫ z, ψ ((Φ b z).1) * g z) - ∫ z, ψ ((Φ a z).1) * g z| ≤
      (L : ℝ) * (b - a) * (1 + (∫ z, ‖z.2‖ ^ 2 * g z) +
        ∫ q : Phase d × Phase d, rieszPotential s (q.1.1 - q.2.1) * (g q.1 * g q.2)) := by
  have hs' : (0 < s ∧ s < (d : ℝ)) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs,by linarith⟩
  have hA : a ∈ Icc (0 : ℝ) B := ⟨ha,hab.trans hb⟩
  have hBb : b ∈ Icc (0 : ℝ) B := ⟨ha.trans hab,hb⟩
  obtain ⟨Y,-,hYc,-,-,-,hΦY,-⟩ :=
    KineticRiesz.Impl.LaneH.charFlow_eq_flow_mp hs' hB le_rfl hB.le hF hΦ
  have hgc' : Continuous g := by
    have h := (SpatialDecay.contDiff_slice (show (0 : ℝ) ∈ Icc (0 : ℝ) B from ⟨le_rfl,hB.le⟩)
      hF.smooth).continuous
    rwa [hF.initial] at h
  set V : ℝ → Phase d → Pos d := fun t z => (Y t z).2 with hV
  set X : ℝ → Phase d → Pos d := fun t z => (Y t z).1 with hX
  have hcV : Continuous (Function.uncurry V) := hYc.snd
  have hcX : Continuous (Function.uncurry X) := hYc.fst
  set H : ℝ → Phase d → ℝ := fun t z => (1 + ‖V t z‖ ^ 2) * g z with hH
  have hcH : Continuous (Function.uncurry H) :=
    (continuous_const.add (hcV.norm.pow 2)).mul (hgc'.comp continuous_snd)
  have htB : Icc a b ⊆ Icc (0 : ℝ) B := fun _ ht => ⟨ha.trans ht.1,ht.2.trans hb⟩
  have hpath : ∀ z, X b z - X a z = ∫ u in a..b, V u z := by
    intro z
    have hcV' := hcV.comp (continuous_id.prodMk continuous_const : Continuous (fun u : ℝ => (u,z)))
    have hcX' := hcX.comp (continuous_id.prodMk continuous_const : Continuous (fun u : ℝ => (u,z)))
    refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hcX'.continuousOn ?_
      (hcV'.intervalIntegrable _ _)).symm
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) B := htB ⟨ht.1.le,ht.2.le⟩
    have hnb : Icc (0 : ℝ) B ∈ nhds t := Icc_mem_nhds (ha.trans_lt ht.1) (ht.2.trans_le hb)
    have hder := (hΦ.2 z t ht').hasDerivAt hnb
    have hEq : (fun u => Y u z) =ᶠ[nhds t] (fun u => Φ u z) := by
      filter_upwards [hnb] with u hu
      exact (hΦY u hu z).symm
    have h' := hder.congr_of_eventuallyEq hEq
    have := ((hasFDerivAt_fst (𝕜 := ℝ) (E := Pos d) (F := Pos d)).comp_hasDerivAt t h').hasDerivWithinAt (s := Ioi t)
    change HasDerivWithinAt (fun u => (Y u z).1) (Y t z).2 (Ioi t) t
    change HasDerivWithinAt (fun u => (Y u z).1) (Φ t z).2 (Ioi t) t at this
    rwa [← hΦY t ht']
  have hm : ∃ M : ℝ, ∀ u ∈ Icc a b, ∀ z ∈ tsupport g, ‖V u z‖ ≤ M := by
    obtain ⟨M,hM⟩ := (isCompact_Icc.prod hgc).exists_bound_of_continuousOn hcV.continuousOn
    exact ⟨M,fun u hu z hz => hM (u,z) ⟨hu,hz⟩⟩
  obtain ⟨M,hM⟩ := hm
  have hHbound : ∀ u ∈ Icc a b, ∀ z, ‖H u z‖ ≤ (1 + (max 0 M) ^ 2) * ‖g z‖ := by
    intro u hu z
    by_cases hz : z ∈ tsupport g
    · rw [hH,norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      gcongr
      exact (hM u hu z hz).trans (le_max_right _ _)
    · simp [hH,image_eq_zero_of_notMem_tsupport hz]
  have hHi : Integrable (Function.uncurry H) ((volume.restrict (Ioc a b)).prod volume) := by
    have hbd : Integrable (fun p : ℝ × Phase d => (1 : ℝ) *
        ((1 + (max 0 M) ^ 2) * ‖g p.2‖)) ((volume.restrict (Ioc a b)).prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod (hg.2.1.norm.const_mul _)
    refine hbd.mono' hcH.aestronglyMeasurable ?_
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hcH.norm.measurable (by fun_prop))]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact ae_of_all _ (fun z => by simpa using hHbound u ⟨hu.1.le,hu.2⟩ z)
  have hTestInt : ∀ t, Integrable (fun z => ψ (X t z) * g z) := by
    intro t
    have hc : Continuous (fun z => ψ (X t z)) :=
      hψ.continuous.comp (hcX.comp (continuous_const.prodMk continuous_id))
    exact (hc.mul hgc').integrable_of_hasCompactSupport hgc.mul_left
  have hUpper : ∀ z, ‖(ψ (X b z) - ψ (X a z)) * g z‖ ≤ ∫ u in a..b, (L : ℝ) * H u z := by
    intro z
    have hc_Vz := hcV.comp (continuous_id.prodMk continuous_const : Continuous (fun u : ℝ => (u,z)))
    have hhA : IntervalIntegrable (fun u => ‖V u z‖) volume a b := hc_Vz.norm.intervalIntegrable _ _
    have hhB : IntervalIntegrable (fun u => 1 + ‖V u z‖ ^ 2) volume a b :=
      (continuous_const.add (hc_Vz.norm.pow 2)).intervalIntegrable _ _
    have hV₀ : (∀ u ∈ Icc a b, ‖V u z‖ ≤ 1 + ‖V u z‖ ^ 2) :=
      fun u _ => by nlinarith [sq_nonneg (‖V u z‖ - 1)]
    have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun u => V u z) hab
    simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hg.1 z)]
    calc
      _ ≤ (L : ℝ) * ‖X b z - X a z‖ * g z := by
        have hl := hψ.dist_le_mul (X b z) (X a z)
        rw [Real.dist_eq, dist_eq_norm] at hl
        exact mul_le_mul_of_nonneg_right hl (hg.1 z)
      _ ≤ (L : ℝ) * (∫ u in a..b, (1 + ‖V u z‖ ^ 2)) * g z := by
        rw [hpath]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hn.trans (intervalIntegral.integral_mono_on hab hhA hhB hV₀)) L.coe_nonneg) (hg.1 z)
      _ = ∫ u in a..b, (L : ℝ) * H u z := by
        simp only [hH,intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,mul_assoc]
  let E : ℝ := (∫ z, ‖z.2‖ ^ 2 * g z) +
    ∫ q : Phase d × Phase d, rieszPotential s (q.1.1 - q.2.1) * (g q.1 * g q.2)
  have hE : ∀ t ∈ Icc a b, (∫ z, (L : ℝ) * H t z) ≤ L * (1+E) := by
    intro t ht
    have ht' := htB ht
    have hCV : Continuous (fun z => V t z) :=
      hcV.comp (continuous_const.prodMk continuous_id : Continuous (fun z : Phase d => (t,z)))
    have hhg : Integrable (fun z => ‖V t z‖ ^ 2 * g z) :=
      ((hCV.norm.pow 2).mul hgc').integrable_of_hasCompactSupport hgc.mul_left
    have hke := X7g.kinetic_le_initial_energy hs hsd hg.1 hB hF hΦ hgc ht'
    have hl : (∫ z, ‖V t z‖ ^ 2 * g z) ≤ E := by
      simpa [hV,← hΦY t ht',E] using hke
    rw [integral_const_mul]
    have he : (∫ z, H t z) = 1 + ∫ z, ‖V t z‖ ^ 2 * g z := by
      simp_rw [hH,add_mul,one_mul]
      rw [integral_add hg.2.1 hhg,hg.2.2]
    rw [he]
    gcongr
  rw [show (fun z => ψ (Φ b z).1 * g z) = fun z => ψ (X b z) * g z by
      funext z;rw [hΦY b hBb,hX],
    show (fun z => ψ (Φ a z).1 * g z) = fun z => ψ (X a z) * g z by
      funext z;rw [hΦY a hA,hX], ← integral_sub (hTestInt b) (hTestInt a)]
  simp_rw [← sub_mul]
  have hHI := hHi.const_mul (L : ℝ)
  have hJ : Integrable (fun z => ∫ u in a..b, (L : ℝ) * H u z) := by
    simp only [intervalIntegral.integral_of_le hab]
    exact hHI.integral_prod_right
  calc
    _ ≤ ∫ z, ∫ u in a..b, (L : ℝ) * H u z := norm_integral_le_of_norm_le hJ (ae_of_all _ hUpper)
    _ = ∫ u in a..b, ∫ z, (L : ℝ) * H u z := by
      simp only [intervalIntegral.integral_of_le hab]
      exact integral_integral_swap (f := fun z u => (L : ℝ) * H u z) hHI.swap
    _ ≤ ∫ _ in a..b, (L : ℝ) * (1+E) := by
      apply intervalIntegral.integral_mono_on hab
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        exact hHI.integral_prod_left
      · exact intervalIntegrable_const
      · exact hE
    _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; dsimp only [E]; ring

end KineticRiesz.Impl.LaneH.SlowUltra
