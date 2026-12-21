module

public import KineticRiesz.Impl.LaneE.CriterionPathErr
public import KineticRiesz.Frozen.Shared.particlePath
public import KineticRiesz.Frozen.Shared.newtonField
public import KineticRiesz.Frozen.Shared.SurvivesUniquelyOn
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# prop:criterion #path (lane B), part 2: Gronwall on surviving paths (l.1063-1077)

`(d/dt)|z_i - Φ_t(z_i(0))| ≤ |v_i - v̄_i| + ‖∇F_t‖_∞ |x_i - x̄_i| + |Δ_i|` and Gronwall give
`N⁻¹ ∑_i sup_{t ≤ T} |z_i(t) - Φ_t(z_i(0))| ≤ C_T ∫_0^T N⁻¹ ∑_i |Δ_i(t)| dt` on surviving paths.
Route: subtract `D(t) = ∫_0^t (0, Δ_i)`; the remainder has derivative bounded by
`L |remainder| + L ∫_0^T |Δ_i|` (`L = max 1 Lip(F)`), and Mathlib's constant-forcing Gronwall bound
(`norm_le_gronwallBound_of_norm_deriv_right_le`) gives `|z_i - Φ_t z_i| ≤ e^{LT} ∫_0^T |Δ_i|`.
Consumed by: CriterionPath (criterion_path).
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneE.Criterion

open KineticRiesz

variable {d : ℕ} {K : Pos d → Pos d} {f : ℝ → Phase d → ℝ} {T : ℝ} {N : ℕ}

theorem continuousOn_of_isCFSolution {F : Config d N → Config d N} {Z : Config d N}
    {z : ℝ → Config d N} (hz : IsCFSolution F T Z z) : ContinuousOn z (Icc 0 T) :=
  fun t ht => (hz.2.2 t ht).continuousWithinAt

theorem continuous_accErr_path (hKc : ContinuousOn K {0}ᶜ) (hT0 : 0 ≤ T)
    (hFc : Continuous (fun p : ℝ × Pos d => vlasovForce K (f (clampT T p.1)) p.2))
    {Z : Config d N} {z : ℝ → Config d N} (hz : IsCFSolution (newtonField K) T Z z) (i : Fin N) :
    Continuous fun s => accErr K f T s (z (clampT T s)) i := by
  have hzc : Continuous fun s => z (clampT T s) :=
    (continuousOn_of_isCFSolution hz).comp_continuous (continuous_clampT T) (clampT_mem hT0)
  have hx : ∀ j, Continuous fun s => (z (clampT T s) j).1 := fun j =>
    ((continuous_apply j).comp hzc).fst
  have hF : Continuous fun s => vlasovForce K (f (clampT T s)) (z (clampT T s) i).1 :=
    hFc.comp (continuous_id.prodMk (hx i))
  have hP : Continuous fun s => (pairField (((N : ℝ) - 1)⁻¹) K (z (clampT T s)) i).2 := by
    simp only [pairField]
    refine Continuous.const_smul (continuous_finsetSum _ fun j hj => ?_) (((N : ℝ) - 1)⁻¹)
    refine continuous_iff_continuousAt.2 fun s => ?_
    have hne : (z (clampT T s) i).1 - (z (clampT T s) j).1 ≠ 0 :=
      sub_ne_zero.2 (hz.2.1 _ (clampT_mem hT0 s) i j (Finset.mem_filter.1 hj).2.symm)
    exact ContinuousAt.comp (f := fun s => (z (clampT T s) i).1 - (z (clampT T s) j).1)
      (hKc.continuousAt (isOpen_compl_singleton.mem_nhds hne)) ((hx i).sub (hx j)).continuousAt
  exact hP.sub hF

/-- Gronwall for one particle (l.1063-1074). -/
theorem norm_path_sub_le (hKc : ContinuousOn K {0}ᶜ) (hT0 : 0 ≤ T) {Φ : ℝ → Phase d → Phase d}
    (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun u => Φ u z)
      ((Φ t z).2, vlasovForce K (f t) (Φ t z).1) (Icc 0 T) t)
    {C : ℝ≥0} (hLip : ∀ u ∈ Icc (0 : ℝ) T, LipschitzWith C (vlasovForce K (f u)))
    (hFc : Continuous (fun p : ℝ × Pos d => vlasovForce K (f (clampT T p.1)) p.2))
    {Z : Config d N} {z : ℝ → Config d N} (hz : IsCFSolution (newtonField K) T Z z) (i : Fin N) :
    ∀ t ∈ Icc (0 : ℝ) T, ‖z t i - Φ t (Z i)‖ ≤
      Real.exp (max 1 (C : ℝ) * T) * ∫ s in (0 : ℝ)..T, ‖accErr K f T s (z (clampT T s)) i‖ := by
  set δ : ℝ → Pos d := fun s => accErr K f T s (z (clampT T s)) i with hδ
  have hδc : Continuous δ := continuous_accErr_path hKc hT0 hFc hz i
  set L : ℝ := max 1 (C : ℝ) with hL
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL0 : 0 < L := by linarith
  set S : ℝ := ∫ s in (0 : ℝ)..T, ‖δ s‖ with hS
  have hS0 : 0 ≤ S := intervalIntegral.integral_nonneg hT0 fun _ _ => norm_nonneg _
  set g : ℝ → Phase d := fun s => ((0 : Pos d), δ s) with hg
  have hgc : Continuous g := continuous_const.prodMk hδc
  set D : ℝ → Phase d := fun t => ∫ s in (0 : ℝ)..t, g s with hD
  have hDd : ∀ t, HasDerivAt D (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
  have hnormg : ∀ s, ‖g s‖ = ‖δ s‖ := fun s => by
    simp only [hg, Prod.norm_def, norm_zero]
    exact max_eq_right (norm_nonneg _)
  have hDle : ∀ t ∈ Icc (0 : ℝ) T, ‖D t‖ ≤ S := by
    intro t ht
    calc ‖D t‖ ≤ ∫ s in (0 : ℝ)..t, ‖g s‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
      _ = ∫ s in (0 : ℝ)..t, ‖δ s‖ := by simp only [hnormg]
      _ ≤ S := by
        rw [hS, ← intervalIntegral.integral_add_adjacent_intervals
          (hδc.norm.intervalIntegrable 0 t) (hδc.norm.intervalIntegrable t T)]
        have : 0 ≤ ∫ s in t..T, ‖δ s‖ :=
          intervalIntegral.integral_nonneg ht.2 fun _ _ => norm_nonneg _
        linarith
  set e : ℝ → Phase d := fun t => z t i - Φ t (Z i) - D t with he
  have hcont : ContinuousOn e (Icc 0 T) := by
    have h1 : ContinuousOn (fun t => z t i) (Icc 0 T) :=
      (continuous_apply i).comp_continuousOn (continuousOn_of_isCFSolution hz)
    have h2 : ContinuousOn (fun t => Φ t (Z i)) (Icc 0 T) := fun t ht =>
      (hΦ (Z i) t ht).continuousWithinAt
    exact (h1.sub h2).sub (fun t _ => (hDd t).continuousAt.continuousWithinAt)
  set e' : ℝ → Phase d := fun t => ((z t i).2 - (Φ t (Z i)).2,
    vlasovForce K (f t) (z t i).1 - vlasovForce K (f t) (Φ t (Z i)).1) with he'
  have hderiv : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt e (e' t) (Ici t) t := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) T := Ico_subset_Icc_self ht
    have hzi := hasDerivWithinAt_pi.1 (hz.2.2 t htI) i
    have hΦi := hΦ (Z i) t htI
    have h := ((hzi.sub hΦi).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)).sub
      (hDd t).hasDerivWithinAt
    convert h using 1
    simp only [he', hg, hδ, accErr, clampT_of_mem htI, newtonField, pairField]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sub, sub_zero]
    · simp only [Prod.snd_sub]
      abel
  have hbound : ∀ t ∈ Ico (0 : ℝ) T, ‖e' t‖ ≤ L * ‖e t‖ + L * S := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) T := Ico_subset_Icc_self ht
    have hw : ‖z t i - Φ t (Z i)‖ ≤ ‖e t‖ + S := by
      have : z t i - Φ t (Z i) = e t + D t := by simp only [he, sub_add_cancel]
      rw [this]
      exact (norm_add_le _ _).trans (by linarith [hDle t htI])
    have h1 : ‖(z t i).2 - (Φ t (Z i)).2‖ ≤ ‖z t i - Φ t (Z i)‖ := by
      have := norm_snd_le (z t i - Φ t (Z i)); simpa only [Prod.snd_sub] using this
    have h2 : ‖(z t i).1 - (Φ t (Z i)).1‖ ≤ ‖z t i - Φ t (Z i)‖ := by
      have := norm_fst_le (z t i - Φ t (Z i)); simpa only [Prod.fst_sub] using this
    have h3 : ‖vlasovForce K (f t) (z t i).1 - vlasovForce K (f t) (Φ t (Z i)).1‖ ≤
        C * ‖(z t i).1 - (Φ t (Z i)).1‖ := by
      have := (hLip t htI).dist_le_mul (z t i).1 (Φ t (Z i)).1
      simpa only [dist_eq_norm] using this
    have hwL : ‖z t i - Φ t (Z i)‖ ≤ L * ‖z t i - Φ t (Z i)‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hL1
    have hCL : (C : ℝ) * ‖(z t i).1 - (Φ t (Z i)).1‖ ≤ L * ‖z t i - Φ t (Z i)‖ :=
      mul_le_mul (le_max_right _ _) h2 (norm_nonneg _) hL0.le
    have hfin : L * ‖z t i - Φ t (Z i)‖ ≤ L * ‖e t‖ + L * S := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hw hL0.le
    rw [he', Prod.norm_def]
    exact max_le (h1.trans (hwL.trans hfin)) (h3.trans (hCL.trans hfin))
  have he0 : ‖e 0‖ ≤ 0 := by
    simp [he, hD, hz.1, hΦ0]
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv he0 hbound
  intro t ht
  have h1 := hgr t ht
  rw [gronwallBound_of_K_ne_0 hL0.ne', sub_zero] at h1
  have hLS : L * S / L = S := by field_simp
  simp only [hLS, zero_mul, zero_add] at h1
  have hexp : Real.exp (L * t) ≤ Real.exp (L * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hL0.le)
  have hw : z t i - Φ t (Z i) = e t + D t := by simp only [he, sub_add_cancel]
  rw [hw]
  calc ‖e t + D t‖ ≤ ‖e t‖ + ‖D t‖ := norm_add_le _ _
    _ ≤ S * (Real.exp (L * t) - 1) + S := add_le_add h1 (hDle t ht)
    _ = S * Real.exp (L * t) := by ring
    _ ≤ S * Real.exp (L * T) := mul_le_mul_of_nonneg_left hexp hS0
    _ = Real.exp (L * T) * S := mul_comm _ _

/-- eq:path on surviving paths (l.1075-1077): the mean sup-distance is at most
`e^{LT} ∫_0^T G_N(t, Z(t)) dt`, in the exact form consumed by `criterion_path`. -/
theorem path_gronwall (hKc : ContinuousOn K {0}ᶜ) (hT0 : 0 ≤ T) {Φ : ℝ → Phase d → Phase d}
    (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun u => Φ u z)
      ((Φ t z).2, vlasovForce K (f t) (Φ t z).1) (Icc 0 T) t)
    {C : ℝ≥0} (hLip : ∀ u ∈ Icc (0 : ℝ) T, LipschitzWith C (vlasovForce K (f u)))
    (hFc : Continuous (fun p : ℝ × Pos d => vlasovForce K (f (clampT T p.1)) p.2))
    (Z : Config d N) (hZ : SurvivesUniquelyOn (newtonField K) T Z) :
    (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, ⨆ t : Icc (0 : ℝ) T,
        edist (particlePath (pairField (((N : ℝ) - 1)⁻¹) K) T Z t i) (Φ t (Z i)) ≤
      ENNReal.ofReal (Real.exp (max 1 (C : ℝ) * T)) * ∫⁻ t in Icc (0 : ℝ) T,
        (if h : t ∈ Icc (0 : ℝ) T then
          ENNReal.ofReal (pathErr K f T N (t, particlePath (newtonField K) T Z ⟨t, h⟩))
        else 0) := by
  classical
  have hz : IsCFSolution (newtonField K) T Z (Classical.choose hZ) := (Classical.choose_spec hZ).1
  set z := Classical.choose hZ with hzdef
  have hpp : ∀ t : Icc (0 : ℝ) T, particlePath (newtonField K) T Z t = z t := by
    intro t
    simp only [particlePath, dif_pos hZ, hzdef]
  have hpp' : ∀ t : Icc (0 : ℝ) T,
      particlePath (pairField (((N : ℝ) - 1)⁻¹) K) T Z t = z t := hpp
  set δ : Fin N → ℝ → Pos d := fun i s => accErr K f T s (z (clampT T s)) i with hδ
  have hδc : ∀ i, Continuous (δ i) := fun i => continuous_accErr_path hKc hT0 hFc hz i
  set S : Fin N → ℝ := fun i => ∫ s in (0 : ℝ)..T, ‖δ i s‖ with hS
  have hS0 : ∀ i, 0 ≤ S i := fun i =>
    intervalIntegral.integral_nonneg hT0 fun _ _ => norm_nonneg _
  set E : ℝ := Real.exp (max 1 (C : ℝ) * T) with hE
  have hrhs : (∫⁻ t in Icc (0 : ℝ) T,
        (if h : t ∈ Icc (0 : ℝ) T then
          ENNReal.ofReal (pathErr K f T N (t, particlePath (newtonField K) T Z ⟨t, h⟩))
        else 0)) = ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i, S i) := by
    have hGc : Continuous fun t => (N : ℝ)⁻¹ * ∑ i, ‖δ i t‖ :=
      continuous_const.mul (continuous_finsetSum _ fun i _ => (hδc i).norm)
    rw [setLIntegral_congr_fun (g := fun t => ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i, ‖δ i t‖))
      measurableSet_Icc ?_]
    · rw [← ofReal_integral_eq_lintegral_ofReal hGc.integrableOn_Icc
        (Filter.Eventually.of_forall fun t => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun i _ => norm_nonneg _))]
      congr 1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT0,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum fun i _ => (hδc i).norm.intervalIntegrable _ _]
    · intro t ht
      simp only [dif_pos ht, pathErr, hpp, hδ, clampT_of_mem ht]
  rw [hrhs]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  calc (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, ⨆ t : Icc (0 : ℝ) T,
        edist (particlePath (pairField (((N : ℝ) - 1)⁻¹) K) T Z t i) (Φ t (Z i))
      ≤ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, ENNReal.ofReal (E * S i) := by
        gcongr with i
        refine iSup_le fun t => ?_
        rw [hpp' t, edist_dist, dist_eq_norm]
        exact ENNReal.ofReal_le_ofReal
          (norm_path_sub_le hKc hT0 hΦ0 hΦ hLip hFc hz i t t.2)
    _ = ENNReal.ofReal E * (ENNReal.ofReal ((N : ℝ)⁻¹) * ∑ i, ENNReal.ofReal (S i)) := by
        rw [ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast]
        have hE0 : 0 ≤ E := (Real.exp_pos _).le
        simp_rw [ENNReal.ofReal_mul hE0]
        rw [← Finset.mul_sum]
        ring
    _ = ENNReal.ofReal E * ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i, S i) := by
        rw [ENNReal.ofReal_mul (inv_nonneg.2 hNpos.le),
          ENNReal.ofReal_sum_of_nonneg fun i _ => hS0 i]

end KineticRiesz.Impl.LaneE.Criterion
