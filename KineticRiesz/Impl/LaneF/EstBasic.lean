module

public import KineticRiesz.Impl.LaneF.GridJ
public import KineticRiesz.Frozen.LaneF.BumpWith
public import KineticRiesz.Frozen.LaneF.IsCompCutoff
public import KineticRiesz.Frozen.Shared.rieszTMax
public import KineticRiesz.Frozen.Shared.IsRotationAdmissible
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# lem:est, E1 helpers (LE-1, LE-2, LE-5)

* LE-1 `bump_*`: consequences of eq:bump (l.3737-3741) for `f₀ = c e^{-1/h}`.
* LE-2 `exists_Tst_sol`: `T < T_* < T_max` with a solution on `[0,T_*]` (l.3966-3967).
* LE-5 `exists_compCutoff_of`: construction of the cutoff of l.3974-3977 from a compact set of positions
  bounded away from the axes.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneF

open KineticRiesz KineticRiesz.LaneF

/-! ### LE-2 -/

theorem isRieszCharSol_mono {d : ℕ} {s : ℝ} {f₀ : Phase d → ℝ} {T T' : ℝ}
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f₀ T' Φ) (hT : T ≤ T') :
    IsRieszCharSol s f₀ T Φ := by
  have hI : Icc (0 : ℝ) T ⊆ Icc 0 T' := Icc_subset_Icc_right hT
  refine ⟨hΦ.flow_continuous.mono (prod_mono hI subset_rfl),
    fun t ht => hΦ.force_integrable t (hI ht), fun z t ht => hΦ.field_integrable z t (hI ht),
    fun z t ht => hΦ.flow_eq z t (hI ht), ?_, ?_⟩
  · obtain ⟨R, hR⟩ := hΦ.density_bound
    exact ⟨R, fun t ht => hR t (hI ht)⟩
  · intro hs
    obtain ⟨L, hL⟩ := hΦ.lip_force hs
    exact ⟨L, fun t ht => hL t (hI ht)⟩

/-- LE-2: from `T < T_max`, a slightly larger `T_*` with a solution on `[0,T_*]`. -/
theorem exists_Tst_sol {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (T : ℝ)
    (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∃ Tst : ℝ, T < Tst ∧ ENNReal.ofReal Tst < rieszTMax s f₀ ∧
      ∃ Φ : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ Tst Φ := by
  unfold rieszTMax at hT ⊢
  obtain ⟨T', hT'⟩ := lt_iSup_iff.1 hT
  obtain ⟨⟨Φ, hΦ⟩, hlt⟩ := lt_iSup_iff.1 hT'
  have hlt' : max T 0 < (T' : ℝ) := by
    rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right _ _), ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
    exact hlt
  refine ⟨(max T 0 + T') / 2, by linarith [le_max_left T 0], ?_, Φ,
    isRieszCharSol_mono hΦ (by linarith)⟩
  refine lt_of_lt_of_le ?_ (le_iSup_of_le T' (le_iSup_of_le ⟨Φ, hΦ⟩ le_rfl))
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [le_max_right T 0])).2 (by linarith [le_max_right T 0])

/-! ### LE-1: eq:bump -/

section Bump

variable {d q : ℕ} {hq : 2 * q ≤ d} {c : ℝ} {h f₀ : Phase d → ℝ}

theorem bump_eq (hb : BumpWith q hq c h f₀) : f₀ = fun z => c * expNegInvGlue (h z) := by
  funext z
  rw [hb.2.2.1 z]
  by_cases hz : 0 < h z
  · simp only [hz, ite_true, expNegInvGlue, not_le.2 hz, ite_false]
    congr 2; ring
  · simp only [hz, ite_false, expNegInvGlue, le_of_not_gt hz, ite_true, mul_zero]

theorem bump_contDiff (hb : BumpWith q hq c h f₀) {n : ℕ∞} : ContDiff ℝ n f₀ := by
  rw [bump_eq hb]
  exact contDiff_const.mul (expNegInvGlue.contDiff.comp (hb.1.of_le (by exact_mod_cast le_top)))

theorem bump_ne_zero_imp (hb : BumpWith q hq c h f₀) {z : Phase d} (hz : f₀ z ≠ 0) : 0 < h z := by
  by_contra h0
  exact hz (by rw [hb.2.2.1 z]; simp [h0])

theorem bump_tsupport_subset (hb : BumpWith q hq c h f₀) :
    tsupport f₀ ⊆ closure {z | 0 < h z} :=
  closure_mono (fun _ hz => bump_ne_zero_imp hb hz)

theorem bump_hasCompactSupport (hb : BumpWith q hq c h f₀) : HasCompactSupport f₀ :=
  IsCompact.of_isClosed_subset hb.2.2.2.2.1 (isClosed_tsupport _) (bump_tsupport_subset hb)

theorem bump_c_pos (hb : BumpWith q hq c h f₀) : 0 < c := by
  by_contra hc
  have h0 : ∀ z, ENNReal.ofReal (f₀ z) = 0 := by
    intro z
    rw [ENNReal.ofReal_eq_zero, hb.2.2.1 z]
    split_ifs
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hc) (Real.exp_pos _).le
    · exact le_rfl
  have := hb.2.2.2.2.2.2
  simp only [h0, MeasureTheory.lintegral_zero] at this
  exact zero_ne_one this

theorem bump_nonneg (hb : BumpWith q hq c h f₀) (z : Phase d) : 0 ≤ f₀ z := by
  rw [bump_eq hb]
  exact mul_nonneg (bump_c_pos hb).le (expNegInvGlue.nonneg _)

theorem bump_invariant (hb : BumpWith q hq c h f₀) (α : Fin q → ℝ) (z : Phase d) :
    f₀ (phaseRotation q hq α z) = f₀ z := by
  rw [bump_eq hb]; simp only [hb.2.1 α z]

theorem bump_integrable (hb : BumpWith q hq c h f₀) : Integrable f₀ :=
  (bump_contDiff hb (n := 0)).continuous.integrable_of_hasCompactSupport (bump_hasCompactSupport hb)

theorem bump_integral (hb : BumpWith q hq c h f₀) : ∫ z, f₀ z = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (bump_nonneg hb))
    (bump_integrable hb).aestronglyMeasurable, hb.2.2.2.2.2.2, ENNReal.toReal_one]

theorem bump_exists_radius (hb : BumpWith q hq c h f₀) :
    ∃ R : ℝ, ∀ z : Phase d, R < ‖z‖ → f₀ z = 0 := by
  obtain ⟨R, hR⟩ := (bump_hasCompactSupport hb).isBounded.subset_closedBall 0
  refine ⟨R, fun z hz => image_eq_zero_of_notMem_tsupport (fun hm => ?_)⟩
  have := hR hm
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

/-- Finiteness of a slab sum whose terms are bounded and vanish on far slabs. -/
theorem tsum_slab_lt_top (R : ℝ) {B : ℝ≥0∞} (hB : B < ⊤) (F : (Fin d → ℤ) → ℝ≥0∞)
    (hF : ∀ ν, F ν ≤ B) (hF0 : ∀ ν, (∃ i, R + 1 < |(ν i : ℝ)|) → F ν = 0) :
    ∑' ν, F ν < ⊤ := by
  set M : ℤ := ⌈max (R + 1) 0⌉
  have hM0 : 0 ≤ M := Int.ceil_nonneg (le_max_right _ _)
  set S : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-M) M)
  have hzero : ∀ ν ∉ S, F ν = 0 := by
    intro ν hν
    apply hF0
    simp only [S, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hν
    obtain ⟨i, hi⟩ := hν
    refine ⟨i, ?_⟩
    have hM : R + 1 ≤ (M : ℝ) := (le_max_left _ _).trans (Int.le_ceil _)
    have : M < |ν i| := by
      rcases not_and_or.1 hi with h1 | h1
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    have : (M : ℝ) < |(ν i : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast this
    linarith
  rw [tsum_eq_sum (s := S) (fun ν hν => hzero ν hν)]
  exact ENNReal.sum_lt_top.2 (fun ν _ => (hF ν).trans_lt hB)

theorem far_slab_norm {R : ℝ} {ν : Fin d → ℤ} (hν : ∃ i, R + 1 < |(ν i : ℝ)|) {z : Phase d}
    (hz : z ∈ velocitySlab ν) : R < ‖z‖ := by
  obtain ⟨i, hi⟩ := hν
  have h1 := hz i
  have h2 : |z.2.ofLp i| ≤ ‖z‖ := by
    have := PiLp.norm_apply_le z.2 i
    rw [Real.norm_eq_abs] at this
    exact this.trans (norm_snd_le z)
  have h3 : |(ν i : ℝ)| ≤ |z.2.ofLp i| + 1 := by
    have := abs_sub_abs_le_abs_sub (ν i : ℝ) (z.2.ofLp i)
    rw [abs_sub_comm] at this
    linarith
  linarith

/-- LE-1: eq:bump data are admissible (Sec. 1.4), with `f̃ = f₀`. -/
theorem bump_isRotationAdmissible (hb : BumpWith q hq c h f₀) (s : ℝ) :
    IsRotationAdmissible s q hq f₀ := by
  have hcd : ContDiff ℝ 1 f₀ := bump_contDiff hb
  have hcont : Continuous f₀ := hcd.continuous
  have hcs := bump_hasCompactSupport hb
  obtain ⟨R, hR⟩ := bump_exists_radius hb
  obtain ⟨Cb, hCb⟩ := hcont.bounded_above_of_compact_support hcs
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcs hcd one_ne_zero
  refine ⟨⟨bump_nonneg hb, bump_integrable hb, bump_integral hb⟩, ?_, f₀,
    hcont.lowerSemicontinuous, Filter.EventuallyEq.rfl, bump_invariant hb, ?_, fun _ => ?_⟩
  · refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact hcs.mul_left
  · refine tsum_slab_lt_top R (B := ENNReal.ofReal Cb) ENNReal.ofReal_lt_top _ ?_ ?_
    · intro ν
      refine iSup₂_le (fun z _ => ENNReal.ofReal_le_ofReal ?_)
      have := hCb z; rw [Real.norm_eq_abs] at this; exact (le_abs_self _).trans this
    · intro ν hν
      refine le_antisymm (iSup₂_le (fun z hz => ?_)) zero_le
      rw [hR z (far_slab_norm hν hz), ENNReal.ofReal_zero]
  · refine tsum_slab_lt_top R (B := (K : ℝ≥0∞)) ENNReal.coe_lt_top _ ?_ ?_
    · intro ν
      refine iSup₂_le (fun z _ => iSup₂_le (fun z' _ => iSup_le (fun _ => ?_)))
      exact ENNReal.div_le_of_le_mul (by rw [edist_comm z z', edist_comm (f₀ z)]; exact hK z' z)
    · intro ν hν
      refine le_antisymm (iSup₂_le (fun z hz => iSup₂_le (fun z' hz' => iSup_le (fun _ => ?_))))
        zero_le
      rw [hR z (far_slab_norm hν hz), hR z' (far_slab_norm hν hz'), edist_self, ENNReal.zero_div]

end Bump

/-! ### LE-5: the extension cutoff of l.3974-3977 -/

section Cutoff

variable {d : ℕ}

/-- `r_j(x)²`. -/
@[expose] def planeRadiusSq (q : ℕ) (hq : 2 * q ≤ d) (j : Fin q) (x : Pos d) : ℝ :=
  x.ofLp ⟨2 * j.val, by omega⟩ ^ 2 + x.ofLp ⟨2 * j.val + 1, by omega⟩ ^ 2

theorem planeRadius_eq_sqrt (q : ℕ) (hq : 2 * q ≤ d) (j : Fin q) (x : Pos d) :
    planeRadius q hq j x = Real.sqrt (planeRadiusSq q hq j x) := rfl

theorem planeRadiusSq_rot (q : ℕ) (hq : 2 * q ≤ d) (j : Fin q) (α : Fin q → ℝ) (x : Pos d) :
    planeRadiusSq q hq j (planeRotation q hq α x) = planeRadiusSq q hq j x := by
  have h1 : (2 * j.val) / 2 < q := by omega
  have h2 : (2 * j.val) % 2 = 0 := by omega
  have hj : (⟨2 * j.val / 2, h1⟩ : Fin q) = j := Fin.ext (by simp)
  have h1' : (2 * j.val + 1) / 2 < q := by omega
  have h2' : ¬ (2 * j.val + 1) % 2 = 0 := by omega
  have hj' : (⟨(2 * j.val + 1) / 2, h1'⟩ : Fin q) = j := Fin.ext (by simp; omega)
  have hc : (⟨2 * j.val + 1 - 1, by omega⟩ : Fin d) = ⟨2 * j.val, by omega⟩ := Fin.ext (by simp)
  simp only [planeRadiusSq, planeRotation, h1, h2, h1', h2', dite_true, dite_false, hj, hj', hc]
  linear_combination (x.ofLp ⟨2 * j.val, by omega⟩ ^ 2 + x.ofLp ⟨2 * j.val + 1, by omega⟩ ^ 2) *
    Real.sin_sq_add_cos_sq (α j)

theorem norm_sq_planeRotation (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (x : Pos d) :
    ‖planeRotation q hq α x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_planeRotation]

theorem continuous_planeRadius (q : ℕ) (hq : 2 * q ≤ d) (j : Fin q) :
    Continuous (planeRadius q hq j) := by
  unfold planeRadius; fun_prop

/-- LE-5: the cutoff exists once the trajectories from the initial support stay in a ball and away from
the axes on `[0,T_*]`. -/
theorem exists_compCutoff_of (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (f₀ : Phase d → ℝ) (Tst : ℝ)
    (Φ : ℝ → Phase d → Phase d) (hΦ : IsRieszCharSol s f₀ Tst Φ) (δ R : ℝ) (hδ : 0 < δ)
    (hbd : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ z ∈ tsupport f₀,
      ‖(Φ t z).1‖ ≤ R ∧ ∀ j, δ ≤ planeRadius q hq j (Φ t z).1) :
    ∃ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ := by
  set R1 : ℝ := max R 0 + 1 with hR1
  have hR1p : 0 < R1 := by positivity
  set step1 : ℝ → ℝ := fun y => Real.smoothTransition (((R1 + 1) ^ 2 - y) / ((R1 + 1) ^ 2 - R1 ^ 2))
  set step2 : ℝ → ℝ := fun y => Real.smoothTransition ((y - (δ / 4) ^ 2) / ((δ / 2) ^ 2 - (δ / 4) ^ 2))
  have hden1 : 0 < (R1 + 1) ^ 2 - R1 ^ 2 := by nlinarith
  have hden2 : 0 < (δ / 2) ^ 2 - (δ / 4) ^ 2 := by nlinarith
  set ζ : Pos d → ℝ := fun x => step1 (‖x‖ ^ 2) * ∏ j : Fin q, step2 (planeRadiusSq q hq j x)
  refine ⟨ζ, ?_, ?_, ?_, ⟨δ / 4, by positivity, ?_⟩, Φ, hΦ, ?_⟩
  · -- smooth
    have hs1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) step1 :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
    have hs2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) step2 :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    refine (hs1.comp (contDiff_norm_sq ℝ)).mul (contDiff_prod (fun j _ => hs2.comp ?_))
    unfold planeRadiusSq
    have hc : ∀ i : Fin d, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Pos d => x.ofLp i) :=
      fun i => (EuclideanSpace.proj i : Pos d →L[ℝ] ℝ).contDiff
    exact ((hc _).pow 2).add ((hc _).pow 2)
  · intro α x
    simp only [ζ, norm_sq_planeRotation, planeRadiusSq_rot]
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) (R1 + 1)) (fun x hx => ?_)
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have : ((R1 + 1) ^ 2 - ‖x‖ ^ 2) / ((R1 + 1) ^ 2 - R1 ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden1.le
    simp only [ζ, step1, Real.smoothTransition.zero_of_nonpos this, zero_mul]
  · rintro x ⟨j, hj⟩
    have hsq : planeRadiusSq q hq j x < (δ / 4) ^ 2 := by
      have h0 : 0 ≤ planeRadiusSq q hq j x := by unfold planeRadiusSq; positivity
      rw [planeRadius_eq_sqrt] at hj
      have := Real.sqrt_lt' (by positivity) |>.1 hj
      exact this
    have : (planeRadiusSq q hq j x - (δ / 4) ^ 2) / ((δ / 2) ^ 2 - (δ / 4) ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hden2.le
    have hz : step2 (planeRadiusSq q hq j x) = 0 := Real.smoothTransition.zero_of_nonpos this
    show step1 (‖x‖ ^ 2) * ∏ j : Fin q, step2 (planeRadiusSq q hq j x) = 0
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, mul_zero]
  · set K : Set (Pos d) := Metric.closedBall 0 R1 ∩ ⋂ j, {x | δ / 2 ≤ planeRadius q hq j x}
    refine ⟨K, ?_, ?_, ?_⟩
    · refine (isCompact_closedBall _ _).inter_right ?_
      exact isClosed_iInter (fun j => isClosed_le continuous_const (continuous_planeRadius q hq j))
    · intro t ht z hz
      obtain ⟨h1, h2⟩ := hbd t ht z hz
      set U : Set (Pos d) := Metric.ball 0 R1 ∩ ⋂ j, {x | δ / 2 < planeRadius q hq j x}
      have hU : IsOpen U := (Metric.isOpen_ball).inter
        (isOpen_iInter_of_finite (fun j => isOpen_lt continuous_const (continuous_planeRadius q hq j)))
      have hUK : U ⊆ K := inter_subset_inter Metric.ball_subset_closedBall
        (iInter_mono (fun j x (hx : δ / 2 < planeRadius q hq j x) => le_of_lt hx))
      refine interior_maximal hUK hU ⟨?_, mem_iInter.2 (fun j => ?_)⟩
      · rw [Metric.mem_ball, dist_zero_right]; linarith [le_max_left R 0]
      · show δ / 2 < planeRadius q hq j (Φ t z).1
        linarith [h2 j]
    · rintro x ⟨hxb, hxr⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hxb
      have h1 : 1 ≤ ((R1 + 1) ^ 2 - ‖x‖ ^ 2) / ((R1 + 1) ^ 2 - R1 ^ 2) := by
        rw [le_div_iff₀ hden1]; nlinarith [norm_nonneg x]
      simp only [ζ, step1, Real.smoothTransition.one_of_one_le h1, one_mul]
      refine Finset.prod_eq_one (fun j _ => ?_)
      have hj : δ / 2 ≤ planeRadius q hq j x := mem_iInter.1 hxr j
      rw [planeRadius_eq_sqrt] at hj
      have hsq : (δ / 2) ^ 2 ≤ planeRadiusSq q hq j x :=
        (Real.le_sqrt (by positivity) (by unfold planeRadiusSq; positivity)).1 hj
      have : 1 ≤ (planeRadiusSq q hq j x - (δ / 4) ^ 2) / ((δ / 2) ^ 2 - (δ / 4) ^ 2) := by
        rw [le_div_iff₀ hden2]; linarith
      simp only [step2, Real.smoothTransition.one_of_one_le this]

end Cutoff

end KineticRiesz.Impl.LaneF
