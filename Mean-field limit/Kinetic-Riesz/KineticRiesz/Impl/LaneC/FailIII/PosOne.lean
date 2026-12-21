module

public import KineticRiesz.LaneG.FailureDataReg
public import KineticRiesz.LaneG.FailureDataAdm

/-!
# th:failure (iii), node Fiii4 (part 4d, D5): positivity of `f°` for triples (`d = 1`)

Source l.6368-6379 (positivity compact set at each stage). For `d = 1`,
`failF δ s (x, v) = rC|x| · (1/3) Σ_a ∫ rP|v - U₋(Y)_a| χ(Y) dY` with `U₋(Y)_a = tripleU s (meanZeroLift Y) a`.
Under `IsFailData1Reg` (continuity of `U₋` on `tsupport χ`, the d = 1 guard of Fiii4-pos v2) the integrand is
jointly continuous, so the velocity factor is continuous in `v`, and it is positive within `ρP` of the compact
set `triUSet δ s` of limiting velocities. Hence `failF` has a positive lower bound on
`closedBall 0 r₁ ×ˢ cthickening r₂ (triUSet δ s)` for `r₁ < ρC`, `r₂ < ρP`.

Author C (sub-chain (iii)), reviewer B. Unconditional (premises: `IsFailData`, `IsFailData1Reg`).
Consumer: Fiii4 part 4d (LiftOne).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure

/-- The limiting incoming velocities of the triple members over the support of `χ`. -/
@[expose] def triUSet (δ : FailData 1) (s : ℝ) : Set (Pos 1) :=
  ⋃ a : Fin 3, (fun Y : Config 1 2 => tripleU s (meanZeroLift Y) a) '' tsupport δ.χ

/-- A bounded function continuous on `univ ×ˢ tsupport χ`, times `χ`, is continuous. -/
theorem continuous_mul_of_continuousOn_tsupport {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {χ : Y → ℝ} (hχ : Continuous χ) {g : X × Y → ℝ}
    (hg : ContinuousOn g (univ ×ˢ tsupport χ)) {M : ℝ} (hM : ∀ p, |g p| ≤ M) :
    Continuous fun p : X × Y => g p * χ p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x0, y0⟩
  by_cases h0 : χ y0 = 0
  · have hχt : Tendsto (fun p : X × Y => χ p.2) (𝓝 (x0, y0)) (𝓝 0) := by
      have := (hχ.comp continuous_snd).continuousAt (x := (x0, y0))
      rw [ContinuousAt] at this
      simpa [h0, Function.comp_def] using this
    have hlim : Tendsto (fun p : X × Y => g p * χ p.2) (𝓝 (x0, y0)) (𝓝 0) := by
      refine squeeze_zero_norm (fun p => ?_) (by simpa using (hχt.abs.const_mul M))
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM p) (abs_nonneg _)
    show Tendsto _ _ _
    simpa [h0] using hlim
  · have hn : univ ×ˢ tsupport χ ∈ 𝓝 (x0, y0) :=
      prod_mem_nhds univ_mem
        (mem_of_superset (hχ.isOpen_support.mem_nhds h0) (subset_tsupport χ))
    exact (hg.continuousAt hn).mul (hχ.comp continuous_snd).continuousAt

theorem failF_one (δ : FailData 1) (s : ℝ) (z : Phase 1) :
    failF δ s z = δ.rC ‖z.1‖ *
      ((3 : ℝ)⁻¹ * ∑ a : Fin 3, ∫ Y, δ.rP ‖z.2 - tripleU s (meanZeroLift Y) a‖ * δ.χ Y) := by
  unfold failF
  simp

theorem isCompact_triUSet {s : ℝ} {δ : FailData 1} (hδ : IsFailData 1 s δ)
    (hReg : IsFailData1Reg 1 s δ) : IsCompact (triUSet δ s) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, htri, -⟩ := hδ
  obtain ⟨-, -, -, hχc, -⟩ := htri rfl
  exact isCompact_iUnion fun a => (HasCompactSupport.isCompact hχc).image_of_continuousOn (hReg a)

/-- Fiii4 part 4d (D5): a positive lower bound of `failF` (`d = 1`) on the level-set neighbourhood of
the limiting velocities. -/
theorem exists_failF_lower_one {s : ℝ} {δ : FailData 1} (hδ : IsFailData 1 s δ)
    (hReg : IsFailData1Reg 1 s δ) {r₁ r₂ : ℝ} (hr₁ : r₁ < δ.ρC) (hr₂ : r₂ < δ.ρP) :
    ∃ b : ℝ, 0 < b ∧ ∀ z ∈ closedBall (0 : Pos 1) r₁ ×ˢ cthickening r₂ (triUSet δ s),
      b ≤ failF δ s z := by
  have hKU := isCompact_triUSet hδ hReg
  haveI : (volume : Measure (Config 1 2)).IsOpenPosMeasure := by
    rw [volume_pi]; exact Measure.pi.isOpenPosMeasure _
  haveI : IsFiniteMeasureOnCompacts (volume : Measure (Config 1 2)) := by
    rw [volume_pi]; exact Measure.pi.isFiniteMeasureOnCompacts _
  obtain ⟨-, hρP, hrCs, hrPs, hrCpos, -, hrPpos, hrP0, -, -, -, htri, -⟩ := hδ
  obtain ⟨hχs, hχ0, -, hχc, -⟩ := htri rfl
  have hχ : Continuous δ.χ := hχs.continuous
  have hrC : Continuous fun x : Pos 1 => δ.rC ‖x‖ := hrCs.continuous
  have hrP : Continuous fun v : Pos 1 => δ.rP ‖v‖ := hrPs.continuous
  have hrPnn : ∀ v : Pos 1, 0 ≤ δ.rP ‖v‖ := fun v => by
    rcases lt_or_ge ‖v‖ δ.ρP with h | h
    · exact (hrPpos v h).le
    · exact (hrP0 v h).ge
  obtain ⟨M, hM⟩ : ∃ M, ∀ v : Pos 1, |δ.rP ‖v‖| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Pos 1) δ.ρP).exists_bound_of_continuousOn
      hrP.continuousOn
    refine ⟨M, fun v => ?_⟩
    rcases lt_or_ge ‖v‖ δ.ρP with h | h
    · exact hM v (by rw [mem_closedBall, dist_zero_right]; exact h.le)
    · rw [hrP0 v h, abs_zero]
      exact (abs_nonneg _).trans (hM 0 (by rw [mem_closedBall, dist_self]; exact hρP.le))
  -- the integrands, jointly continuous
  set F : Fin 3 → Pos 1 × Config 1 2 → ℝ := fun a p =>
    δ.rP ‖p.1 - tripleU s (meanZeroLift p.2) a‖ * δ.χ p.2 with hFdef
  have hFc : ∀ a, Continuous (F a) := fun a =>
    continuous_mul_of_continuousOn_tsupport hχ
      (g := fun p : Pos 1 × Config 1 2 => δ.rP ‖p.1 - tripleU s (meanZeroLift p.2) a‖)
      (hrP.comp_continuousOn (continuous_fst.continuousOn.sub
        ((hReg a).comp continuous_snd.continuousOn fun p hp => hp.2))) (fun p => hM _)
  have hFnn : ∀ a p, 0 ≤ F a p := fun a p => mul_nonneg (hrPnn _) (hχ0 _)
  have hFsupp : ∀ a v, HasCompactSupport fun Y => F a (v, Y) := fun a v =>
    hχc.mul_left
  have hΦa : ∀ a, Continuous fun v : Pos 1 => ∫ Y, F a (v, Y) := by
    intro a
    have h := continuous_parametric_integral_of_continuous (μ := (volume : Measure (Config 1 2)))
      (f := fun v Y => F a (v, Y)) (hFc a) (HasCompactSupport.isCompact hχc)
    refine h.congr fun v => setIntegral_eq_integral_of_forall_compl_eq_zero fun Y hY => ?_
    simp only [hFdef, image_eq_zero_of_notMem_tsupport hY, mul_zero]
  -- positivity of the velocity factor within `ρP` of a limiting velocity
  have hΦpos : ∀ v : Pos 1, ∀ a, ∀ Y₀ ∈ tsupport δ.χ,
      ‖v - tripleU s (meanZeroLift Y₀) a‖ < δ.ρP → 0 < ∫ Y, F a (v, Y) := by
    intro v a Y₀ hY₀ hv
    set e := δ.ρP - ‖v - tripleU s (meanZeroLift Y₀) a‖ with hedef
    have he : 0 < e := by rw [hedef]; linarith
    have hcw := (hReg a) Y₀ hY₀
    have hnb : {Y | dist (tripleU s (meanZeroLift Y) a) (tripleU s (meanZeroLift Y₀) a) < e} ∈
        𝓝[tsupport δ.χ] Y₀ := hcw (ball_mem_nhds _ he)
    obtain ⟨W, hW, hWsub⟩ := mem_nhdsWithin.1 hnb |> fun ⟨W, hWo, hY₀W, hsub⟩ =>
      (⟨W, hWo.mem_nhds hY₀W, hsub⟩ : ∃ W ∈ 𝓝 Y₀, W ∩ tsupport δ.χ ⊆ _)
    obtain ⟨Y₁, hY₁W, hY₁s⟩ := mem_closure_iff_nhds.1 hY₀ W hW
    have hY₁t : Y₁ ∈ tsupport δ.χ := subset_tsupport _ hY₁s
    have hd : dist (tripleU s (meanZeroLift Y₁) a) (tripleU s (meanZeroLift Y₀) a) < e :=
      hWsub ⟨hY₁W, hY₁t⟩
    rw [dist_eq_norm] at hd
    have hv1 : ‖v - tripleU s (meanZeroLift Y₁) a‖ < δ.ρP := by
      calc ‖v - tripleU s (meanZeroLift Y₁) a‖ =
          ‖(v - tripleU s (meanZeroLift Y₀) a) -
            (tripleU s (meanZeroLift Y₁) a - tripleU s (meanZeroLift Y₀) a)‖ := by congr 1; abel
        _ ≤ ‖v - tripleU s (meanZeroLift Y₀) a‖ +
            ‖tripleU s (meanZeroLift Y₁) a - tripleU s (meanZeroLift Y₀) a‖ := norm_sub_le _ _
        _ < δ.ρP := by linarith
    have hχ1 : 0 < δ.χ Y₁ := lt_of_le_of_ne (hχ0 _) (Ne.symm hY₁s)
    have hne : F a (v, Y₁) ≠ 0 := (mul_pos (hrPpos _ hv1) hχ1).ne'
    exact ((hFc a).comp (Continuous.prodMk_right v)).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hFsupp a v) (fun Y => hFnn a _) hne
  -- the lower bound on the compact set
  set K : Set (Phase 1) := closedBall (0 : Pos 1) r₁ ×ˢ cthickening r₂ (triUSet δ s) with hKdef
  have hK : IsCompact K := (isCompact_closedBall _ _).prod hKU.cthickening
  have hfc : Continuous fun z : Phase 1 => failF δ s z := by
    have : (fun z : Phase 1 => failF δ s z) = fun z => δ.rC ‖z.1‖ *
        ((3 : ℝ)⁻¹ * ∑ a : Fin 3, ∫ Y, F a (z.2, Y)) := by
      funext z; rw [failF_one]
    rw [this]
    exact (hrC.comp continuous_fst).mul (continuous_const.mul
      (continuous_finsetSum _ fun a _ => (hΦa a).comp continuous_snd))
  have hpos : ∀ z ∈ K, 0 < failF δ s z := by
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    rw [mem_closedBall, dist_zero_right] at hx
    have hv' := cthickening_mono (le_max_left r₂ 0) _ hv
    rw [hKU.cthickening_eq_biUnion_closedBall (le_max_right r₂ 0)] at hv'
    obtain ⟨u, hu, hvu⟩ := mem_iUnion₂.1 hv'
    rw [mem_closedBall, dist_eq_norm] at hvu
    obtain ⟨a, Y₀, hY₀, rfl⟩ := mem_iUnion.1 hu
    rw [failF_one]
    refine mul_pos (hrCpos x (lt_of_le_of_lt hx hr₁)) (mul_pos (by norm_num) ?_)
    have hterm := hΦpos v a Y₀ hY₀ (lt_of_le_of_lt hvu (max_lt hr₂ hρP))
    calc (0 : ℝ) < ∫ Y, F a (v, Y) := hterm
      _ ≤ ∑ a' : Fin 3, ∫ Y, F a' (v, Y) :=
        Finset.single_le_sum (f := fun a' => ∫ Y, F a' (v, Y))
          (fun a' _ => integral_nonneg fun Y => hFnn a' _) (Finset.mem_univ a)
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1, one_pos, fun z hz => ?_⟩
    rw [hKe] at hz
    exact absurd hz (notMem_empty z)
  · obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne hfc.continuousOn
    exact ⟨failF δ s z₀, hpos z₀ hz₀, fun z hz => hmin hz⟩

end KineticRiesz.Impl.LaneC.FailIII
