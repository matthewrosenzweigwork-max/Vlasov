module

public import KineticRiesz.Impl.LaneC.FailIII.SecIntegralMem
public import KineticRiesz.Impl.LaneC.FailIII.CpPi
public import KineticRiesz.Impl.LaneC.FailIII.Fill

/-!
# th:failure (iii), node Fiii5 (part 5e, E3, pairs): the section of an endpoint event under `cp^q`

Source l.6356-6364: conditionally on the unselected groups and on all internal phases, the selected
centres/boosts have the density `Π g/a_j` on the level-`j` balls, and the section bound (5c) applies.

`section_cp_le_pair`: eventually in `n`, for selected groups `g`, members `a`, a measurable target `T`, and a
measurable event `B` of full configurations `ω` (centre/boost and internal parameter per group) on which the
centres are allowed and the selected endpoints at `-h` lie in `T`: for every unselected tuple `r` with boosts in
the level-`j` ball and every selected parameter tuple `θs`, all of whose pair orbits have parameters in `K`,
the `cp^q`-measure of the section `{z | fill (z, θs) r ∈ B}` is at most
`Z_j^{-q} (1+ε)^q m ∫⁻_T Π_l rC‖y_l.1‖ rP‖y_l.2 − pairSgn (a l) • k_l.1 • n₋(k_l)‖`, `Z_j` the normalisation.
The internal phase of a group is `Xf θ`, with orbit parameter `kf θ` (generic; the consumer takes the
pair-parameter level, as in Lift).

Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The restricted product density is the normalised product density on the level balls. -/
theorem restr_prod_eq_indicator {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) (j q : ℕ)
    (y : Fin q → Pos d × Pos d) :
    ENNReal.ofReal (∏ l, restrDens δ.rC (radIn j δ.ρC) (y l).1 *
        restrDens δ.rP (radIn j δ.ρP) (y l).2) =
      {y : Fin q → Pos d × Pos d | ∀ l, ‖(y l).1‖ ≤ radIn j δ.ρC ∧ ‖(y l).2‖ ≤ radIn j δ.ρP}.indicator
        (fun y => ENNReal.ofReal (((∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖) *
          (∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹) ^ q *
          ∏ l, ENNReal.ofReal (δ.rC ‖(y l).1‖ * δ.rP ‖(y l).2‖)) y := by
  obtain ⟨-, -, -, -, hCpos, hC0, hPpos, hP0, -⟩ := hδ
  have hnn : ∀ (f : ℝ → ℝ) (ρ : ℝ), (∀ x : Pos d, ‖x‖ < ρ → 0 < f ‖x‖) →
      (∀ x : Pos d, ρ ≤ ‖x‖ → f ‖x‖ = 0) → ∀ x : Pos d, 0 ≤ f ‖x‖ := fun f ρ hp h0 x => by
    rcases lt_or_ge ‖x‖ ρ with h | h
    · exact (hp x h).le
    · exact (h0 x h).ge
  have hC := hnn _ _ hCpos hC0
  have hP := hnn _ _ hPpos hP0
  set ZC := ∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖
  set ZP := ∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖
  have hZC : 0 ≤ ZC := setIntegral_nonneg isClosed_closedBall.measurableSet fun x _ => hC x
  have hZP : 0 ≤ ZP := setIntegral_nonneg isClosed_closedBall.measurableSet fun x _ => hP x
  by_cases hy : ∀ l, ‖(y l).1‖ ≤ radIn j δ.ρC ∧ ‖(y l).2‖ ≤ radIn j δ.ρP
  · rw [indicator_of_mem (show y ∈ {y : Fin q → Pos d × Pos d | ∀ l, ‖(y l).1‖ ≤ radIn j δ.ρC ∧
      ‖(y l).2‖ ≤ radIn j δ.ρP} from hy)]
    have hfac : ∀ l, restrDens δ.rC (radIn j δ.ρC) (y l).1 * restrDens δ.rP (radIn j δ.ρP) (y l).2 =
        (ZC * ZP)⁻¹ * (δ.rC ‖(y l).1‖ * δ.rP ‖(y l).2‖) := by
      intro l
      unfold restrDens
      rw [indicator_of_mem (by rw [mem_closedBall, dist_zero_right]; exact (hy l).1),
        indicator_of_mem (by rw [mem_closedBall, dist_zero_right]; exact (hy l).2), mul_inv]
      ring
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 (mul_nonneg hZC hZP)) _),
      ENNReal.ofReal_pow (inv_nonneg.2 (mul_nonneg hZC hZP)),
      ENNReal.ofReal_prod_of_nonneg (fun l _ => mul_nonneg (hC _) (hP _))]
  · rw [indicator_of_notMem (show y ∉ {y : Fin q → Pos d × Pos d | ∀ l, ‖(y l).1‖ ≤ radIn j δ.ρC ∧
      ‖(y l).2‖ ≤ radIn j δ.ρP} from hy)]
    simp only [not_forall, not_and_or, not_le] at hy
    obtain ⟨l, hl⟩ := hy
    have h0 : restrDens δ.rC (radIn j δ.ρC) (y l).1 * restrDens δ.rP (radIn j δ.ρP) (y l).2 = 0 := by
      rcases hl with h1 | h1
      · have hCz : restrDens δ.rC (radIn j δ.ρC) (y l).1 = 0 := by
          unfold restrDens
          exact indicator_of_notMem (by rw [mem_closedBall, dist_zero_right]; exact not_le.2 h1) _
        rw [hCz, zero_mul]
      · have hPz : restrDens δ.rP (radIn j δ.ρP) (y l).2 = 0 := by
          unfold restrDens
          exact indicator_of_notMem (by rw [mem_closedBall, dist_zero_right]; exact not_le.2 h1) _
        rw [hPz, mul_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ l) h0, ENNReal.ofReal_zero]

/-- Fiii5 5e (E3), pairs: the `cp^q`-measure of the section of an endpoint event at `-h`. -/
theorem section_cp_le_pair (hd : 2 ≤ d) {s : ℝ} (hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {δ : FailData d} (hδ : IsFailData d s δ) {lam : ℝ} (hlam : 0 < lam) {K : Set (PairParam d)}
    (hK : IsCompact K) (hKdom : ∀ k ∈ K, IsPairParamDomain s k) {m : ℝ≥0} (hm : 1 < m) (q j : ℕ)
    {ε : ℝ} (hε : 0 < ε) {Θ : Type*} [MeasurableSpace Θ] (Xf : Θ → Config d 2)
    (kf : Θ → PairParam d) :
    ∀ᶠ n : ℕ in atTop, ∀ (g : Fin q → Fin n) (hg : Function.Injective g) (a : Fin q → Fin 2)
      (T : Set (Fin q → Pos d × Pos d)), MeasurableSet T →
      ∀ B : Set (Fin n → (Pos d × Pos d) × Θ), MeasurableSet B →
      (∀ ω ∈ B, IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ 2 n
          (fun i => (ω i).1.1) (fun i => (ω i).1.2) ∧
        (fun l => exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n))
          (-stepH δ.H (2 * n)) (grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
            (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (Xf (ω i).2)) 0) (secIdx g a l)) ∈ T) →
      ∀ (r : {i // ¬ ∃ l, g l = i} → (Pos d × Pos d) × Θ) (θs : Fin q → Θ),
      (∀ i, ‖(r i).1.2‖ ≤ radIn j δ.ρP) →
      (∀ i, kf (r i).2 ∈ K ∧ ∃ w, IsPairOrbit s lam (2 * n) (kf (r i).2) w ∧ w 0 = Xf (r i).2) →
      (∀ l, kf (θs l) ∈ K ∧ ∃ w, IsPairOrbit s lam (2 * n) (kf (θs l)) w ∧ w 0 = Xf (θs l)) →
      (Measure.pi fun _ : Fin q => cpLaw δ j)
        {z | (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => (Pos d × Pos d) × Θ)
            (fun i => ∃ l, g l = i)).symm
          (MeasurableEquiv.piCongrLeft (fun _ : {i // ∃ l, g l = i} => (Pos d × Pos d) × Θ)
            (selEquiv g hg) (fun l => (z l, θs l)), r) ∈ B} ≤
        ENNReal.ofReal (((∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖) *
          (∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹) ^ q *
        (ENNReal.ofReal (1 + ε) ^ q * (m : ℝ≥0∞) *
          ∫⁻ y : Fin q → Pos d × Pos d in T, ∏ l, ENNReal.ofReal (δ.rC ‖(y l).1‖ *
            δ.rP ‖(y l).2 - pairSgn (a l) • ((kf (θs l)).1 • pairNMinus s (kf (θs l)))‖)) := by
  filter_upwards [section_integral_mem_pair hd hs' hδ hlam hK hKdom hm q j hε,
    eventually_gt_atTop 0] with n hn hn0
  intro g hg a T hT B hB hBev r θs hPr hgr hgθ
  set ω : (Fin q → Pos d × Pos d) → Fin n → (Pos d × Pos d) × Θ := fun z =>
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => (Pos d × Pos d) × Θ)
      (fun i => ∃ l, g l = i)).symm
      (MeasurableEquiv.piCongrLeft (fun _ : {i // ∃ l, g l = i} => (Pos d × Pos d) × Θ)
        (selEquiv g hg) (fun l => (z l, θs l)), r) with hωdef
  have hωg : ∀ z l, ω z (g l) = (z l, θs l) := fun z l => fill_apply_g g hg _ r l
  have hωn : ∀ z i (hi : ¬ ∃ l, g l = i), ω z i = r ⟨i, hi⟩ := fun z i hi =>
    fill_apply_not g hg _ r hi
  have hωm : Measurable ω := by
    refine (MeasurableEquiv.measurable _).comp ?_
    refine Measurable.prodMk ?_ measurable_const
    refine (MeasurableEquiv.measurable _).comp ?_
    exact Measurable.of_eval fun l => (measurable_pi_apply l).prodMk measurable_const
  set h := stepH δ.H (2 * n) with hhdef
  have hpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by
    have : 1 ≤ 2 * n := by omega
    exact_mod_cast this
  have hh : 0 < h := Real.rpow_pos_of_pos hpos _
  set C₀ : Fin n → Pos d := fun i => (ω 0 i).1.1 with hC₀def
  set P₀ : Fin n → Pos d := fun i => (ω 0 i).1.2 with hP₀def
  set Xp : Fin n → Config d 2 := fun i => Xf (ω 0 i).2 with hXpdef
  set kp : Fin n → PairParam d := fun i => kf (ω 0 i).2 with hkpdef
  have hω2 : ∀ z i, (ω z i).2 = (ω 0 i).2 := by
    intro z i
    by_cases hi : ∃ l, g l = i
    · obtain ⟨l, rfl⟩ := hi
      rw [hωg, hωg]
    · rw [hωn z i hi, hωn 0 i hi]
  set sc : (Fin q → Pos d × Pos d) → Fin q → Pos d × Pos d := fun z' l => (h • (z' l).1, (z' l).2)
    with hscdef
  have hsc : Measurable sc := by
    refine Measurable.of_eval fun l => ?_
    exact ((measurable_pi_apply l).fst.const_smul h).prodMk (measurable_pi_apply l).snd
  have hC : ∀ z', (fun i => (ω (sc z') i).1.1) = secC g h C₀ z' := by
    intro z'
    funext i
    by_cases hi : ∃ l, g l = i
    · obtain ⟨l, rfl⟩ := hi
      rw [secC_apply_e hg, hωg]
    · rw [secC_apply_of_notMem hi, hωn _ i hi]
      exact (congrArg (fun x => x.1.1) (hωn 0 i hi)).symm
  have hP : ∀ z', (fun i => (ω (sc z') i).1.2) = secP g P₀ z' := by
    intro z'
    funext i
    by_cases hi : ∃ l, g l = i
    · obtain ⟨l, rfl⟩ := hi
      rw [secP_apply_e hg, hωg]
    · rw [secP_apply_of_notMem hi, hωn _ i hi]
      exact (congrArg (fun x => x.1.2) (hωn 0 i hi)).symm
  have hXo : ∀ z, (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (Xf (ω z i).2)) =
      fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (Xp i) := fun z => funext fun i => by
    rw [hω2]
  set Balls : Set (Fin q → Pos d × Pos d) :=
    {y | ∀ l, ‖(y l).1‖ ≤ radIn j δ.ρC ∧ ‖(y l).2‖ ≤ radIn j δ.ρP} with hBallsdef
  have hBallsm : MeasurableSet Balls := by
    have : Balls = ⋂ l, ({y : Fin q → Pos d × Pos d | ‖(y l).1‖ ≤ radIn j δ.ρC} ∩
        {y | ‖(y l).2‖ ≤ radIn j δ.ρP}) := by
      ext y
      simp [hBallsdef, Set.mem_iInter]
    rw [this]
    exact MeasurableSet.iInter fun l =>
      (measurableSet_le (measurable_pi_apply l).fst.norm measurable_const).inter
        (measurableSet_le (measurable_pi_apply l).snd.norm measurable_const)
  set S : Set (Fin q → Pos d × Pos d) := {z | ω z ∈ B} with hSdef
  have hSm : MeasurableSet S := hωm hB
  set A : Set (Fin q → Pos d × Pos d) := sc ⁻¹' (S ∩ Balls) with hAdef
  have hA : MeasurableSet A := hsc (hSm.inter hBallsm)
  have hk : ∀ i, kp i ∈ K ∧ ∃ w, IsPairOrbit s lam (2 * n) (kp i) w ∧ w 0 = Xp i := by
    intro i
    by_cases hi : ∃ l, g l = i
    · obtain ⟨l, rfl⟩ := hi
      show kf (ω 0 (g l)).2 ∈ K ∧ ∃ w, IsPairOrbit s lam (2 * n) (kf (ω 0 (g l)).2) w ∧
        w 0 = Xf (ω 0 (g l)).2
      rw [hωg]
      exact hgθ l
    · show kf (ω 0 i).2 ∈ K ∧ ∃ w, IsPairOrbit s lam (2 * n) (kf (ω 0 i).2) w ∧ w 0 = Xf (ω 0 i).2
      rw [hωn 0 i hi]
      exact hgr _
  have hradP : 0 ≤ radIn j δ.ρP := by
    unfold radIn
    have h1 : (0 : ℝ) ≤ 1 - 1 / ((j : ℝ) + 2) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    exact mul_nonneg h1 hδ.2.1.le
  have hP₀ : ∀ i, ‖P₀ i‖ ≤ radIn j δ.ρP := by
    intro i
    by_cases hi : ∃ l, g l = i
    · obtain ⟨l, rfl⟩ := hi
      show ‖(ω 0 (g l)).1.2‖ ≤ _
      rw [hωg]
      simpa using hradP
    · show ‖(ω 0 i).1.2‖ ≤ _
      rw [hωn 0 i hi]
      exact hPr _
  have hAal : A ⊆ {z | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ 2 n
      (secC g h C₀ z) (secP g P₀ z)} := by
    intro z hz
    have := (hBev _ hz.1).1
    rw [hC, hP] at this
    exact this
  have hAj : ∀ z ∈ A, ∀ l, ‖h • (z l).1‖ ≤ radIn j δ.ρC ∧ ‖(z l).2‖ ≤ radIn j δ.ρP :=
    fun z hz l => hz.2 l
  have hAT : ∀ z ∈ A, (fun l => exactFlowAt (odeField s lam) (-h) h (-h)
      (grpConfig (secC g h C₀ z) (secP g P₀ z)
        (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (Xp i)) 0) (secIdx g a l)) ∈ T := by
    intro z hz
    have := (hBev _ hz.1).2
    rw [hC, hP, hXo] at this
    exact this
  obtain ⟨hh', hint⟩ := hn Xp kp hk g hg a C₀ P₀ hP₀ A hA hAal hAj T hT hAT
  have hkp : ∀ l, kp (g l) = kf (θs l) := fun l => by
    show kf (ω 0 (g l)).2 = _
    rw [hωg]
  simp only [hkp] at hint
  have himg : scaleC h hh' '' A = S ∩ Balls := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have e : scaleC h hh' z = sc z := funext fun l => scaleC_apply h hh' z l
      rw [e]
      exact hz
    · intro hy
      refine ⟨(scaleC h hh').symm y, ?_, by simp⟩
      have e : sc ((scaleC h hh').symm y) = y := by
        funext l
        simp only [hscdef, scaleC_symm_apply, smul_inv_smul₀ hh']
      show sc ((scaleC h hh').symm y) ∈ S ∩ Balls
      rw [e]
      exact hy
  have hcq : ENNReal.ofReal (((∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖) *
      (∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹) ^ q ≠ ⊤ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  calc (Measure.pi fun _ : Fin q => cpLaw δ j) S
      = ∫⁻ y in S, ENNReal.ofReal (∏ l, restrDens δ.rC (radIn j δ.ρC) (y l).1 *
          restrDens δ.rP (radIn j δ.ρP) (y l).2) := by
        rw [pi_cpLaw_eq hδ j q, withDensity_apply _ hSm]
    _ = ∫⁻ y in S, Balls.indicator (fun y => ENNReal.ofReal
          (((∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖) *
            (∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹) ^ q *
          ∏ l, ENNReal.ofReal (δ.rC ‖(y l).1‖ * δ.rP ‖(y l).2‖)) y := by
        congr 1
        funext y
        exact restr_prod_eq_indicator hδ j q y
    _ = ∫⁻ y in S ∩ Balls, ENNReal.ofReal
          (((∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖) *
            (∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹) ^ q *
          ∏ l, ENNReal.ofReal (δ.rC ‖(y l).1‖ * δ.rP ‖(y l).2‖) := by
        rw [lintegral_indicator hBallsm, Measure.restrict_restrict hBallsm, Set.inter_comm Balls S]
    _ = ENNReal.ofReal (((∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖) *
            (∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹) ^ q *
          ∫⁻ y in S ∩ Balls, ∏ l, ENNReal.ofReal (δ.rC ‖(y l).1‖ * δ.rP ‖(y l).2‖) :=
        lintegral_const_mul' _ _ hcq
    _ ≤ _ := by
        rw [← himg]
        exact mul_le_mul' le_rfl hint

end KineticRiesz.Impl.LaneC.FailIII
