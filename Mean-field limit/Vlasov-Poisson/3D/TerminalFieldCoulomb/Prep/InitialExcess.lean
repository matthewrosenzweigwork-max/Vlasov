import Mathlib
import TerminalFieldCoulomb.Frozen.IsStandardLaunch
import TerminalFieldCoulomb.Frozen.IsAdmissibleDatum
import TerminalFieldCoulomb.Frozen.PhasePos
import TerminalFieldCoulomb.Frozen.PhaseVel
import TerminalFieldCoulomb.Potential.NewtonFormula
import TerminalFieldCoulomb.Comparison.PairImpulse
import TerminalFieldCoulomb.Prep.InitialExcessAux

/-!
# `initial_excess` (supporting estimate, the manuscript): `E U ≤ C/N`

`S_i = N⁻¹ Σ_{j≠i} g(X_i - X_j)`, `g(x) = |x|⁻¹`, `U = Σ_i η(S_i)`, with `η ≤ (s - L)_+`.
The initial sample is the frozen i.i.d. compactly supported `C¹` launch (`IsStandardLaunch`).
-/

namespace TerminalFieldCoulomb.Prep

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Potential

/-- `S_i = N⁻¹ Σ_{j ≠ i} g(x_i - x_j)`, `g = coulombPotential = ‖·‖⁻¹`. -/
noncomputable def tagPotential (N : ℕ) (x : Fin N → Space) (i : Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, coulombPotential (x i - x j)

/-- Position-marginal density of the datum: `ρ(y) = ∫ f₀(y, v) dv`. -/
noncomputable def posDensity (f₀ : Phase → ℝ) (y : Space) : ℝ≥0∞ :=
  ∫⁻ v : Space, ENNReal.ofReal (f₀ (phase y v))

section Setting

variable {f₀ : Phase → ℝ}

theorem phase_pos_vel (z : Phase) : phase z.pos z.vel = z := rfl

theorem pos_phase (x v : Space) : (phase x v).pos = x := rfl

theorem measurable_phase_uncurry : Measurable fun p : Space × Space => phase p.1 p.2 :=
  (WithLp.measurable_toLp 2 (Space × Space))

theorem measurable_posDensity (hf : Measurable f₀) : Measurable (posDensity f₀) := by
  unfold posDensity
  have : Measurable fun p : Space × Space => ENNReal.ofReal (f₀ (phase p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp (hf.comp measurable_phase_uncurry)
  exact this.lintegral_prod_right'

theorem posDensity_bounded (hf₀ : IsAdmissibleDatum f₀) :
    ∃ Rho : ℝ≥0∞, Rho ≠ ⊤ ∧ ∀ y, posDensity f₀ y ≤ Rho := by
  obtain ⟨h0, hc, hs, h1⟩ := hf₀
  obtain ⟨Fm, hFm⟩ := hc.continuous.bounded_above_of_compact_support hs
  obtain ⟨R0, hR0⟩ := hs.isCompact.isBounded.subset_closedBall (0 : Phase)
  refine ⟨ENNReal.ofReal Fm * volume (Metric.closedBall (0 : Space) R0),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_closedBall_lt_top).ne, fun y => ?_⟩
  unfold posDensity
  calc ∫⁻ v : Space, ENNReal.ofReal (f₀ (phase y v))
      ≤ ∫⁻ v : Space, (Metric.closedBall (0 : Space) R0).indicator (fun _ => ENNReal.ofReal Fm) v := by
        refine lintegral_mono fun v => ?_
        by_cases hv : v ∈ Metric.closedBall (0 : Space) R0
        · rw [Set.indicator_of_mem hv]
          exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa using hFm (phase y v)))
        · rw [Set.indicator_of_notMem hv]
          have hz : phase y v ∉ tsupport f₀ := by
            intro hmem
            have := hR0 hmem
            rw [Metric.mem_closedBall, dist_zero_right] at this
            have h2 : ‖v‖ ≤ ‖phase y v‖ := TerminalFieldCoulomb.Comparison.norm_vel_le (phase y v)
            exact hv (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
          rw [image_eq_zero_of_notMem_tsupport hz]; simp
    _ = _ := by rw [lintegral_indicator_const measurableSet_closedBall]

end Setting

section Launch

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
  {f₀ : Phase → ℝ} {X₀ V₀ : Ω → Fin N → Space} {W : Fin N → ℝ≥0 → Ω → Space}

theorem measurable_X₀ (hL : IsStandardLaunch P N f₀ X₀ V₀ W) (j : Fin N) :
    Measurable fun ω => X₀ ω j :=
  (measurable_pi_apply j).comp (measurable_fst.comp hL.1)

theorem measurable_Z₀ (hL : IsStandardLaunch P N f₀ X₀ V₀ W) (j : Fin N) :
    Measurable fun ω => phase (X₀ ω j) (V₀ ω j) :=
  (WithLp.measurable_toLp 2 (Space × Space)).comp
    ((measurable_X₀ hL j).prodMk ((measurable_pi_apply j).comp (measurable_snd.comp hL.1)))

theorem iIndep_X₀ (hL : IsStandardLaunch P N f₀ X₀ V₀ W) :
    iIndepFun (fun (j : Fin N) ω => X₀ ω j) P := by
  have := hL.2.2.2.2.2.1.comp (fun _ z => z.pos) (fun _ => Comparison.measurable_pos)
  exact this

/-- Law of one initial position: `E h(X_j) = ∫ h(y) ρ(y) dy`. -/
theorem lintegral_X₀ (hf₀ : IsAdmissibleDatum f₀) (hL : IsStandardLaunch P N f₀ X₀ V₀ W)
    (j : Fin N) (h : Space → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ ω, h (X₀ ω j) ∂P = ∫⁻ y, posDensity f₀ y * h y := by
  have hfm : Measurable f₀ := hf₀.2.1.continuous.measurable
  have hhp : Measurable fun z : Phase => h z.pos := hh.comp Comparison.measurable_pos
  have h1 : ∫⁻ ω, h (X₀ ω j) ∂P = ∫⁻ z, h z.pos ∂(densityLaw f₀) := by
    rw [← (hL.2.2.2.2.1 j).map_eq, lintegral_map hhp (measurable_Z₀ hL j)]
    rfl
  rw [h1]
  unfold densityLaw
  have hfo : Measurable fun z : Phase => ENNReal.ofReal (f₀ z) := ENNReal.measurable_ofReal.comp hfm
  rw [lintegral_withDensity_eq_lintegral_mul volume hfo hhp]
  have hF : Measurable (Function.uncurry fun (y v : Space) =>
      ENNReal.ofReal (f₀ (phase y v)) * h y) := by
    exact ((ENNReal.measurable_ofReal.comp (hfm.comp measurable_phase_uncurry)).mul
      (hh.comp measurable_fst))
  have h2 := Comparison.lintegral_phase (fun y v => ENNReal.ofReal (f₀ (phase y v)) * h y) hF
  have h3 : ∫⁻ z : Phase, (fun z => ENNReal.ofReal (f₀ z)) z * h z.pos =
      ∫⁻ z : Phase, ENNReal.ofReal (f₀ (phase z.pos z.vel)) * h z.pos := by
    simp only [phase_pos_vel]
  simp only [Pi.mul_apply]
  rw [h3, h2]
  refine lintegral_congr fun y => ?_
  have hm : Measurable fun v : Space => ENNReal.ofReal (f₀ (phase y v)) :=
    ENNReal.measurable_ofReal.comp
      (hfm.comp ((WithLp.measurable_toLp 2 (Space × Space)).comp (measurable_const.prodMk measurable_id)))
  exact lintegral_mul_const _ hm

theorem lintegral_posDensity (hf₀ : IsAdmissibleDatum f₀) (hL : IsStandardLaunch P N f₀ X₀ V₀ W)
    (hN : 1 ≤ N) : ∫⁻ y, posDensity f₀ y = 1 := by
  have := lintegral_X₀ hf₀ hL ⟨0, hN⟩ (fun _ => 1) measurable_const
  simpa using this.symm

end Launch

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
  {Xp : Fin N → Ω → Space} {rho : Space → ℝ≥0∞} {Rho : ℝ≥0∞}

/-- real moment constants of the density. -/
noncomputable def Mone (Rho : ℝ≥0∞) : ℝ := Rho.toReal * (2 * Real.pi) + 1
noncomputable def Mtwo (Rho : ℝ≥0∞) : ℝ := Rho.toReal * (4 * Real.pi) + 1

theorem ofReal_Mone (hR : Rho ≠ ⊤) :
    ENNReal.ofReal (Mone Rho) = Rho * ENNReal.ofReal (2 * Real.pi) + 1 := by
  unfold Mone
  rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hR]
  simp

theorem ofReal_Mtwo (hR : Rho ≠ ⊤) :
    ENNReal.ofReal (Mtwo Rho) = Rho * ENNReal.ofReal (4 * Real.pi) + 1 := by
  unfold Mtwo
  rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hR]
  simp

theorem one_le_Mone : 1 ≤ Mone Rho := by
  unfold Mone; have := Real.pi_pos; have := ENNReal.toReal_nonneg (a := Rho); nlinarith

theorem one_le_Mtwo : 1 ≤ Mtwo Rho := by
  unfold Mtwo; have := Real.pi_pos; have := ENNReal.toReal_nonneg (a := Rho); nlinarith

/-- Moment generating bound for one summand, conditionally on the center `x`. -/
theorem inner_exp_bound (hrhom : Measurable rho) (hrho : ∀ y, rho y ≤ Rho) (hR : Rho ≠ ⊤)
    (hmass : ∫⁻ y, rho y = 1)
    (hlaw : ∀ j (h : Space → ℝ≥0∞), Measurable h → ∫⁻ ω, h (Xp j ω) ∂P = ∫⁻ y, rho y * h y)
    {Nr γ θ : ℝ} (hN : 0 < Nr) (hγ : 0 ≤ γ) (hγθ : γ * Nr ≤ θ) (x : Space) (j : Fin N) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * min ‖x - Xp j ω‖⁻¹ Nr)) ∂P ≤
      ENNReal.ofReal (1 + γ * Mone Rho + γ ^ 2 * Real.exp θ * Mtwo Rho / 2) := by
  set a : ℝ := γ with ha
  set b : ℝ := γ ^ 2 * Real.exp θ / 2 with hb
  have hb0 : 0 ≤ b := by positivity
  have hmeas : Measurable fun y : Space =>
      ENNReal.ofReal (Real.exp (γ * min ‖x - y‖⁻¹ Nr)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have : Measurable fun y : Space => ‖x - y‖⁻¹ := ((measurable_const.sub measurable_id).norm).inv
    fun_prop
  rw [hlaw j _ hmeas]
  have hpt : ∀ y : Space, ENNReal.ofReal (Real.exp (γ * min ‖x - y‖⁻¹ Nr)) ≤
      1 + ENNReal.ofReal a * ENNReal.ofReal ‖x - y‖⁻¹ +
        ENNReal.ofReal b * ENNReal.ofReal ((‖x - y‖⁻¹) ^ 2) := by
    intro y
    set Y : ℝ := ‖x - y‖⁻¹ with hY
    have hY0 : 0 ≤ Y := by positivity
    have hφ0 : 0 ≤ min Y Nr := le_min hY0 hN.le
    have hφY : min Y Nr ≤ Y := min_le_left _ _
    have hφN : min Y Nr ≤ Nr := min_le_right _ _
    have h1 := exp_le_second' (t := γ * min Y Nr) (T := θ) (by positivity)
      ((mul_le_mul_of_nonneg_left hφN hγ).trans hγθ)
    have h2 : γ * min Y Nr ≤ γ * Y := mul_le_mul_of_nonneg_left hφY hγ
    have h3 : (γ * min Y Nr) ^ 2 ≤ (γ * Y) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    have h4 : Real.exp (γ * min Y Nr) ≤ 1 + a * Y + b * Y ^ 2 := by
      calc Real.exp (γ * min Y Nr) ≤ 1 + γ * min Y Nr + (γ * min Y Nr) ^ 2 * Real.exp θ / 2 := h1
        _ ≤ 1 + γ * Y + (γ * Y) ^ 2 * Real.exp θ / 2 := by
            gcongr
        _ = _ := by rw [ha, hb]; ring
    calc ENNReal.ofReal (Real.exp (γ * min Y Nr)) ≤ ENNReal.ofReal (1 + a * Y + b * Y ^ 2) :=
          ENNReal.ofReal_le_ofReal h4
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hγ,
            ENNReal.ofReal_mul hb0]
          simp
  calc ∫⁻ y, rho y * ENNReal.ofReal (Real.exp (γ * min ‖x - y‖⁻¹ Nr))
      ≤ ∫⁻ y, rho y * (1 + ENNReal.ofReal a * ENNReal.ofReal ‖x - y‖⁻¹ +
        ENNReal.ofReal b * ENNReal.ofReal ((‖x - y‖⁻¹) ^ 2)) :=
        lintegral_mono fun y => mul_le_mul' le_rfl (hpt y)
    _ = (∫⁻ y, rho y) + ENNReal.ofReal a * (∫⁻ y, ENNReal.ofReal ‖x - y‖⁻¹ * rho y) +
        ENNReal.ofReal b * ∫⁻ y, ENNReal.ofReal ((‖x - y‖⁻¹) ^ 2) * rho y := by
        have m1 : Measurable fun y : Space => ENNReal.ofReal ‖x - y‖⁻¹ * rho y :=
          (ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).norm).inv).mul hrhom
        have m2 : Measurable fun y : Space => ENNReal.ofReal ((‖x - y‖⁻¹) ^ 2) * rho y :=
          (ENNReal.measurable_ofReal.comp
            (((measurable_const.sub measurable_id).norm).inv.pow_const 2)).mul hrhom
        have e : ∀ y : Space, rho y * (1 + ENNReal.ofReal a * ENNReal.ofReal ‖x - y‖⁻¹ +
            ENNReal.ofReal b * ENNReal.ofReal ((‖x - y‖⁻¹) ^ 2)) =
            rho y + ENNReal.ofReal a * (ENNReal.ofReal ‖x - y‖⁻¹ * rho y) +
              ENNReal.ofReal b * (ENNReal.ofReal ((‖x - y‖⁻¹) ^ 2) * rho y) := fun y => by ring
        simp_rw [e]
        rw [lintegral_add_right _ ((m2.const_mul _)), lintegral_add_right _ (m1.const_mul _),
          lintegral_const_mul _ m1, lintegral_const_mul _ m2]
    _ ≤ 1 + ENNReal.ofReal a * (Rho * ENNReal.ofReal (2 * Real.pi) + 1) +
        ENNReal.ofReal b * (Rho * ENNReal.ofReal (4 * Real.pi) + 1) := by
        rw [hmass]
        gcongr
        · exact lintegral_inv_density rho Rho hrhom hrho hmass x
        · exact lintegral_inv_sq_density rho Rho hrhom hrho hmass x
    _ = ENNReal.ofReal 1 + ENNReal.ofReal a * ENNReal.ofReal (Mone Rho) +
        ENNReal.ofReal b * ENNReal.ofReal (Mtwo Rho) := by
        rw [ofReal_Mone hR, ofReal_Mtwo hR]; simp
    _ = ENNReal.ofReal (1 + γ * Mone Rho + γ ^ 2 * Real.exp θ * Mtwo Rho / 2) := by
        have h1 : 0 ≤ Mone Rho := by have := one_le_Mone (Rho := Rho); linarith
        have h2 : 0 ≤ Mtwo Rho := by have := one_le_Mtwo (Rho := Rho); linarith
        rw [← ENNReal.ofReal_mul hγ, ← ENNReal.ofReal_mul hb0,
          ← ENNReal.ofReal_add zero_le_one (mul_nonneg hγ h1),
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg hb0 h2)]
        congr 1
        rw [hb]; ring

/-- Chernoff product bound: `E ∏_{j≠i} exp(γ φ_N(X_i - X_j)) ≤ exp(N (γ M + γ² e^θ M₂ / 2))`. -/
theorem exp_moment_bound (hrhom : Measurable rho) (hrho : ∀ y, rho y ≤ Rho) (hR : Rho ≠ ⊤)
    (hmass : ∫⁻ y, rho y = 1)
    (hX : ∀ j, Measurable (Xp j)) (hind : iIndepFun Xp P)
    (hlaw : ∀ j (h : Space → ℝ≥0∞), Measurable h → ∫⁻ ω, h (Xp j ω) ∂P = ∫⁻ y, rho y * h y)
    {γ θ : ℝ} (hN : 0 < (N : ℝ)) (hγ : 0 ≤ γ) (hγθ : γ * N ≤ θ) (i : Fin N) :
    ∫⁻ ω, ∏ j ∈ Finset.univ.erase i,
        ENNReal.ofReal (Real.exp (γ * min ‖Xp i ω - Xp j ω‖⁻¹ (N : ℝ))) ∂P ≤
      ENNReal.ofReal (Real.exp ((N : ℝ) * (γ * Mone Rho + γ ^ 2 * Real.exp θ * Mtwo Rho / 2))) := by
  set κ : Space → Space → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (Real.exp (γ * min ‖x - y‖⁻¹ (N : ℝ))) with hκdef
  have hκ : Measurable (Function.uncurry κ) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have : Measurable fun p : Space × Space => ‖p.1 - p.2‖⁻¹ :=
      ((measurable_fst.sub measurable_snd).norm).inv
    fun_prop
  have h1 := lintegral_cond_prod hX hind i κ hκ
  set u : ℝ := γ * Mone Rho + γ ^ 2 * Real.exp θ * Mtwo Rho / 2 with hu
  have hu0 : 0 ≤ u := by
    have := one_le_Mone (Rho := Rho); have := one_le_Mtwo (Rho := Rho); positivity
  have hB : ∀ x j, ∫⁻ ω, κ x (Xp j ω) ∂P ≤ ENNReal.ofReal (Real.exp u) := fun x j =>
    (inner_exp_bound hrhom hrho hR hmass hlaw hN hγ hγθ x j).trans
      (ENNReal.ofReal_le_ofReal (by
        have := Real.add_one_le_exp u
        rw [hu] at this ⊢; linarith))
  have hcard : (Finset.univ.erase i).card = N - 1 := by simp
  calc ∫⁻ ω, ∏ j ∈ Finset.univ.erase i, κ (Xp i ω) (Xp j ω) ∂P
      = ∫⁻ x, ∏ j ∈ Finset.univ.erase i, (∫⁻ ω, κ x (Xp j ω) ∂P) ∂(P.map (Xp i)) := h1
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp u) ^ (N - 1) ∂(P.map (Xp i)) := by
        refine lintegral_mono fun x => ?_
        calc ∏ j ∈ Finset.univ.erase i, (∫⁻ ω, κ x (Xp j ω) ∂P)
            ≤ ∏ j ∈ Finset.univ.erase i, ENNReal.ofReal (Real.exp u) :=
              Finset.prod_le_prod fun j _ => hB x j
          _ = _ := by rw [Finset.prod_const, hcard]
    _ = ENNReal.ofReal (Real.exp u) ^ (N - 1) := by
        have : IsProbabilityMeasure (P.map (Xp i)) :=
          ⟨by rw [Measure.map_apply (hX i) MeasurableSet.univ]; simp⟩
        simp
    _ = ENNReal.ofReal (Real.exp (((N - 1 : ℕ) : ℝ) * u)) := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
        exact mul_le_mul_of_nonneg_right this hu0

/-- Tail of one summand: `E (g(X_i - X_j) - N)_+ ≤ Rho · 2π / N²` for `j ≠ i`. -/
theorem tail_expect (hrhom : Measurable rho) (hrho : ∀ y, rho y ≤ Rho)
    (hmass : ∫⁻ y, rho y = 1)
    (hX : ∀ j, Measurable (Xp j)) (hind : iIndepFun Xp P)
    (hlaw : ∀ j (h : Space → ℝ≥0∞), Measurable h → ∫⁻ ω, h (Xp j ω) ∂P = ∫⁻ y, rho y * h y)
    {Nr : ℝ} (hN : 0 < Nr) {i j : Fin N} (hij : i ≠ j) :
    ∫⁻ ω, ENNReal.ofReal (max (‖Xp i ω - Xp j ω‖⁻¹ - Nr) 0) ∂P ≤
      Rho * ENNReal.ofReal (2 * Real.pi * (1 / Nr) ^ 2) := by
  set H : Space → Space → ℝ≥0∞ := fun x y => ENNReal.ofReal (max (‖x - y‖⁻¹ - Nr) 0) with hH
  have hHm : Measurable (Function.uncurry H) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have : Measurable fun p : Space × Space => ‖p.1 - p.2‖⁻¹ :=
      ((measurable_fst.sub measurable_snd).norm).inv
    exact (this.sub measurable_const).max measurable_const
  have := lintegral_indep_pair (hX i) (hX j) (hind.indepFun hij) H hHm
  show ∫⁻ ω, H (Xp i ω) (Xp j ω) ∂P ≤ _
  rw [this]
  have hP : IsProbabilityMeasure (P.map (Xp i)) :=
    ⟨by rw [Measure.map_apply (hX i) MeasurableSet.univ]; simp⟩
  calc ∫⁻ x, ∫⁻ ω, H x (Xp j ω) ∂P ∂(P.map (Xp i))
      ≤ ∫⁻ x, Rho * ENNReal.ofReal (2 * Real.pi * (1 / Nr) ^ 2) ∂(P.map (Xp i)) := by
        refine lintegral_mono fun x => ?_
        have hm : Measurable fun y : Space => ENNReal.ofReal (max (‖x - y‖⁻¹ - Nr) 0) :=
          ENNReal.measurable_ofReal.comp
            ((((measurable_const.sub measurable_id).norm).inv.sub measurable_const).max
              measurable_const)
        rw [hlaw j _ hm]
        calc ∫⁻ y, rho y * ENNReal.ofReal (max (‖x - y‖⁻¹ - Nr) 0)
            = ∫⁻ y, ENNReal.ofReal (max (‖x - y‖⁻¹ - Nr) 0) * rho y := by
              refine lintegral_congr fun y => mul_comm _ _
          _ ≤ _ := lintegral_tail_density rho Rho hrhom hrho hmass hN x
    _ = _ := by simp

theorem min_add_max_sub (a n : ℝ) : min a n + max (a - n) 0 = a := by
  rcases le_total a n with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

theorem max_le_exp_div {θ x : ℝ} (hθ : 0 < θ) : max x 0 ≤ Real.exp (θ * x) / θ := by
  refine max_le ?_ (by positivity)
  rw [le_div_iff₀ hθ]
  nlinarith [Real.add_one_le_exp (θ * x)]

/-- Pointwise decomposition behind the Chernoff/tail split. -/
theorem pointwise_split {n : ℕ} (hn : (0 : ℝ) < n) (Y : Fin n → ℝ) (hY : ∀ j, 0 ≤ Y j)
    (s : Finset (Fin n)) {θ L : ℝ} (hθ : 0 < θ) :
    max ((n : ℝ)⁻¹ * ∑ j ∈ s, Y j - L) 0 ≤
      (1 / θ) * Real.exp (-(θ * L)) *
        ∏ j ∈ s, Real.exp (θ / n * min (Y j) n) +
      (n : ℝ)⁻¹ * ∑ j ∈ s, max (Y j - n) 0 := by
  have hsum : ∑ j ∈ s, Y j = ∑ j ∈ s, min (Y j) n + ∑ j ∈ s, max (Y j - n) 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (min_add_max_sub (Y j) n).symm
  have hT : 0 ≤ (n : ℝ)⁻¹ * ∑ j ∈ s, max (Y j - n) 0 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => le_max_right _ _)
  set S' : ℝ := (n : ℝ)⁻¹ * ∑ j ∈ s, min (Y j) n with hS'
  set T : ℝ := (n : ℝ)⁻¹ * ∑ j ∈ s, max (Y j - n) 0 with hTdef
  have e1 : (n : ℝ)⁻¹ * ∑ j ∈ s, Y j = S' + T := by rw [hsum, mul_add]
  have e2 : max (S' + T - L) 0 ≤ max (S' - L) 0 + T := by
    refine max_le ?_ (add_nonneg (le_max_right _ _) hT)
    have := le_max_left (S' - L) 0
    linarith
  have e3 : Real.exp (θ * (S' - L)) =
      Real.exp (-(θ * L)) * ∏ j ∈ s, Real.exp (θ / n * min (Y j) n) := by
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    rw [hS', ← Finset.mul_sum]
    field_simp
    ring
  rw [e1]
  calc max (S' + T - L) 0 ≤ max (S' - L) 0 + T := e2
    _ ≤ Real.exp (θ * (S' - L)) / θ + T := by
        gcongr; exact max_le_exp_div hθ
    _ = _ := by rw [e3]; ring

theorem exp_half_log {Nr : ℝ} (hN : 0 < Nr) : Real.exp (Real.log Nr / 2) = Real.sqrt Nr := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN]; congr 1; ring

theorem one_le_log_of_three {Nr : ℝ} (hN : 3 ≤ Nr) : 1 ≤ Real.log Nr := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- The numerical heart of the Chernoff step. -/
theorem chernoff_numeric {Nr M M₂ L : ℝ} (hN : 3 ≤ Nr) 
    (hM₂ : 0 ≤ M₂) (hL : M + 4 ≤ L) :
    (1 / (Real.log Nr / 2)) * Real.exp (-(Real.log Nr / 2 * L)) *
      Real.exp (Nr * ((Real.log Nr / 2 / Nr) * M +
        (Real.log Nr / 2 / Nr) ^ 2 * Real.exp (Real.log Nr / 2) * M₂ / 2)) ≤
      2 * Real.exp (2 * M₂) / Nr ^ 2 := by
  have hN0 : 0 < Nr := by linarith
  set θ : ℝ := Real.log Nr / 2 with hθ
  have hlog := one_le_log_of_three hN
  have hθ1 : 1 / 2 ≤ θ := by rw [hθ]; linarith
  have hθ0 : 0 < θ := by linarith
  have hsq : Real.sqrt Nr * Real.sqrt Nr = Nr := Real.mul_self_sqrt hN0.le
  have hsq0 : 0 < Real.sqrt Nr := Real.sqrt_pos.2 hN0
  have hexp : Real.exp θ = Real.sqrt Nr := exp_half_log hN0
  have hlogsq := log_sq_le Nr (by linarith)
  have hθsq : θ ^ 2 ≤ 4 * Real.sqrt Nr := by rw [hθ]; nlinarith
  have h1 : Nr * ((θ / Nr) ^ 2 * Real.exp θ * M₂ / 2) ≤ 2 * M₂ := by
    rw [hexp]
    have : Nr * ((θ / Nr) ^ 2 * Real.sqrt Nr * M₂ / 2) = (θ ^ 2 * Real.sqrt Nr / Nr) * M₂ / 2 := by
      field_simp
    rw [this]
    have h2 : θ ^ 2 * Real.sqrt Nr / Nr ≤ 4 := by
      rw [div_le_iff₀ hN0]
      calc θ ^ 2 * Real.sqrt Nr ≤ (4 * Real.sqrt Nr) * Real.sqrt Nr :=
            mul_le_mul_of_nonneg_right hθsq hsq0.le
        _ = 4 * Nr := by rw [mul_assoc, hsq]
    nlinarith
  have h3 : Nr * ((θ / Nr) * M + (θ / Nr) ^ 2 * Real.exp θ * M₂ / 2) ≤ θ * M + 2 * M₂ := by
    have : Nr * ((θ / Nr) * M + (θ / Nr) ^ 2 * Real.exp θ * M₂ / 2) =
        θ * M + Nr * ((θ / Nr) ^ 2 * Real.exp θ * M₂ / 2) := by field_simp
    rw [this]; linarith
  have h4 : Real.exp (-(θ * L)) * Real.exp (Nr * ((θ / Nr) * M +
      (θ / Nr) ^ 2 * Real.exp θ * M₂ / 2)) ≤ Real.exp (2 * M₂) / Nr ^ 2 := by
    rw [← Real.exp_add]
    have h5 : -(θ * L) + Nr * ((θ / Nr) * M + (θ / Nr) ^ 2 * Real.exp θ * M₂ / 2) ≤
        2 * M₂ - 2 * Real.log Nr := by
      have : θ * M - θ * L ≤ -(4 * θ) := by nlinarith
      have h6 : 4 * θ = 2 * Real.log Nr := by rw [hθ]; ring
      nlinarith
    calc Real.exp (-(θ * L) + Nr * ((θ / Nr) * M + (θ / Nr) ^ 2 * Real.exp θ * M₂ / 2))
        ≤ Real.exp (2 * M₂ - 2 * Real.log Nr) := Real.exp_le_exp.2 h5
      _ = Real.exp (2 * M₂) / Nr ^ 2 := by
          rw [Real.exp_sub, show 2 * Real.log Nr = Real.log (Nr ^ 2) by rw [Real.log_pow]; norm_num,
            Real.exp_log (by positivity)]
  have h7 : 1 / θ ≤ 2 := by rw [div_le_iff₀ hθ0]; linarith
  calc 1 / θ * Real.exp (-(θ * L)) * Real.exp (Nr * ((θ / Nr) * M +
        (θ / Nr) ^ 2 * Real.exp θ * M₂ / 2))
      = 1 / θ * (Real.exp (-(θ * L)) * Real.exp (Nr * ((θ / Nr) * M +
        (θ / Nr) ^ 2 * Real.exp θ * M₂ / 2))) := by ring
    _ ≤ 2 * (Real.exp (2 * M₂) / Nr ^ 2) := by
        gcongr
    _ = _ := by ring

/-- **Per-label excess**: for `N ≥ 3`, `L ≥ M + 4`: `E (S_i - L)_+ ≤ (2 e^{2 M₂} + 2π Rho)/N²`. -/
theorem excess_single (hrhom : Measurable rho) (hrho : ∀ y, rho y ≤ Rho) (hR : Rho ≠ ⊤)
    (hmass : ∫⁻ y, rho y = 1)
    (hX : ∀ j, Measurable (Xp j)) (hind : iIndepFun Xp P)
    (hlaw : ∀ j (h : Space → ℝ≥0∞), Measurable h → ∫⁻ ω, h (Xp j ω) ∂P = ∫⁻ y, rho y * h y)
    (hN3 : 3 ≤ N) {L : ℝ} (hL : Mone Rho + 4 ≤ L) (i : Fin N) :
    ∫⁻ ω, ENNReal.ofReal (max (tagPotential N (fun j => Xp j ω) i - L) 0) ∂P ≤
      ENNReal.ofReal ((2 * Real.exp (2 * Mtwo Rho) + 2 * Real.pi * Rho.toReal) / (N : ℝ) ^ 2) := by
  have hNr3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hNr0 : (0 : ℝ) < N := by linarith
  set Nr : ℝ := (N : ℝ) with hNr
  set θ : ℝ := Real.log Nr / 2 with hθ
  have hθ1 : 1 / 2 ≤ θ := by have := one_le_log_of_three hNr3; rw [hθ]; linarith
  have hθ0 : 0 < θ := by linarith
  set γ : ℝ := θ / Nr with hγ
  have hγ0 : 0 ≤ γ := by positivity
  have hγθ : γ * Nr ≤ θ := by rw [hγ]; field_simp; exact le_rfl
  set Y : Ω → Fin N → ℝ := fun ω j => ‖Xp i ω - Xp j ω‖⁻¹ with hY
  have hYm : ∀ j, Measurable fun ω => Y ω j := fun j =>
    (((hX i).sub (hX j)).norm).inv
  have hY0 : ∀ ω j, 0 ≤ Y ω j := fun ω j => by simp only [hY]; positivity
  set c₁ : ℝ := (1 / θ) * Real.exp (-(θ * L)) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  set s : Finset (Fin N) := Finset.univ.erase i with hs
  -- pointwise bound
  have hpt : ∀ ω, ENNReal.ofReal (max (tagPotential N (fun j => Xp j ω) i - L) 0) ≤
      ENNReal.ofReal c₁ * ∏ j ∈ s, ENNReal.ofReal (Real.exp (γ * min ‖Xp i ω - Xp j ω‖⁻¹ Nr)) +
      ENNReal.ofReal (Nr⁻¹ * ∑ j ∈ s, max (Y ω j - Nr) 0) := by
    intro ω
    have h := pointwise_split (n := N) hNr0 (Y ω) (hY0 ω) s (θ := θ) (L := L) hθ0
    have hT : 0 ≤ Nr⁻¹ * ∑ j ∈ s, max (Y ω j - Nr) 0 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => le_max_right _ _)
    calc ENNReal.ofReal (max (tagPotential N (fun j => Xp j ω) i - L) 0)
        ≤ ENNReal.ofReal ((1 / θ) * Real.exp (-(θ * L)) *
            ∏ j ∈ s, Real.exp (θ / Nr * min (Y ω j) Nr) +
            Nr⁻¹ * ∑ j ∈ s, max (Y ω j - Nr) 0) := ENNReal.ofReal_le_ofReal h
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) hT, ENNReal.ofReal_mul hc₁0,
            ENNReal.ofReal_prod_of_nonneg (fun j _ => (Real.exp_pos _).le)]
  have hmP : Measurable fun ω => ∏ j ∈ s,
      ENNReal.ofReal (Real.exp (γ * min ‖Xp i ω - Xp j ω‖⁻¹ Nr)) :=
    Finset.measurable_prod _ fun j _ => ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((measurable_const.mul ((hYm j).min measurable_const))))
  have hmT : Measurable fun ω => ENNReal.ofReal (Nr⁻¹ * ∑ j ∈ s, max (Y ω j - Nr) 0) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (Finset.measurable_sum _ fun j _ => ((hYm j).sub measurable_const).max measurable_const))
  -- Chernoff part
  have hM2 : 0 ≤ Mtwo Rho := by have := one_le_Mtwo (Rho := Rho); linarith
  have hchern : ∫⁻ ω, ENNReal.ofReal c₁ * ∏ j ∈ s,
      ENNReal.ofReal (Real.exp (γ * min ‖Xp i ω - Xp j ω‖⁻¹ Nr)) ∂P ≤
      ENNReal.ofReal (2 * Real.exp (2 * Mtwo Rho) / Nr ^ 2) := by
    rw [lintegral_const_mul _ hmP]
    calc ENNReal.ofReal c₁ * ∫⁻ ω, ∏ j ∈ s,
          ENNReal.ofReal (Real.exp (γ * min ‖Xp i ω - Xp j ω‖⁻¹ Nr)) ∂P
        ≤ ENNReal.ofReal c₁ * ENNReal.ofReal (Real.exp (Nr * (γ * Mone Rho +
            γ ^ 2 * Real.exp θ * Mtwo Rho / 2))) :=
          mul_le_mul' le_rfl (exp_moment_bound hrhom hrho hR hmass hX hind hlaw hNr0 hγ0 hγθ i)
      _ = ENNReal.ofReal (c₁ * Real.exp (Nr * (γ * Mone Rho + γ ^ 2 * Real.exp θ * Mtwo Rho / 2))) := by
          rw [ENNReal.ofReal_mul hc₁0]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := chernoff_numeric (M := Mone Rho) hNr3 hM2 hL
          simpa [hc₁, hθ, hγ, mul_assoc] using this
  -- tail part
  have htail : ∫⁻ ω, ENNReal.ofReal (Nr⁻¹ * ∑ j ∈ s, max (Y ω j - Nr) 0) ∂P ≤
      ENNReal.ofReal (2 * Real.pi * Rho.toReal / Nr ^ 2) := by
    have e : ∀ ω, ENNReal.ofReal (Nr⁻¹ * ∑ j ∈ s, max (Y ω j - Nr) 0) =
        ∑ j ∈ s, ENNReal.ofReal Nr⁻¹ * ENNReal.ofReal (max (Y ω j - Nr) 0) := by
      intro ω
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg
        (fun j _ => le_max_right _ _), Finset.mul_sum]
    simp_rw [e]
    have hmt : ∀ j, Measurable fun ω => ENNReal.ofReal (max (Y ω j - Nr) 0) := fun j =>
      ENNReal.measurable_ofReal.comp (((hYm j).sub measurable_const).max measurable_const)
    rw [lintegral_finsetSum s (fun j _ => (hmt j).const_mul _)]
    calc ∑ j ∈ s, ∫⁻ ω, ENNReal.ofReal Nr⁻¹ * ENNReal.ofReal (max (Y ω j - Nr) 0) ∂P
        ≤ ∑ j ∈ s, ENNReal.ofReal Nr⁻¹ * (Rho * ENNReal.ofReal (2 * Real.pi * (1 / Nr) ^ 2)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hji : i ≠ j := fun h => by simp [hs, h] at hj
          rw [lintegral_const_mul _ (hmt j)]
          exact mul_le_mul' le_rfl (tail_expect hrhom hrho hmass hX hind hlaw hNr0 hji)
      _ = ((s.card : ℝ≥0∞) * ENNReal.ofReal Nr⁻¹) *
            (Rho * ENNReal.ofReal (2 * Real.pi * (1 / Nr) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * (Rho * ENNReal.ofReal (2 * Real.pi * (1 / Nr) ^ 2)) := by
          refine mul_le_mul' ?_ le_rfl
          have hcard : (s.card : ℝ) * Nr⁻¹ ≤ 1 := by
            have : (s.card : ℝ) ≤ Nr := by
              rw [hs, Finset.card_erase_of_mem (Finset.mem_univ i)]
              simp only [Finset.card_univ, Fintype.card_fin]
              exact (by exact_mod_cast Nat.sub_le N 1 : ((N - 1 : ℕ) : ℝ) ≤ N)
            rw [← div_eq_mul_inv, div_le_one hNr0]; exact this
          calc (s.card : ℝ≥0∞) * ENNReal.ofReal Nr⁻¹ = ENNReal.ofReal ((s.card : ℝ) * Nr⁻¹) := by
                rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
            _ ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hcard
      _ = ENNReal.ofReal (Rho.toReal) * ENNReal.ofReal (2 * Real.pi * (1 / Nr) ^ 2) := by
          rw [one_mul, ENNReal.ofReal_toReal hR]
      _ = ENNReal.ofReal (2 * Real.pi * Rho.toReal / Nr ^ 2) := by
          rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          congr 1; field_simp
  calc ∫⁻ ω, ENNReal.ofReal (max (tagPotential N (fun j => Xp j ω) i - L) 0) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal c₁ * ∏ j ∈ s,
          ENNReal.ofReal (Real.exp (γ * min ‖Xp i ω - Xp j ω‖⁻¹ Nr)) +
          ENNReal.ofReal (Nr⁻¹ * ∑ j ∈ s, max (Y ω j - Nr) 0)) ∂P := lintegral_mono hpt
    _ = (∫⁻ ω, ENNReal.ofReal c₁ * ∏ j ∈ s,
          ENNReal.ofReal (Real.exp (γ * min ‖Xp i ω - Xp j ω‖⁻¹ Nr)) ∂P) +
        ∫⁻ ω, ENNReal.ofReal (Nr⁻¹ * ∑ j ∈ s, max (Y ω j - Nr) 0) ∂P :=
        lintegral_add_left (hmP.const_mul _) _
    _ ≤ ENNReal.ofReal (2 * Real.exp (2 * Mtwo Rho) / Nr ^ 2) +
        ENNReal.ofReal (2 * Real.pi * Rho.toReal / Nr ^ 2) := add_le_add hchern htail
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Crude bound for small `N`: `E (S_i - L)_+ ≤ E S_i ≤ M` (for `L ≥ 0`). -/
theorem excess_single_crude (hrhom : Measurable rho) (hrho : ∀ y, rho y ≤ Rho) (hR : Rho ≠ ⊤)
    (hmass : ∫⁻ y, rho y = 1)
    (hX : ∀ j, Measurable (Xp j)) (hind : iIndepFun Xp P)
    (hlaw : ∀ j (h : Space → ℝ≥0∞), Measurable h → ∫⁻ ω, h (Xp j ω) ∂P = ∫⁻ y, rho y * h y)
    (hN : 1 ≤ N) {L : ℝ} (hL : 0 ≤ L) (i : Fin N) :
    ∫⁻ ω, ENNReal.ofReal (max (tagPotential N (fun j => Xp j ω) i - L) 0) ∂P ≤
      ENNReal.ofReal (Mone Rho) := by
  have hNr0 : (0 : ℝ) < N := by exact_mod_cast hN
  set Nr : ℝ := (N : ℝ) with hNr
  set s : Finset (Fin N) := Finset.univ.erase i with hs
  have hYm : ∀ j, Measurable fun ω => ‖Xp i ω - Xp j ω‖⁻¹ := fun j =>
    (((hX i).sub (hX j)).norm).inv
  have hpt : ∀ ω, ENNReal.ofReal (max (tagPotential N (fun j => Xp j ω) i - L) 0) ≤
      ∑ j ∈ s, ENNReal.ofReal Nr⁻¹ * ENNReal.ofReal ‖Xp i ω - Xp j ω‖⁻¹ := by
    intro ω
    have h0 : 0 ≤ ∑ j ∈ s, ‖Xp i ω - Xp j ω‖⁻¹ := Finset.sum_nonneg fun j _ => by positivity
    have hS : max (tagPotential N (fun j => Xp j ω) i - L) 0 ≤ Nr⁻¹ * ∑ j ∈ s, ‖Xp i ω - Xp j ω‖⁻¹ := by
      refine max_le ?_ (mul_nonneg (by positivity) h0)
      show Nr⁻¹ * ∑ j ∈ s, ‖Xp i ω - Xp j ω‖⁻¹ - L ≤ _
      linarith
    calc ENNReal.ofReal (max (tagPotential N (fun j => Xp j ω) i - L) 0)
        ≤ ENNReal.ofReal (Nr⁻¹ * ∑ j ∈ s, ‖Xp i ω - Xp j ω‖⁻¹) := ENNReal.ofReal_le_ofReal hS
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg
            (fun j _ => by positivity), Finset.mul_sum]
  have hmj : ∀ j, Measurable fun ω => ENNReal.ofReal Nr⁻¹ * ENNReal.ofReal ‖Xp i ω - Xp j ω‖⁻¹ :=
    fun j => measurable_const.mul (ENNReal.measurable_ofReal.comp (hYm j))
  calc ∫⁻ ω, ENNReal.ofReal (max (tagPotential N (fun j => Xp j ω) i - L) 0) ∂P
      ≤ ∫⁻ ω, ∑ j ∈ s, ENNReal.ofReal Nr⁻¹ * ENNReal.ofReal ‖Xp i ω - Xp j ω‖⁻¹ ∂P :=
        lintegral_mono hpt
    _ = ∑ j ∈ s, ∫⁻ ω, ENNReal.ofReal Nr⁻¹ * ENNReal.ofReal ‖Xp i ω - Xp j ω‖⁻¹ ∂P :=
        lintegral_finsetSum s fun j _ => hmj j
    _ ≤ ∑ j ∈ s, ENNReal.ofReal Nr⁻¹ * ENNReal.ofReal (Mone Rho) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hji : i ≠ j := fun h => by simp [hs, h] at hj
        set H : Space → Space → ℝ≥0∞ := fun x y => ENNReal.ofReal ‖x - y‖⁻¹ with hH
        have hHm : Measurable (Function.uncurry H) := by
          refine ENNReal.measurable_ofReal.comp ?_
          exact ((measurable_fst.sub measurable_snd).norm).inv
        have := lintegral_indep_pair (hX i) (hX j) (hind.indepFun hji) H hHm
        have hmm : Measurable fun ω => ENNReal.ofReal ‖Xp i ω - Xp j ω‖⁻¹ :=
          ENNReal.measurable_ofReal.comp (hYm j)
        rw [lintegral_const_mul _ hmm]
        refine mul_le_mul' le_rfl ?_
        show ∫⁻ ω, H (Xp i ω) (Xp j ω) ∂P ≤ _
        rw [this]
        have hP : IsProbabilityMeasure (P.map (Xp i)) :=
          ⟨by rw [Measure.map_apply (hX i) MeasurableSet.univ]; simp⟩
        calc ∫⁻ x, ∫⁻ ω, H x (Xp j ω) ∂P ∂(P.map (Xp i))
            ≤ ∫⁻ x, ENNReal.ofReal (Mone Rho) ∂(P.map (Xp i)) := by
              refine lintegral_mono fun x => ?_
              have hm : Measurable fun y : Space => ENNReal.ofReal ‖x - y‖⁻¹ :=
                ENNReal.measurable_ofReal.comp (((measurable_const.sub measurable_id).norm).inv)
              rw [show ∫⁻ ω, H x (Xp j ω) ∂P = ∫⁻ ω, ENNReal.ofReal ‖x - Xp j ω‖⁻¹ ∂P from rfl,
                hlaw j _ hm]
              calc ∫⁻ y, rho y * ENNReal.ofReal ‖x - y‖⁻¹
                  = ∫⁻ y, ENNReal.ofReal ‖x - y‖⁻¹ * rho y :=
                    lintegral_congr fun y => mul_comm _ _
                _ ≤ Rho * ENNReal.ofReal (2 * Real.pi) + 1 :=
                    lintegral_inv_density rho Rho hrhom hrho hmass x
                _ = _ := (ofReal_Mone hR).symm
          _ = _ := by simp
    _ ≤ ENNReal.ofReal (Mone Rho) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        calc ((s.card : ℝ≥0∞) * ENNReal.ofReal Nr⁻¹) * ENNReal.ofReal (Mone Rho)
            ≤ 1 * ENNReal.ofReal (Mone Rho) := by
              refine mul_le_mul' ?_ le_rfl
              have hcard : (s.card : ℝ) * Nr⁻¹ ≤ 1 := by
                have : (s.card : ℝ) ≤ Nr := by
                  rw [hs, Finset.card_erase_of_mem (Finset.mem_univ i)]
                  simp only [Finset.card_univ, Fintype.card_fin]
                  exact (by exact_mod_cast Nat.sub_le N 1 : ((N - 1 : ℕ) : ℝ) ≤ N)
                rw [← div_eq_mul_inv, div_le_one hNr0]; exact this
              calc (s.card : ℝ≥0∞) * ENNReal.ofReal Nr⁻¹ = ENNReal.ofReal ((s.card : ℝ) * Nr⁻¹) := by
                    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
                _ ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hcard
          _ = _ := one_mul _

end Abstract

section Main

open TerminalFieldCoulomb

/-- **`initial_excess`** (`eq:initialexcess`, the corresponding source passage).

For the datum `f₀` (admissible: nonnegative, `C¹`, compactly supported, mass `1`) there is a
threshold `L₀` (depending only on `f₀`) such that for every `L ≥ L₀` there is `C` (depending only on
`f₀` and `L`) with the following property.  For every `η` with `0 ≤ η(s) ≤ (s - L)_+` (in
particular the smooth `η` of the source, `(s-L-1)_+ ≤ η ≤ (s-L)_+`), every `N ≥ 1`, and every
standard launch (`IsStandardLaunch`: i.i.d. initial phase points of law `f₀`),
`E U = E Σ_i η(S_i) ≤ C / N`, where `S_i = N⁻¹ Σ_{j≠i} g(X_i - X_j)` (`tagPotential`).
(The source takes `L > M + 12`; the proof here needs only `L ≥ M + 4`.) -/
theorem initial_excess {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ → ℝ,
      (∀ s, 0 ≤ η s ∧ η s ≤ max (s - L) 0) →
      ∀ (N : ℕ), 1 ≤ N → ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space),
        IsStandardLaunch P N f₀ X₀ V₀ W →
          ∫⁻ ω, ENNReal.ofReal (∑ i, η (tagPotential N (X₀ ω) i)) ∂P ≤ ENNReal.ofReal (C / N) := by
  obtain ⟨Rho, hR, hbd⟩ := posDensity_bounded hf₀
  have hfm : Measurable f₀ := hf₀.2.1.continuous.measurable
  have hrhom := measurable_posDensity hfm
  refine ⟨Mone Rho + 4, fun L hL => ?_⟩
  have hM1 := one_le_Mone (Rho := Rho)
  have hL0 : 0 ≤ L := by linarith
  set C₁ : ℝ := 2 * Real.exp (2 * Mtwo Rho) + 2 * Real.pi * Rho.toReal with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨max C₁ (4 * Mone Rho), le_trans hC₁0 (le_max_left _ _), fun η hη N hN Ω _ P _ X₀ V₀ W hL' => ?_⟩
  have hmass := lintegral_posDensity hf₀ hL' hN
  have hX := measurable_X₀ hL'
  have hind := iIndep_X₀ hL'
  have hlaw := lintegral_X₀ hf₀ hL'
  have hNr0 : (0 : ℝ) < N := by exact_mod_cast hN
  -- measurability of the per-label functions
  have hmeas : ∀ i : Fin N, Measurable fun ω =>
      ENNReal.ofReal (max (tagPotential N (fun j => X₀ ω j) i - L) 0) := by
    intro i
    refine ENNReal.measurable_ofReal.comp ?_
    refine (measurable_const.mul (Finset.measurable_sum _ fun j _ => ?_) |>.sub measurable_const).max
      measurable_const
    exact ((((measurable_X₀ hL' i).sub (measurable_X₀ hL' j)).norm).inv)
  have hsum : ∀ ω, ENNReal.ofReal (∑ i, η (tagPotential N (X₀ ω) i)) ≤
      ∑ i : Fin N, ENNReal.ofReal (max (tagPotential N (fun j => X₀ ω j) i - L) 0) := by
    intro ω
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (hη _).1)]
    exact Finset.sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal (hη _).2
  calc ∫⁻ ω, ENNReal.ofReal (∑ i, η (tagPotential N (X₀ ω) i)) ∂P
      ≤ ∫⁻ ω, ∑ i : Fin N, ENNReal.ofReal (max (tagPotential N (fun j => X₀ ω j) i - L) 0) ∂P :=
        lintegral_mono hsum
    _ = ∑ i : Fin N, ∫⁻ ω, ENNReal.ofReal (max (tagPotential N (fun j => X₀ ω j) i - L) 0) ∂P :=
        lintegral_finsetSum _ fun i _ => hmeas i
    _ ≤ ENNReal.ofReal (max C₁ (4 * Mone Rho) / N) := by
        rcases le_or_gt 3 N with h3 | h3
        · -- N ≥ 3
          have hper : ∀ i : Fin N, ∫⁻ ω, ENNReal.ofReal
              (max (tagPotential N (fun j => X₀ ω j) i - L) 0) ∂P ≤
              ENNReal.ofReal (C₁ / (N : ℝ) ^ 2) :=
            fun i => excess_single hrhom hbd hR hmass hX hind hlaw h3 hL i
          calc ∑ i : Fin N, ∫⁻ ω, ENNReal.ofReal
                (max (tagPotential N (fun j => X₀ ω j) i - L) 0) ∂P
              ≤ ∑ _i : Fin N, ENNReal.ofReal (C₁ / (N : ℝ) ^ 2) := Finset.sum_le_sum fun i _ => hper i
            _ = ENNReal.ofReal (C₁ / N) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
                congr 1; field_simp
            _ ≤ _ := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_left _ _) hNr0.le)
        · -- N ∈ {1, 2}
          have hper : ∀ i : Fin N, ∫⁻ ω, ENNReal.ofReal
              (max (tagPotential N (fun j => X₀ ω j) i - L) 0) ∂P ≤ ENNReal.ofReal (Mone Rho) :=
            fun i => excess_single_crude hrhom hbd hR hmass hX hind hlaw hN hL0 i
          calc ∑ i : Fin N, ∫⁻ ω, ENNReal.ofReal
                (max (tagPotential N (fun j => X₀ ω j) i - L) 0) ∂P
              ≤ ∑ _i : Fin N, ENNReal.ofReal (Mone Rho) := Finset.sum_le_sum fun i _ => hper i
            _ = ENNReal.ofReal (N * Mone Rho) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            _ ≤ _ := by
                refine ENNReal.ofReal_le_ofReal ?_
                have hN2 : (N : ℝ) ≤ 2 := by exact_mod_cast (by omega : N ≤ 2)
                rw [le_div_iff₀ hNr0]
                have : (N : ℝ) * (N : ℝ) ≤ 4 := by nlinarith
                nlinarith [le_max_right C₁ (4 * Mone Rho)]

end Main

end TerminalFieldCoulomb.Prep
