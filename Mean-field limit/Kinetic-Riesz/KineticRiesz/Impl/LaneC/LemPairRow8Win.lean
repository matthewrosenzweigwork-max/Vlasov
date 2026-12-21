module

public import KineticRiesz.Impl.LaneC.LemPairNode4
public import KineticRiesz.Impl.LaneC.LemPairScore

/-!
# lem:pair, row 8: second-range measurability and a.e. differentiability on one window

Consumers: `Row8Window` conjunct 3 (second range), hence `lem_pair`.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal ContDiff

namespace KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow

variable {d : ℕ}

/-- The second-range integral is jointly continuous in `(pair, endpoint velocities)`. -/
theorem score_integral_continuous {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ}
    {f : ℝ → Phase d → ℝ} {a : ℝ → Phase d → ℝ} {u₀ t h r b : ℝ}
    {P : Phase d × Phase d → ℝ → Phase d × Phase d} (hut : u₀ ≤ t)
    (hPc : ContinuousOn (fun p : (Phase d × Phase d) × ℝ => P p.1 p.2) (univ ×ˢ Icc u₀ t))
    (hKrc : Continuous (Kr K χ r)) {Rf : ℝ → Phase d → Pos d}
    (hRc : Continuous (Function.uncurry Rf))
    (hReq : ∀ u ∈ Icc u₀ t, ∀ z, Rf u z = ψ (a u z / b) • velScore (f u) z) :
    Continuous fun q : (Phase d × Phase d) × (Pos d × Pos d) =>
      ∫ u in u₀..t, (1 - (t - u) / h) *
        inner ℝ (Kr K χ r ((P q.1 u).1.1 - (P q.1 u).2.1))
          (ψ (a u (P (withVel q.1 q.2) u).1 / b) • velScore (f u) (P (withVel q.1 q.2) u).1) := by
  set pr : ℝ → ℝ := fun u => (projIcc u₀ t hut u : ℝ) with hpr
  have hprc : Continuous pr := continuous_subtype_val.comp continuous_projIcc
  have hP' : Continuous fun p : (Phase d × Phase d) × ℝ => P p.1 (pr p.2) :=
    hPc.comp_continuous (f := fun p : (Phase d × Phase d) × ℝ => (p.1, pr p.2))
      (continuous_fst.prodMk (hprc.comp continuous_snd))
      fun p => ⟨mem_univ _, (projIcc u₀ t hut p.2).2⟩
  have heq : (fun q : (Phase d × Phase d) × (Pos d × Pos d) =>
      ∫ u in u₀..t, (1 - (t - u) / h) *
        inner ℝ (Kr K χ r ((P q.1 u).1.1 - (P q.1 u).2.1))
          (ψ (a u (P (withVel q.1 q.2) u).1 / b) • velScore (f u) (P (withVel q.1 q.2) u).1)) =
      fun q => ∫ u in u₀..t, (1 - (t - u) / h) *
        inner ℝ (Kr K χ r ((P q.1 (pr u)).1.1 - (P q.1 (pr u)).2.1))
          (Rf (pr u) (P (withVel q.1 q.2) (pr u)).1) := by
    funext q
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hut] at hu
    have hpu : pr u = u := by simp only [hpr, projIcc_of_mem hut hu]
    simp only [hpu, hReq u hu]
  rw [heq]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ u₀ t
  have h1 : Continuous fun p : ((Phase d × Phase d) × (Pos d × Pos d)) × ℝ =>
      P p.1.1 (pr p.2) := hP'.comp (continuous_fst.fst.prodMk continuous_snd)
  have h2 : Continuous fun p : ((Phase d × Phase d) × (Pos d × Pos d)) × ℝ =>
      P (withVel p.1.1 p.1.2) (pr p.2) := by
    refine hP'.comp (Continuous.prodMk ?_ continuous_snd)
    fun_prop
  refine ((continuous_const.sub ((continuous_const.sub continuous_snd).div_const h)).mul
    ((hKrc.comp ((h1.fst.fst).sub h1.snd.fst)).inner
      (hRc.comp ((hprc.comp continuous_snd).prodMk h2.fst))))

/-- The second-range score-only derivative is Borel in the pair. -/
theorem scoreDeriv_measurable {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ}
    {f : ℝ → Phase d → ℝ} {a : ℝ → Phase d → ℝ} {u₀ t h r b : ℝ}
    {P : Phase d × Phase d → ℝ → Phase d × Phase d} (hut : u₀ ≤ t)
    (hPc : ContinuousOn (fun p : (Phase d × Phase d) × ℝ => P p.1 p.2) (univ ×ˢ Icc u₀ t))
    (hKrc : Continuous (Kr K χ r)) {Rf : ℝ → Phase d → Pos d}
    (hRc : Continuous (Function.uncurry Rf))
    (hReq : ∀ u ∈ Icc u₀ t, ∀ z, Rf u z = ψ (a u z / b) • velScore (f u) z) :
    Measurable fun zz => ‖pairBScoreDeriv K χ ψ f a r b h u₀ t P zz‖ := by
  have hc := score_integral_continuous (h := h) hut hPc hKrc hRc hReq
  have hm := measurable_fderiv_with_param ℝ (f := fun (zz : Phase d × Phase d)
    (vv : Pos d × Pos d) => ∫ u in u₀..t, (1 - (t - u) / h) *
        inner ℝ (Kr K χ r ((P zz u).1.1 - (P zz u).2.1))
          (ψ (a u (P (withVel zz vv) u).1 / b) • velScore (f u) (P (withVel zz vv) u).1)) hc
  have he : Measurable fun zz : Phase d × Phase d => (zz, (zz.1.2, zz.2.2)) := by fun_prop
  exact (hm.comp he).norm

/-- Second-range a.e. differentiability (node 4). -/
theorem score_ae_diff {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ}
    {f : ℝ → Phase d → ℝ} {a : ℝ → Phase d → ℝ} {N : ℕ} {R u₀ t h r b : ℝ} {L LR : ℝ≥0}
    {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ u ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f u)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) (hut : u₀ ≤ t) (hth : t - u₀ ≤ h)
    (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32) (hh1 : h ≤ 1)
    (hKrc : Continuous (Kr K χ r)) (hb : 0 < b) {C : ℝ} (hC : 0 ≤ C)
    (ha0 : ∀ u ∈ Icc u₀ t, ∀ z, 0 ≤ a u z)
    (hSl : ∀ u ∈ Icc u₀ t, ∀ z z', ‖z' - z‖ ≤ b →
      ‖ψ (a u z' / b) • velScore (f u) z' - ψ (a u z / b) • velScore (f u) z‖ ≤
        C * (a u z + b)⁻¹ ^ 2 * ‖z' - z‖)
    {Rf : ℝ → Phase d → Pos d} (hRc : Continuous (Function.uncurry Rf))
    (hRL : ∀ u, ∃ C', LipschitzWith C' (Rf u))
    (hReq : ∀ u ∈ Icc u₀ t, ∀ z, Rf u z = ψ (a u z / b) • velScore (f u) z)
    {μ : Measure (Phase d × Phase d)} (hμ : μ ≪ volume) :
    ∀ᵐ zz ∂μ, DifferentiableAt ℝ (fun vv =>
        ∫ u in u₀..t, (1 - (t - u) / h) *
          inner ℝ (Kr K χ r ((P zz u).1.1 - (P zz u).2.1))
            (ψ (a u (P (withVel zz vv) u).1 / b) •
              velScore (f u) (P (withVel zz vv) u).1)) (zz.1.2, zz.2.2) := by
  set pr : ℝ → ℝ := fun u => (projIcc u₀ t hut u : ℝ) with hpr
  have hprc : Continuous pr := continuous_subtype_val.comp continuous_projIcc
  have hprm : ∀ u, pr u ∈ Icc u₀ t := fun u => (projIcc u₀ t hut u).2
  have hFm : ∀ u ∈ Ioc u₀ t, LipschitzWith L (vlasovForce K (f u)) := fun u hu =>
    hF u (Ioc_subset_Icc_self hu)
  have hPc := pairPath_continuousOn hFm hKR hN hP
  have hP' : Continuous fun p : ℝ × (Phase d × Phase d) => (P p.2 (pr p.1)).1 :=
    continuous_fst.comp (hPc.comp_continuous (f := fun p : ℝ × (Phase d × Phase d) =>
      (p.2, pr p.1)) (continuous_snd.prodMk (hprc.comp continuous_fst))
      fun p => ⟨mem_univ _, hprm p.1⟩)
  have hQL : ∀ u, ∃ C', LipschitzWith C' (fun ζ : Phase d × Phase d => (P ζ (pr u)).1) :=
    fun u => ⟨_, LipschitzWith.prod_fst.comp (pairPath_lip hFm hKR hN hP (hprm u))⟩
  have hRc' : Continuous (Function.uncurry fun u => Rf (pr u)) :=
    hRc.comp ((hprc.comp continuous_fst).prodMk continuous_snd)
  have hae := ae_ae_differentiableAt_withVel (Rf := fun u => Rf (pr u)) hRc'
    (fun u => hRL (pr u)) (Q := fun u ζ => (P ζ (pr u)).1) hP' hQL hμ
  filter_upwards [hae] with zz hzz
  have heq : (fun vv : Pos d × Pos d => ∫ u in u₀..t, (1 - (t - u) / h) *
      inner ℝ (Kr K χ r ((P zz u).1.1 - (P zz u).2.1))
        (ψ (a u (P (withVel zz vv) u).1 / b) • velScore (f u) (P (withVel zz vv) u).1)) =
      fun vv => ∫ u in u₀..t, (1 - (t - u) / h) *
        inner ℝ (Kr K χ r ((P zz (pr u)).1.1 - (P zz (pr u)).2.1))
          (Rf (pr u) (P (withVel zz vv) (pr u)).1) := by
    funext vv
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hut] at hu
    have hpu : pr u = u := by simp only [hpr, projIcc_of_mem hut hu]
    simp only [hpu, hReq u hu]
  rw [heq]
  have hk : Continuous fun u => Kr K χ r ((P zz (pr u)).1.1 - (P zz (pr u)).2.1) := by
    have hz : Continuous fun u => P zz (pr u) :=
      hPc.comp_continuous (f := fun u : ℝ => (zz, pr u)) (continuous_const.prodMk hprc)
        fun u => ⟨mem_univ _, hprm u⟩
    exact hKrc.comp (hz.fst.fst.sub hz.snd.fst)
  have hGc : Continuous (Function.uncurry fun (u : ℝ) (vv : Pos d × Pos d) =>
      Rf (pr u) (P (withVel zz vv) (pr u)).1) := by
    refine hRc'.comp (continuous_fst.prodMk (hP'.comp (continuous_fst.prodMk ?_)))
    fun_prop
  refine differentiableAt_inner_intervalIntegral hk
    (continuous_const.sub ((continuous_const.sub continuous_id).div_const h)) hGc
    (L := Real.toNNReal (2 * C * (b⁻¹) ^ 2)) (ε := b / 4) (by positivity) ?_ hzz hut
  intro u hu
  refine LipschitzOnWith.of_dist_le_mul fun vv hvv vv' hvv' => ?_
  rw [mem_ball, dist_eq_norm] at hvv hvv'
  have hpu : pr u = u := by simp only [hpr, projIcc_of_mem hut hu]
  simp only [hpu]
  have hw : withVel (withVel zz vv') vv = withVel zz vv := rfl
  have hw' : ((withVel zz vv').1.2, (withVel zz vv').2.2) = vv' := rfl
  have hd := (pairPath_disp hP hF hKR hN hut hth hsmall hh1 (withVel zz vv') vv hu).1
  rw [hw, hw'] at hd
  have hvn : ‖vv - vv'‖ ≤ b / 2 := by
    calc ‖vv - vv'‖ = ‖(vv - (zz.1.2, zz.2.2)) - (vv' - (zz.1.2, zz.2.2))‖ := by
          congr 1; abel
      _ ≤ ‖vv - (zz.1.2, zz.2.2)‖ + ‖vv' - (zz.1.2, zz.2.2)‖ := norm_sub_le _ _
      _ ≤ b / 2 := by linarith
  have hS := hSl u hu (P (withVel zz vv') u).1 (P (withVel zz vv) u).1 (hd.trans (by linarith))
  rw [hReq u hu, hReq u hu, dist_eq_norm,
    Real.coe_toNNReal _ (by positivity), dist_eq_norm]
  have hab : (a u (P (withVel zz vv') u).1 + b)⁻¹ ≤ b⁻¹ :=
    inv_anti₀ hb (by linarith [ha0 u hu (P (withVel zz vv') u).1])
  have hab0 : 0 ≤ (a u (P (withVel zz vv') u).1 + b)⁻¹ :=
    inv_nonneg.2 (by linarith [ha0 u hu (P (withVel zz vv') u).1])
  calc ‖ψ (a u (P (withVel zz vv) u).1 / b) • velScore (f u) (P (withVel zz vv) u).1 -
        ψ (a u (P (withVel zz vv') u).1 / b) • velScore (f u) (P (withVel zz vv') u).1‖
      ≤ C * (a u (P (withVel zz vv') u).1 + b)⁻¹ ^ 2 * (2 * ‖vv - vv'‖) :=
        hS.trans (mul_le_mul_of_nonneg_left hd (by positivity))
    _ ≤ C * (b⁻¹) ^ 2 * (2 * ‖vv - vv'‖) := by
        gcongr
    _ = 2 * C * b⁻¹ ^ 2 * ‖vv - vv'‖ := by ring

/-- The second-range time integrand is interval integrable. -/
theorem score_integrand_intervalIntegrable {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ}
    {f : ℝ → Phase d → ℝ} {a : ℝ → Phase d → ℝ} {u₀ t h r b : ℝ}
    {P : Phase d × Phase d → ℝ → Phase d × Phase d} (hut : u₀ ≤ t)
    (hPc : ContinuousOn (fun p : (Phase d × Phase d) × ℝ => P p.1 p.2) (univ ×ˢ Icc u₀ t))
    (hKrc : Continuous (Kr K χ r)) {Rf : ℝ → Phase d → Pos d}
    (hRc : Continuous (Function.uncurry Rf))
    (hReq : ∀ u ∈ Icc u₀ t, ∀ z, Rf u z = ψ (a u z / b) • velScore (f u) z)
    (ζ : Phase d × Phase d) (vv : Pos d × Pos d) :
    IntervalIntegrable (fun u => (1 - (t - u) / h) *
      inner ℝ (Kr K χ r ((P ζ u).1.1 - (P ζ u).2.1))
        (ψ (a u (P (withVel ζ vv) u).1 / b) • velScore (f u) (P (withVel ζ vv) u).1))
      volume u₀ t := by
  set pr : ℝ → ℝ := fun u => (projIcc u₀ t hut u : ℝ) with hpr
  have hprc : Continuous pr := continuous_subtype_val.comp continuous_projIcc
  have hz : ∀ ζ', Continuous fun u => P ζ' (pr u) := fun ζ' =>
    hPc.comp_continuous (f := fun u : ℝ => (ζ', pr u)) (continuous_const.prodMk hprc)
      fun u => ⟨mem_univ _, (projIcc u₀ t hut u).2⟩
  have hc : Continuous fun u => (1 - (t - u) / h) *
      inner ℝ (Kr K χ r ((P ζ (pr u)).1.1 - (P ζ (pr u)).2.1))
        (Rf (pr u) (P (withVel ζ vv) (pr u)).1) :=
    (continuous_const.sub ((continuous_const.sub continuous_id).div_const h)).mul
      ((hKrc.comp ((hz ζ).fst.fst.sub (hz ζ).snd.fst)).inner
        (hRc.comp (hprc.prodMk (hz _).fst)))
  refine (hc.continuousOn.congr fun u hu => ?_).intervalIntegrable
  rw [uIcc_of_le hut] at hu
  have hpu : pr u = u := by simp only [hpr, projIcc_of_mem hut hu]
  simp only [hpu, hReq u hu]

end KineticRiesz.Impl.LaneC.LemPairAux
