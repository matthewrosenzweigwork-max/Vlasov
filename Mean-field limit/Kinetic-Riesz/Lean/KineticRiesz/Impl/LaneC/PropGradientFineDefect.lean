module

public import KineticRiesz.Impl.LaneC.PropGradientFineW
public import KineticRiesz.Impl.LaneC.PropGradientFineDual
public import KineticRiesz.Impl.LaneC.PropGradientFineMV
public import KineticRiesz.Impl.LaneB.ScoreBounds

/-!
# prop:gradient G7c part 2 (author E, reviewer C): the change of position at fixed velocity, dual form

Source l.2618-2631: for `p = f_u ℓ_u[b]` (Lean: `p = f_u • regScore ψ b a_u f_u`, = `ψ(a/b) ∇_v f_u`) and the position shift
`x ↦ x + E(x,v)` at fixed `v`, `‖ρ^E_p - ρ^0_p‖₁ ≤ ∫ |p - J p(x+E,v)| ≤ C ∫ (|E| + |∂E|) ω_u² ≤ C h²`.
Route PRD-69 (phase-space form, C's addendum (a)/(b)): `φ(y) = y + (e(y), 0)`, `e(y) = E_i^{ij}(u)` at the target
`z_i = Z_{t,u}(y)`; `J = |det Dφ|` a.e. (Rademacher). Dual form: for every strongly measurable `Ψ` with `‖Ψ‖ ≤ M`,
`|∫ ⟪p, Ψ∘φ⟫ - ∫ ⟪p, Ψ⟫| ≤ M · C h²`. Ingredients: `exists_eps_dual_inner`, `ae_norm_sub_jac_smul_le`,
`exists_eps_ae_mean_value` (with `m = C ω_u`, `scorebounds` clause 6), `norm_fderiv_le_of_calm` + `fine_shift_calm` (C3),
`weight_local_comparison` (`|e| ≤ 1`), `fine_W_lintegral_le` (G7b).
The smallness `Cl N^{-δ/4} ≤ ε₀` is a hypothesis here; it holds for `N ≥ N₀(δ)` and is discharged in G7f.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneB.Vacuum
open scoped ENNReal NNReal Interval InnerProductSpace

variable {d : ℕ}

theorem norm_inl_zero (v : Pos d) : ‖((v, 0) : Phase d)‖ = ‖v‖ := by
  rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]

/-- Weight comparison under a position shift of size `≤ 1`. -/
theorem shearWeight_shift_le {w : Phase d → ℝ} {Cw : ℝ}
    (hCw : ∀ z z' : Phase d, ‖z - z'‖ ≤ 1 → w z ≤ Real.exp Cw * w z') (u : ℝ) (y : Phase d) {v : Pos d}
    (hv : ‖v‖ ≤ 1) : shearWeight w u (y + (v, 0)) ≤ Real.exp Cw * shearWeight w u y := by
  unfold shearWeight
  refine hCw _ _ ?_
  have : ((((y + (v, 0)).1 - u • (y + (v, 0)).2, (y + (v, 0)).2) : Phase d) - (y.1 - u • y.2, y.2)) =
      ((v, 0) : Phase d) := by
    simp only [Prod.fst_add, Prod.snd_add, add_zero, Prod.mk_sub_mk, sub_self]
    congr 1; abel
  rw [this, norm_inl_zero]; exact hv

theorem phase_isAddHaar : (volume : Measure (Phase d)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

theorem locallyLipschitz_smul_pos : LocallyLipschitz (fun p : ℝ × Pos d => p.1 • p.2) :=
  (contDiff_smul (𝕜 := ℝ) (F := Pos d) (n := 1)).locallyLipschitz

theorem locallyLipschitz_smul_fun {f : Phase d → ℝ} {g : Phase d → Pos d}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) : LocallyLipschitz (fun z => f z • g z) := by
  have h := (locallyLipschitz_smul_pos (d := d)).comp (hf.prodMk hg)
  exact h

theorem smul_ae_differentiable {f : Phase d → ℝ} {g : Phase d → Pos d} {L : ℝ≥0}
    (hf : ContDiff ℝ 1 f) (hg : LipschitzWith L g) :
    ∀ᵐ z, DifferentiableAt ℝ (fun z => f z • g z) z := by
  have := phase_isAddHaar (d := d)
  filter_upwards [hg.ae_differentiableAt (μ := volume)] with z hz
  exact (hf.differentiable one_ne_zero z).smul hz


theorem smul_lipschitzOn_balls {f : Phase d → ℝ} {g : Phase d → Pos d} {L : ℝ≥0}
    (hf : ContDiff ℝ 1 f) (hg : LipschitzWith L g) :
    (∀ R : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K (fun z => f z • g z) (closedBall 0 R)) ∧
      ∀ᵐ z, DifferentiableAt ℝ (fun z => f z • g z) z :=
  ⟨fun R => (locallyLipschitz_smul_fun hf.locallyLipschitz hg.locallyLipschitz).locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 R), smul_ae_differentiable hf hg⟩


theorem integrable_shearWeight {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) (u : ℝ) :
    Integrable (shearWeight w u) := by
  have hωm : Measurable (shearWeight w u) := by
    unfold shearWeight
    exact (hw.2.1.continuous.comp
      ((continuous_fst.sub (continuous_snd.const_smul u)).prodMk continuous_snd)).measurable
  have hwint : Integrable w := hw.2.2.2.mono' hw.2.1.continuous.aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (hw.1 z)]
      nlinarith [hw.1 z, sq_nonneg ‖z.2‖])
  refine ⟨hωm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (f := shearWeight w u) (Eventually.of_forall fun z => (hw.1 _).le),
    lintegral_shearWeight_eq hw u,
    ← ofReal_integral_eq_lintegral_ofReal hwint (Eventually.of_forall fun z => (hw.1 z).le)]
  exact ENNReal.ofReal_lt_top

section Main

variable {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {s CK Ca : ℝ} {w f₀ a₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- **G7c part 2** (source l.2618-2631, dual form; route PRD-69). For `p = f_u • regScore` and the shift
`φ(y) = y + (E_i^{ij}(u)(Z_{t,u} y), 0)`: `|∫ ⟪p, Ψ∘φ⟫ - ∫ ⟪p, Ψ⟫| ≤ M C h²` for every strongly measurable `‖Ψ‖ ≤ M`,
on the good event for every target value, when `Cl N^{-δ/4} ≤ ε₀`. -/
theorem fine_dual_defect_le (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (hψ : IsScoreCutoff ψ)
    {e r₀ : ℝ} (hαs : 1 + s ≤ alpha d e) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ Cl : ℝ, 0 < Cl ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (κ K₀ δ h M : ℝ) (N : ℕ), 0 < κ → ShiftRegime d e κ K₀ r₀ δ N h M →
      Cl * (N : ℝ) ^ (-(δ / 4)) ≤ ε₀ →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ src : Finset (Fin N), ∀ (Z : Config d N) (i j : Fin N),
      ∀ u ∈ Icc (max (t - h) 0) t, ∀ b ∈ Ioc (0 : ℝ) 1,
      (∀ y : Phase d, GoodEvent 2 e r₀ δ h M Zf t src (Function.update Z i (flowAt Zf t u y))) →
      ∀ (Ψ : Phase d → Pos d) (MΨ : ℝ), StronglyMeasurable Ψ → (∀ x, ‖Ψ x‖ ≤ MΨ) →
      |(∫ y, ⟪f u y • regScore ψ b (aAt a₀ Zf u) (f u) y,
          Ψ (y + ((Eshift K χ r₀ M δ h (alpha d e) f Zf src
            (Function.update Z i (flowAt Zf t u y)) i j t u, 0) : Phase d))⟫_ℝ) -
        ∫ y, ⟪f u y • regScore ψ b (aAt a₀ Zf u) (f u) y, Ψ y⟫_ℝ| ≤ MΨ * (C * h ^ 2) := by
  have := phase_isAddHaar (d := d)
  obtain ⟨Cc, hCc, hcalm⟩ := fine_shift_calm hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hαs hr₀
  obtain ⟨CL, hCL, hlip⟩ := fine_shift_lip hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hαs hr₀
  obtain ⟨CB, hCB, hB⟩ := fine_W_lintegral_le hd hK2 hs hKb hr hw hsol hZ e r₀
  obtain ⟨Cs0, hS⟩ := scorebounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
  obtain ⟨Cw, hCw⟩ := LaneA.weight_local_comparison hw
  obtain ⟨ε₁, h01, h11, hdual⟩ := exists_eps_dual_inner (volume : Measure (Phase d)) (F := Pos d)
  obtain ⟨ε₂, h02, hmv⟩ := exists_eps_ae_mean_value (volume : Measure (Phase d)) (F := Pos d)
  set Cs := max Cs0 0 with hCsdef
  have hCs : 0 ≤ Cs := le_max_right _ _
  set jc := jacConst (Phase d) with hjc
  have hjc0 : 0 ≤ jc := jacConst_nonneg
  set Kc : ℝ := (1 + jc) * Cs * Real.exp Cw * Cc with hKcdef
  have hKc0 : 0 ≤ Kc := by positivity
  set ε₀ : ℝ := min (min (ε₁ : ℝ) (ε₂ : ℝ)) (1 / 2) with hε₀
  have hε₀pos : 0 < ε₀ := lt_min (lt_min (by exact_mod_cast h01) (by exact_mod_cast h02)) (by norm_num)
  refine ⟨Kc * CB + 1, by positivity, max CL (6 * Cc), lt_max_of_lt_left hCL, ε₀, hε₀pos,
    fun κ K₀ δ h M N hκ hR hsmall t ht src Z i j u hu b hb hG Ψ MΨ hΨ hM => ?_⟩
  obtain ⟨hN2, hM0, hh, -, -, -, -, -⟩ := regime_basic hκ hR
  have hN0 : (0 : ℝ) < N := by linarith
  have hx0 : 0 < (N : ℝ) ^ (-(δ / 4)) := Real.rpow_pos_of_pos hN0 _
  have hut : u ≤ t := hu.2
  have hu0 : 0 ≤ u := (le_max_right _ _).trans hu.1
  have huT : u ∈ Icc (0 : ℝ) T := ⟨hu0, hut.trans ht.2⟩
  set α := alpha d e with hα
  set e' : Phase d → Pos d := fun y => Eshift K χ r₀ M δ h α f Zf src
    (Function.update Z i (flowAt Zf t u y)) i j t u with he'
  set W : Phase d → ℝ := fun y => fineW δ h α M r₀ Zf t u src
    (Function.update Z i (flowAt Zf t u y)) i with hWdef
  set et : Phase d → Phase d := fun y => ((e' y, 0) : Phase d) with het
  set p : Phase d → Pos d := fun y => f u y • regScore ψ b (aAt a₀ Zf u) (f u) y with hp
  set ω : Phase d → ℝ := shearWeight w u with hω
  obtain ⟨hWle, hLipE⟩ := hlip κ K₀ δ h M N hκ hR t ht src Z i j u hu 2 le_rfl hG
  have hEb : ∀ y, ‖e' y‖ ≤ Cc * W y := fun y => (hcalm κ K₀ δ h M N hκ hR t ht src Z i j u hu y).1
  have hW0 : ∀ y, 0 ≤ W y := fun y =>
    (mul_nonneg_iff_of_pos_left hCc).1 ((norm_nonneg _).trans (hEb y))
  have hClN : max CL (6 * Cc) * (N : ℝ) ^ (-(δ / 4)) ≤ ε₀ := hsmall
  have hE1 : ∀ y, ‖e' y‖ ≤ 1 := fun y => by
    have h1 : Cc * W y ≤ 6 * Cc * (N : ℝ) ^ (-(δ / 4)) := by
      have := mul_le_mul_of_nonneg_left (hWle y) hCc.le; linarith
    have h2 : 6 * Cc * (N : ℝ) ^ (-(δ / 4)) ≤ max CL (6 * Cc) * (N : ℝ) ^ (-(δ / 4)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hx0.le
    have h3 : ε₀ ≤ 1 / 2 := min_le_right _ _
    linarith [hEb y]
  set εr : ℝ := max CL (6 * Cc) * (N : ℝ) ^ (-(δ / 4)) with hεr
  have hεr0 : 0 ≤ εr := by positivity
  set ε : ℝ≥0 := εr.toNNReal with hεdef
  have hεcoe : (ε : ℝ) = εr := Real.coe_toNNReal _ hεr0
  have hetsub : ∀ y y', et y' - et y = ((e' y' - e' y, 0) : Phase d) := fun y y' => by
    simp only [het, Prod.mk_sub_mk, sub_zero]
  have hetLip : LipschitzWith ε et := by
    refine LipschitzWith.of_dist_le_mul fun y' y => ?_
    rw [dist_eq_norm, dist_eq_norm, hetsub, norm_inl_zero, hεcoe]
    refine (hLipE y y').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le
  have hε1 : ε ≤ ε₁ := by
    rw [hεdef, Real.toNNReal_le_iff_le_coe]
    exact hClN.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ ε₂ := by
    rw [hεdef, Real.toNNReal_le_iff_le_coe]
    exact hClN.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεlt : ε < 1 := hε1.trans_lt h11
  -- derivative bound (C3 via D3)
  have hDe : ∀ y, ‖fderiv ℝ et y‖ ≤ Cc * W y := fun y => by
    refine norm_fderiv_le_of_calm ((norm_nonneg _).trans (hEb y)) fun ε' hε' => ?_
    filter_upwards [(hcalm κ K₀ δ h M N hκ hR t ht src Z i j u hu y).2 ε' hε'] with y' hy'
    rw [hetsub, norm_inl_zero]; exact hy'
  -- score bounds at time `u`
  have hSu := hS b hb u huT
  simp only at hSu
  obtain ⟨⟨Lb, hLb⟩, -, -, -, hpb, hpd⟩ := hSu
  have hfC1 : ContDiff ℝ 1 (f u) := (hsol.regular u huT).1
  have hpb' : ∀ z, ‖p z‖ ≤ Cs * ω z := fun z =>
    (hpb z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw.1 _).le)
  have hpd' : ∀ᵐ z, ‖fderiv ℝ p z‖ ≤ Cs * ω z := by
    filter_upwards [hpd] with z hz
    exact hz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw.1 _).le)
  have hωc : Continuous ω := by
    rw [hω]; unfold shearWeight; exact hw.2.1.continuous.comp (by fun_prop)
  have hpc : Continuous p := hfC1.continuous.smul hLb.continuous
  have hpint : Integrable p :=
    ((integrable_shearWeight hw u).const_mul Cs).mono' hpc.aestronglyMeasurable
      (Eventually.of_forall hpb')
  obtain ⟨hDint, hdb⟩ := hdual et ε hetLip hε1 p Ψ MΨ hpint hΨ hM
  have hMΨ : 0 ≤ MΨ := (norm_nonneg _).trans (hM 0)
  -- the shift moves only the position, by at most one
  have hωshift : ∀ y, ∀ c ∈ Icc (0 : ℝ) 1, ω (y + c • et y) ≤ Real.exp Cw * ω y := fun y c hc => by
    have : y + c • et y = y + ((c • e' y, 0) : Phase d) := by
      simp only [het, Prod.smul_mk, smul_zero]
    rw [this, hω]
    refine shearWeight_shift_le hCw u y ?_
    rw [norm_smul, Real.norm_of_nonneg hc.1]
    nlinarith [hE1 y, norm_nonneg (e' y), hc.2]
  have hmv' := hmv et ε hetLip hε2 p (fun z => Cs * ω z)
    (smul_lipschitzOn_balls hfC1 hLb).1 (measurable_const.mul hωc.measurable)
    (smul_lipschitzOn_balls hfC1 hLb).2 hpd'
  have hpt : ∀ᵐ y, ENNReal.ofReal ‖p y - |(fderiv ℝ (fun x => x + et x) y).det| • p (y + et y)‖ ≤
      ENNReal.ofReal Kc * (ENNReal.ofReal (W y) * ENNReal.ofReal (ω y)) := by
    filter_upwards [hmv', ae_norm_sub_jac_smul_le volume hetLip hεlt p] with y h1 h2
    have hety : ‖et y‖ = ‖e' y‖ := norm_inl_zero _
    have hω0 : 0 ≤ ω y := (hw.1 _).le
    have hEω : 0 ≤ Real.exp Cw * ω y := mul_nonneg (Real.exp_pos _).le hω0
    have hI : ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (Cs * ω (y + c • et y) * ‖et y‖) ≤
        ENNReal.ofReal (Cs * (Real.exp Cw * ω y) * (Cc * W y)) := by
      calc ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (Cs * ω (y + c • et y) * ‖et y‖)
          ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (Cs * (Real.exp Cw * ω y) * (Cc * W y)) :=
            setLIntegral_mono measurable_const fun c hc => ENNReal.ofReal_le_ofReal (by
              rw [hety]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hωshift y c hc) hCs) (hEb y)
                (norm_nonneg _) (mul_nonneg hCs hEω))
        _ = ENNReal.ofReal (Cs * (Real.exp Cw * ω y) * (Cc * W y)) := by
            rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
    have hpφ : ‖p (y + et y)‖ ≤ Cs * (Real.exp Cw * ω y) := by
      have := hωshift y 1 ⟨zero_le_one, le_rfl⟩
      rw [one_smul] at this
      exact (hpb' _).trans (mul_le_mul_of_nonneg_left this hCs)
    have hfirst : ENNReal.ofReal ‖p y - p (y + et y)‖ ≤
        ENNReal.ofReal (Cs * (Real.exp Cw * ω y) * (Cc * W y)) := by
      rw [norm_sub_rev]; exact h1.trans hI
    calc ENNReal.ofReal ‖p y - |(fderiv ℝ (fun x => x + et x) y).det| • p (y + et y)‖
        ≤ ENNReal.ofReal (‖p y - p (y + et y)‖ + jc * ‖fderiv ℝ et y‖ * ‖p (y + et y)‖) :=
          ENNReal.ofReal_le_ofReal h2
      _ = ENNReal.ofReal ‖p y - p (y + et y)‖ +
          ENNReal.ofReal (jc * ‖fderiv ℝ et y‖ * ‖p (y + et y)‖) :=
          ENNReal.ofReal_add (norm_nonneg _) (by positivity)
      _ ≤ ENNReal.ofReal (Cs * (Real.exp Cw * ω y) * (Cc * W y)) +
          ENNReal.ofReal (jc * (Cc * W y) * (Cs * (Real.exp Cw * ω y))) := by
          refine add_le_add hfirst (ENNReal.ofReal_le_ofReal ?_)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hDe y) hjc0) hpφ (norm_nonneg _)
            (mul_nonneg hjc0 (mul_nonneg hCc.le (hW0 y)))
      _ = ENNReal.ofReal Kc * (ENNReal.ofReal (W y) * ENNReal.ofReal (ω y)) := by
          rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hCs hEω) (mul_nonneg hCc.le (hW0 y)))
            (mul_nonneg (mul_nonneg hjc0 (mul_nonneg hCc.le (hW0 y))) (mul_nonneg hCs hEω)),
            ← ENNReal.ofReal_mul (hW0 y),
            ← ENNReal.ofReal_mul hKc0]
          congr 1
          rw [hKcdef]; ring
  have hint : ∫ y, ‖p y - |(fderiv ℝ (fun x => x + et x) y).det| • p (y + et y)‖ ≤
      (Kc * CB + 1) * h ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => norm_nonneg _)
      hDint.norm.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    calc ∫⁻ y, ENNReal.ofReal ‖p y - |(fderiv ℝ (fun x => x + et x) y).det| • p (y + et y)‖
        ≤ ∫⁻ y, ENNReal.ofReal Kc * (ENNReal.ofReal (W y) * ENNReal.ofReal (ω y)) :=
          lintegral_mono_ae hpt
      _ = ENNReal.ofReal Kc * ∫⁻ y, ENNReal.ofReal (W y) * ENNReal.ofReal (ω y) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal Kc * ENNReal.ofReal (CB * h ^ 2) :=
          mul_le_mul' le_rfl (hB κ K₀ δ h M N hκ hR t ht src Z i u hu).2
      _ ≤ ENNReal.ofReal ((Kc * CB + 1) * h ^ 2) := by
          rw [← ENNReal.ofReal_mul hKc0]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg h])
  exact hdb.trans (mul_le_mul_of_nonneg_left hint hMΨ)

end Main

end KineticRiesz.Impl.LaneC.PropGradientAux
