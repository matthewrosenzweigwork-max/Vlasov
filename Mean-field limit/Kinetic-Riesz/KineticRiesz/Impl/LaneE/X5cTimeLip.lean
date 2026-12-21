module

public import KineticRiesz.Impl.LaneE.X5dSuperDer
public import KineticRiesz.Impl.LaneE.X5dStabLip
public import KineticRiesz.Impl.IntFlowInv

/-!
# th:main approximation chain, X5c.2 input (H2): time continuity of the field in the unit-scale Lipschitz seminorm

Above Coulomb, for a characteristic solution whose datum `μ` is Lipschitz with bounded support (the smooth
approximants `μ_j = u_j / a_j`), `t ↦ E_t` is uniformly continuous on `[0, T]` in the unit-scale Lipschitz
seminorm. This is the continuity of the exit quantity used by the first-exit argument (source l.9400-9407).
Route: the PRD-51 Eulerian core `superder_core` applied to `ρ_u, ρ_t`; the `L¹` distance of the phase densities
`μ ∘ Ψ_u, μ ∘ Ψ_t` is Lipschitz in `|u - t|` through the Lipschitz inverse flows.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5c

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal

variable {d : ℕ}

section Core

variable {T : ℝ} {F : ℝ → Pos d → Pos d} {Φ : ℝ → Phase d → Phase d}
  (hint : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
    IntervalIntegrable (fun u => ((Φ u z).2, F u (Φ u z).1)) volume 0 t)
  (heq : ∀ z, ∀ t ∈ Icc (0 : ℝ) T, Φ t z = z + ∫ u in (0 : ℝ)..t, ((Φ u z).2, F u (Φ u z).1))
  {B : ℝ≥0} (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖F t x‖ ≤ B)
include hint heq hB

/-- Time-Lipschitz bound of the flow, both orders. -/
theorem norm_flow_sub_le (w : Phase d) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T)
    (hb : b ∈ Icc (0 : ℝ) T) :
    ‖Φ a w - Φ b w‖ ≤ (‖w.2‖ + B * T + B) * |a - b| := by
  rcases le_total a b with hab | hba
  · rw [norm_sub_rev, abs_of_nonpos (by linarith), neg_sub]
    exact KineticRiesz.Impl.IntFlow.flow_time_lip hint heq hB w ha.1 hab hb.2
  · rw [abs_of_nonneg (by linarith)]
    exact KineticRiesz.Impl.IntFlow.flow_time_lip hint heq hB w hb.1 hba ha.2

/-- Bounded sets go to bounded sets. -/
theorem norm_flow_le {y : Phase d} {ρ : ℝ} (hy : ‖y‖ ≤ ρ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) T) :
    ‖Φ τ y‖ ≤ ρ + (ρ + B * T + B) * T := by
  have hT : 0 ≤ T := hτ.1.trans hτ.2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have h1 := norm_flow_sub_le hint heq hB y hτ h0
  rw [KineticRiesz.Impl.IntFlow.flow_zero hint heq y hT, sub_zero, abs_of_nonneg hτ.1] at h1
  have hy2 : ‖y.2‖ ≤ ρ := (norm_snd_le y).trans hy
  have hB0 : (0 : ℝ) ≤ B := B.2
  have hc : 0 ≤ ρ + B * T + B := by
    have := norm_nonneg y; nlinarith
  have h2 : (‖y.2‖ + B * T + B) * τ ≤ (ρ + B * T + B) * T :=
    mul_le_mul (by linarith) hτ.2 hτ.1 hc
  have h3 : ‖Φ τ y‖ ≤ ‖y‖ + ‖Φ τ y - y‖ := by
    have := norm_add_le y (Φ τ y - y); simpa using this
  linarith

/-- Off a ball, the data composed with an inverse flow vanish. -/
theorem comp_inv_eq_zero {μ : Phase d → ℝ} {Rμ : ℝ} (hμR : ∀ z, Rμ < ‖z‖ → μ z = 0) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) T) {Ψ : Phase d → Phase d} (hr : Function.RightInverse Ψ (Φ τ))
    {z : Phase d} (hz : Rμ + (Rμ + B * T + B) * T < ‖z‖) : μ (Ψ z) = 0 := by
  refine hμR _ (lt_of_not_ge fun h => ?_)
  have := norm_flow_le hint heq hB h hτ
  rw [hr z] at this
  linarith

/-- Pointwise bound of `|μ ∘ Ψ_u - μ ∘ Ψ_t|`, Lipschitz in `|u - t|` and supported in a ball. -/
theorem abs_comp_inv_sub_le {μ : Phase d → ℝ} {Lμ : ℝ≥0} (hμL : LipschitzWith Lμ μ) {Rμ : ℝ}
    (hμR : ∀ z, Rμ < ‖z‖ → μ z = 0) {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hu : u ∈ Icc (0 : ℝ) T)
    {Ψt Ψu : Phase d → Phase d} (hrt : Function.RightInverse Ψt (Φ t))
    (hlu : Function.LeftInverse Ψu (Φ u)) (hru : Function.RightInverse Ψu (Φ u)) {K : ℝ≥0}
    (hKu : LipschitzWith K Ψu) (z : Phase d) :
    |μ (Ψu z) - μ (Ψt z)| ≤ (closedBall (0 : Phase d) (Rμ + (Rμ + B * T + B) * T)).indicator
      (fun _ => Lμ * K * ((Rμ + (Rμ + B * T + B) * T) + 2 * (B * T) + B) * |u - t|) z := by
  set R' := Rμ + (Rμ + B * T + B) * T with hR'
  by_cases hz : z ∈ closedBall (0 : Phase d) R'
  · rw [indicator_of_mem hz]
    have hzR : ‖z‖ ≤ R' := by simpa using hz
    set w := Ψt z with hw
    have hΦw : Φ t w = z := hrt z
    have hT : 0 ≤ T := ht.1.trans ht.2
    -- velocity of `w`
    have hv := KineticRiesz.Impl.IntFlow.vel_sub hint heq hB w le_rfl ht.1 ht.2
    rw [KineticRiesz.Impl.IntFlow.flow_zero hint heq w hT, hΦw, sub_zero] at hv
    have hw2 : ‖w.2‖ ≤ R' + B * T := by
      have h1 : ‖w.2‖ ≤ ‖z.2‖ + ‖z.2 - w.2‖ := by
        have := norm_sub_norm_le w.2 z.2
        rw [norm_sub_rev] at this; linarith
      have h2 : ‖z.2‖ ≤ R' := (norm_snd_le z).trans hzR
      have h3 : (B : ℝ) * t ≤ B * T := mul_le_mul_of_nonneg_left ht.2 B.2
      linarith
    have hflow := norm_flow_sub_le hint heq hB w ht hu
    have e1 : Ψu z = Ψu (Φ t w) := by rw [hΦw]
    rw [e1, ← Real.dist_eq]
    have hK0 : (0 : ℝ) ≤ K := K.2
    have hL0 : (0 : ℝ) ≤ Lμ := Lμ.2
    calc dist (μ (Ψu (Φ t w))) (μ w) = dist (μ (Ψu (Φ t w))) (μ (Ψu (Φ u w))) := by
          rw [hlu w]
      _ ≤ Lμ * dist (Ψu (Φ t w)) (Ψu (Φ u w)) := hμL.dist_le_mul _ _
      _ ≤ Lμ * (K * dist (Φ t w) (Φ u w)) :=
          mul_le_mul_of_nonneg_left (hKu.dist_le_mul _ _) hL0
      _ ≤ Lμ * (K * ((‖w.2‖ + B * T + B) * |t - u|)) := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hflow hK0) hL0
      _ ≤ Lμ * (K * ((R' + 2 * (B * T) + B) * |t - u|)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) hK0) hL0
      _ = Lμ * K * (R' + 2 * (B * T) + B) * |u - t| := by rw [abs_sub_comm]; ring
  · rw [indicator_of_notMem hz]
    have hz' : R' < ‖z‖ := by simpa using hz
    rw [comp_inv_eq_zero hint heq hB hμR hu hru hz', comp_inv_eq_zero hint heq hB hμR ht hrt hz']
    simp

/-- `L¹` bound of `μ ∘ Ψ_u - μ ∘ Ψ_t`, Lipschitz in `|u - t|`. -/
theorem integral_abs_comp_inv_sub_le {μ : Phase d → ℝ} {Lμ : ℝ≥0} (hμL : LipschitzWith Lμ μ)
    {Rμ : ℝ} (hμR : ∀ z, Rμ < ‖z‖ → μ z = 0) {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (hu : u ∈ Icc (0 : ℝ) T) {Ψt Ψu : Phase d → Phase d} (hrt : Function.RightInverse Ψt (Φ t))
    (hlu : Function.LeftInverse Ψu (Φ u)) (hru : Function.RightInverse Ψu (Φ u)) {K : ℝ≥0}
    (hKu : LipschitzWith K Ψu) :
    ∫ z, |μ (Ψu z) - μ (Ψt z)| ≤
      volume.real (closedBall (0 : Phase d) (Rμ + (Rμ + B * T + B) * T)) *
        (Lμ * K * ((Rμ + (Rμ + B * T + B) * T) + 2 * (B * T) + B) * |u - t|) := by
  set R' := Rμ + (Rμ + B * T + B) * T with hR'
  set c := Lμ * K * (R' + 2 * (B * T) + B) * |u - t| with hc
  have hint' : Integrable ((closedBall (0 : Phase d) R').indicator (fun _ => c)) :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  calc ∫ z, |μ (Ψu z) - μ (Ψt z)|
      ≤ ∫ z, (closedBall (0 : Phase d) R').indicator (fun _ => c) z :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hint'
          (Eventually.of_forall fun z =>
            abs_comp_inv_sub_le hint heq hB hμL hμR ht hu hrt hlu hru hKu z)
    _ = volume.real (closedBall (0 : Phase d) R') * c := by
        rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]

end Core

/-- A continuous function vanishing off a ball is integrable, and so are its velocity slices. -/
theorem integrable_of_supp {f : Phase d → ℝ} (hf : Continuous f) {R : ℝ}
    (hR : ∀ z, R < ‖z‖ → f z = 0) :
    Integrable f ∧ ∀ x : Pos d, Integrable (fun v => f (x, v)) := by
  refine ⟨hf.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : Phase d) R) fun z hz => hR z ?_),
    fun x => (hf.comp (Continuous.prodMk_right x)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) R) fun v hv => hR _ ?_)⟩
  · simpa using hz
  · have h1 : R < ‖v‖ := by simpa using hv
    exact h1.trans_le (norm_snd_le (x, v))


/-- H2 (above Coulomb): the field of a characteristic solution with Lipschitz, boundedly supported datum is
uniformly continuous in time on `[0, T]` in the unit-scale Lipschitz seminorm. -/
theorem unitLip_cont (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    (hsd2 : (d : ℝ) - 2 < s) {μ : Phase d → ℝ} (hμ0 : ∀ z, 0 ≤ μ z) (hμi : Integrable μ)
    {Lμ : ℝ≥0} (hμL : LipschitzWith Lμ μ) {Rμ : ℝ} (hμR : ∀ z, Rμ < ‖z‖ → μ z = 0)
    (hsup : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (μ z)) < ⊤)
    (hlip : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (μ z) (μ z') / edist z z') < ⊤)
    {T : ℝ} {Φ : ℝ → Phase d → Phase d} (h : IsRieszCharSol s μ T Φ) :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, |u - t| ≤ η →
      ∀ x x' : Pos d, ‖x - x'‖ ≤ 1 →
      ‖(rieszField s ((pushDensity μ Φ u).map Prod.fst) x -
          rieszField s ((pushDensity μ Φ t).map Prod.fst) x) -
        (rieszField s ((pushDensity μ Φ u).map Prod.fst) x' -
          rieszField s ((pushDensity μ Φ t).map Prod.fst) x')‖ ≤ ε * ‖x - x'‖ := by
  intro ε hε
  have hs1 : s + 1 < d := by linarith
  have hsd2' : (d : ℝ) < s + 2 := by linarith
  have hd1 : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨L, hL⟩ := h.lip_force hsd2
  obtain ⟨R, hR⟩ := h.density_bound
  have hμm : Measurable μ := hμL.continuous.measurable
  have hne : (volume.withDensity fun z => ENNReal.ofReal (μ z)) univ ≠ ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hμi.lintegral_lt_top.ne
  set M : ℝ≥0 := ((volume.withDensity fun z => ENNReal.ofReal (μ z)) univ).toNNReal with hMdef
  have hM : (volume.withDensity fun z => ENNReal.ofReal (μ z)) univ ≤ M := by
    rw [hMdef, ENNReal.coe_toNNReal hne]
  have hB := X5d.field_bound_sol hd1 hs0 hs1 h hM hR
  set B : ℝ≥0 := ⟨X5d.superB d s R M, X5d.superB_nonneg hs1 R M⟩ with hBdef
  have hmeas := fun y => KineticRiesz.Impl.IntFlow.rieszCharSol_force_meas h y
  have hinv := KineticRiesz.Impl.IntFlow.intFlow_lipschitz_inverse hL hB hmeas
    h.field_integrable h.flow_eq
  choose! Ψ hΨl hΨr hΨL using hinv
  set K : ℝ≥0 := ⟨Real.exp ((max 1 L : ℝ≥0) * T), (Real.exp_pos _).le⟩ with hKdef
  set ρ : ℝ → Pos d → ℝ := fun τ x => ∫ v, μ (Ψ τ (x, v)) with hρdef
  have hmapeq : ∀ τ ∈ Icc (0 : ℝ) T, (pushDensity μ Φ τ).map Prod.fst =
      volume.withDensity (fun x => ENNReal.ofReal (ρ τ x)) := fun τ hτ =>
    LaneA.pushDensity_map_fst_eq hL hB hmeas h.field_integrable h.flow_eq hτ (hΨr τ hτ) hμm hμ0 hμi
  have hpusheq : ∀ τ ∈ Icc (0 : ℝ) T, pushDensity μ Φ τ =
      volume.withDensity (fun z => ENNReal.ofReal (μ (Ψ τ z))) := fun τ hτ =>
    LaneA.pushDensity_eq_withDensity_inv hL hB hmeas h.field_integrable h.flow_eq hτ (hΨr τ hτ) hμm
  set Λ := X5d.lipVConst μ L B T with hΛdef
  have hΛ : 0 ≤ Λ := X5d.lipVConst_nonneg μ L B T
  have hlipρ : ∀ τ ∈ Icc (0 : ℝ) T, ∀ y y' : Pos d, ‖y - y'‖ ≤ 1 →
      |ρ τ y - ρ τ y'| ≤ Λ * ‖y - y'‖ := fun τ hτ y y' hyy =>
    X5d.abs_slice_sub_le_lipV hμ0 (ae_eq_refl μ) hsup hlip hL hB h.field_integrable h.flow_eq hτ
      (hΨr τ hτ) hyy
  have hρ0 : ∀ τ y, 0 ≤ ρ τ y := fun τ y => integral_nonneg fun v => hμ0 _
  have hρc : ∀ τ ∈ Icc (0 : ℝ) T, Continuous (ρ τ) := fun τ hτ =>
    X5d.continuous_of_unitLip (hlipρ τ hτ)
  have hρR : ∀ τ ∈ Icc (0 : ℝ) T, ∀ y, ρ τ y ≤ R := fun τ hτ y =>
    N6.le_of_withDensity_le (hρc τ hτ) (by rw [← hmapeq τ hτ]; exact hR τ hτ) y
  have hρi : ∀ τ ∈ Icc (0 : ℝ) T, Integrable (ρ τ) := fun τ hτ =>
    X5d.integrable_of_withDensity_univ (hρ0 τ) (hρc τ hτ).measurable (M := M)
      (by rw [← hmapeq τ hτ]
          exact X5d.pushDensity_map_fst_univ_le (LaneA.rieszCharSol_continuous_slice h hτ).measurable hM)
  set R' := Rμ + (Rμ + B * T + B) * T with hR'
  have ha : ∀ τ ∈ Icc (0 : ℝ) T, Integrable (fun z => μ (Ψ τ z)) ∧
      ∀ x : Pos d, Integrable (fun v => μ (Ψ τ (x, v))) := fun τ hτ =>
    integrable_of_supp (hμL.continuous.comp (hΨL τ hτ).continuous) (R := R')
      (fun z hz => comp_inv_eq_zero h.field_integrable h.flow_eq hB hμR hτ (hΨr τ hτ) hz)
  set Cv := volume.real (closedBall (0 : Phase d) R') * (Lμ * K * (R' + 2 * (B * T) + B))
    with hCvdef
  -- the time-continuity core
  have hphase : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T,
      ∫ z, |μ (Ψ u z) - μ (Ψ t z)| ≤ Cv * |u - t| := fun t ht u hu => by
    have := integral_abs_comp_inv_sub_le h.field_integrable h.flow_eq hB hμL hμR ht hu (hΨr t ht)
      (hΨl u hu) (hΨr u hu) (hΨL u hu)
    calc _ ≤ _ := this
      _ = Cv * |u - t| := by rw [hCvdef]; ring
  -- choice of `r`
  set p := (d : ℝ) - (s + 1) with hpdef
  have hp : 0 < p := by rw [hpdef]; linarith
  set β := 1 - (s + 1) / d with hβdef
  have hβ : 0 < β := by rw [hβdef, sub_pos, div_lt_one hdpos]; exact hs1
  set e := (1 : ℝ) / (d + 1) with hedef
  have he : 0 < e := by rw [hedef]; positivity
  have hcr : ContinuousAt (fun r : ℝ => (Λ + Λ) * X5d.innerC d s r) 0 := by
    unfold X5d.innerC
    exact continuousAt_const.mul (continuousAt_const.mul
      ((Real.continuousAt_rpow_const 0 _ (Or.inr hp.le)).div_const _))
  have hcr0 : (fun r : ℝ => (Λ + Λ) * X5d.innerC d s r) 0 = 0 := by
    simp only [X5d.innerC, ← hpdef, Real.zero_rpow hp.ne', zero_div, mul_zero]
  obtain ⟨r, hr, hrε⟩ := X5d.exists_pos_le_of_continuousAt hcr hcr0 (half_pos hε)
  have hrle := hrε r hr.le le_rfl
  -- choice of `δ`
  set φ : ℝ → ℝ := fun δ => (0 + X5d.interpConst d (Λ + Λ) * (δ + δ ^ e)) * X5d.outerC d s r +
    8 * (X5d.massConst d s R * δ ^ β) / r with hφdef
  have hcφ : ContinuousAt φ 0 := by
    have h1 := Real.continuousAt_rpow_const 0 e (Or.inr he.le)
    have h2 := Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)
    exact ((continuousAt_const.add (continuousAt_const.mul (continuousAt_id.add h1))).mul
      continuousAt_const).add ((continuousAt_const.mul (continuousAt_const.mul h2)).div_const _)
  have hφ0 : φ 0 = 0 := by
    simp only [hφdef, Real.zero_rpow he.ne', Real.zero_rpow hβ.ne']; ring
  obtain ⟨δs, hδs, hδsε⟩ := X5d.exists_pos_le_of_continuousAt hcφ hφ0 (half_pos hε)
  have hφδ := hδsε δs hδs.le le_rfl
  have hCv : 0 ≤ |Cv| := abs_nonneg Cv
  refine ⟨δs / (|Cv| + 1), by positivity, fun t ht u hu hut x x' hxx => ?_⟩
  have hCη : Cv * |u - t| ≤ δs := by
    have h0 : Cv * |u - t| ≤ |Cv| * |u - t| :=
      mul_le_mul_of_nonneg_right (le_abs_self Cv) (abs_nonneg _)
    have h1 : |Cv| * |u - t| ≤ |Cv| * (δs / (|Cv| + 1)) := mul_le_mul_of_nonneg_left hut hCv
    have h2 : |Cv| * (δs / (|Cv| + 1)) = δs * (|Cv| / (|Cv| + 1)) := by ring
    have h3 : |Cv| / (|Cv| + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have h4 : δs * (|Cv| / (|Cv| + 1)) ≤ δs := mul_le_of_le_one_right hδs.le h3
    linarith
  have hph : ∫ z, |μ (Ψ u z) - μ (Ψ t z)| ≤ δs := (hphase t ht u hu).trans hCη
  have hL1 : ∫ y, |ρ u y - ρ t y| ≤ δs :=
    (X5d.integral_abs_slice_sub_le measurable_id (MeasurePreserving.id volume) (ha u hu).1
      (ha t ht).1 (ha u hu).2 (ha t ht).2).trans hph
  have hRu : (volume.withDensity fun z => ENNReal.ofReal (μ (Ψ u z))).map Prod.fst ≤
      (R : ℝ≥0∞) • volume := by rw [← hpusheq u hu]; exact hR u hu
  have hRt : (volume.withDensity fun z => ENNReal.ofReal (μ (Ψ t z))).map Prod.fst ≤
      (R : ℝ≥0∞) • volume := by rw [← hpusheq t ht]; exact hR t ht
  have hQ : ∀ z, ‖rieszField s (volume.withDensity fun y => ENNReal.ofReal (ρ u y)) z -
      rieszField s (volume.withDensity fun y => ENNReal.ofReal (ρ t y)) z‖ ≤
        X5d.massConst d s R * δs ^ β := fun z => by
    rw [← hmapeq u hu, ← hmapeq t ht, hpusheq u hu, hpusheq t ht]
    exact X5d.norm_rieszField_sub_le_mass hd1 hs0 hs1 (f := fun z => μ (Ψ u z))
      (F := fun z => μ (Ψ t z)) (fun _ => hμ0 _) (fun _ => hμ0 _) (ha u hu).1 (ha t ht).1
      measurable_fst hRu hRt hδs hph z
  have hmain := X5d.superder_core hd1 hs0 hs1 hsd2' (hρ0 u) (hρ0 t) (hρc u hu).measurable
    (hρc t ht).measurable (hρi u hu) (hρi t ht) (hρR u hu) (hρR t ht) hΛ hΛ (hlipρ u hu)
    (hlipρ u hu) (hlipρ t ht) (G := 0) (fun y => by simp) ((hρi u hu).sub (hρi t ht)) hL1 hQ hr hxx
  rw [hmapeq u hu, hmapeq t ht]
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have e1 : (0 + X5d.interpConst d (Λ + Λ) * (δs + δs ^ ((1 : ℝ) / (d + 1)))) * X5d.outerC d s r +
      8 * (X5d.massConst d s R * δs ^ β) / r = φ δs := by simp only [hφdef, hedef]
  linarith

end KineticRiesz.Impl.LaneE.X5c
