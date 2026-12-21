module

public import KineticRiesz.LaneG.FailureTimeAbstract
public import KineticRiesz.LaneG.FailureSpeed
public import KineticRiesz.LaneG.FailureLiouvilleI2
public import KineticRiesz.Impl.LaneE.CriterionSymm

/-!
# th:failure, sub-chain (v), node Fv5b: eq:time for the law eq:two over a general central law

Source l.5777-5806 with the energy bound l.6420-6426 (`s > 0`). For any probability law `μ` of the
central configuration that is a.e. collision-free with group energy at most `G` (coupling `λ/N`),
the law eq:two `P` built from the exact motion to `∓h` satisfies:
* a.e. unique survival on `[0,1]` with coupling `λ`;
* a.e.-measurability of the time-one map;
* for every admissible test (`0 ≤ φ ≤ 1`, `φ + φ∘S ≤ 1`, Lipschitz constant `L`) and every label,
  `∫ φ(x_i(1)) dP ≤ 1/2 + L h √(2NG)/N`.
The branch maps are a.e.-measurable by the staged I2 flow (`failure_liouville_I2`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology KineticRiesz.LaneG KineticRiesz.LaneG.Scaling
  KineticRiesz.Impl.LaneE.Criterion
open scoped ENNReal

variable {d N : ℕ}

/-- Unique survival on `[0,1]` with coupling `λ` from every collision-free configuration. -/
theorem survivesUniquelyOn_lam {s lam : ℝ} (hs : 0 ≤ s) (hlam : 0 < lam) {Z : Config d N}
    (hZ : NoCollision Z) : SurvivesUniquelyOn (odeField s lam) 1 Z := by
  obtain ⟨w, hw0, hw⟩ := exists_global_flow hs hlam hZ
  have hsol := isCFSolution_shift hw 0 1
  simp only [add_zero, hw0] at hsol
  exact ⟨_, hsol, fun z' hz' => isCFSolution_eqOn_lam hs hsol hz'⟩

theorem noCollision_scaleMap_self {a : ℝ} (ha : a ≠ 0) {Z : Config d N} (hZ : NoCollision Z) :
    NoCollision (scaleMap a a Z) := fun i j hij h =>
  hZ i j hij (smul_right_injective _ ha h)

/-- The time-one map with coupling `λ` is continuous on the collision-free set (eq:scale from F4). -/
theorem continuousOn_particlePath_lam {s lam : ℝ} (hs : 0 ≤ s) (hlam : 0 < lam) :
    ContinuousOn (fun Z : Config d N => particlePath (odeField s lam) 1 Z timeOne)
      {Z | NoCollision Z} := by
  set a := (lam * 1 ^ 2) ^ (-1 / (s + 2)) with ha_def
  have ha : 0 < a := scale_pos hlam one_pos
  have hrel : lam * 1 ^ 2 * a ^ (s + 2) = 1 := scale_rel hs hlam one_pos
  have hc1 := continuousOn_particlePath (d := d) (N := N) hs
  have hg : ContinuousOn (fun Z : Config d N =>
      scaleMap a⁻¹ a⁻¹ (particlePath (odeField s 1) 1 (scaleMap a a Z) timeOne))
      {Z | NoCollision Z} := by
    refine (scaleCLM d N a⁻¹ a⁻¹).continuous.comp_continuousOn
      (hc1.comp (scaleCLM d N a a).continuous.continuousOn ?_)
    intro Z hZ
    exact noCollision_scaleMap_self ha.ne' hZ
  refine hg.congr fun Z hZ => ?_
  have h := (survivesUniquelyOn_scale ha hrel (survivesUniquelyOn_lam hs hlam hZ)).2 timeOne
  show particlePath (odeField s lam) 1 Z timeOne =
    scaleMap a⁻¹ a⁻¹ (particlePath (odeField s 1) 1 (scaleMap a a Z) timeOne)
  rw [h, scaleMap_scaleMap_inv ha.ne' ha.ne']

/-- a.e. statements pass through `eqTwoLaw` for a relabelling-invariant measurable set. -/
theorem eqTwoLaw_ae_mem (S : Pos d ≃ₗᵢ[ℝ] Pos d) (μ : Measure (Config d N))
    {Φm Φp : Config d N → Config d N} (hΦm : AEMeasurable Φm μ) (hΦp : AEMeasurable Φp μ)
    {U : Set (Config d N)} (hU : MeasurableSet U) (hperm : ∀ Z (σ : Equiv.Perm (Fin N)), Z ∘ σ ∈ U ↔ Z ∈ U)
    (hm : ∀ᵐ Z ∂μ, Φm Z ∈ U) (hp : ∀ᵐ Z ∂μ, (fun l => ((S (Φp Z l).1), S (Φp Z l).2)) ∈ U) :
    ∀ᵐ Z ∂(eqTwoLaw S μ Φm Φp), Z ∈ U := by
  have hSp : AEMeasurable (fun Z l => ((S (Φp Z l).1), S (Φp Z l).2)) μ :=
    (measurable_phaseMap S).comp_aemeasurable hΦp
  set ν := mixLaw (μ.map Φm) (μ.map fun Z l => ((S (Φp Z l).1), S (Φp Z l).2))
  have hν : ν Uᶜ = 0 := by
    simp only [ν, mixLaw, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    rw [Measure.map_apply_of_aemeasurable hΦm hU.compl,
      Measure.map_apply_of_aemeasurable hSp hU.compl]
    rw [ae_iff] at hm hp
    simp only [Set.preimage_compl]
    have e1 : μ (Φm ⁻¹' U)ᶜ = 0 := by simpa [Set.compl_def] using hm
    have e2 : μ ((fun Z l => ((S (Φp Z l).1), S (Φp Z l).2)) ⁻¹' U)ᶜ = 0 := by
      simpa [Set.compl_def] using hp
    rw [e1, e2]; simp
  rw [ae_iff]
  show eqTwoLaw S μ Φm Φp Uᶜ = 0
  rw [eqTwoLaw, symmLaw_apply _ hU.compl]
  have : ∀ σ : Equiv.Perm (Fin N), ν ((fun Z : Config d N => Z ∘ σ) ⁻¹' Uᶜ) = 0 := by
    intro σ
    have hpre : (fun Z : Config d N => Z ∘ σ) ⁻¹' Uᶜ = Uᶜ := by
      ext Z; simp [hperm]
    rw [hpre, hν]
  rw [Finset.sum_eq_zero fun σ _ => this σ, mul_zero]

/-- eq:time for the law eq:two over a general central law (`s > 0`). -/
theorem time_bound_eqTwoLaw {s lam h G : ℝ} {L : NNReal} (hs : 0 < s)
    (hsd : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hlam : 0 < lam) (hh : 0 ≤ h) (hN : 0 < N)
    (μ : Measure (Config d N)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ Z ∂μ, NoCollision Z ∧ groupEnergy s (lam / N) Z ≤ G)
    {φ : Pos d → ℝ} (hφb : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (hφS : ∀ x, φ x + φ (srcS d x) ≤ 1)
    (hL : LipschitzWith L φ) :
    (∀ᵐ Z ∂(eqTwoLaw (srcS d) μ (exactFlowAt (odeField s lam) (-h) h (-h))
        (exactFlowAt (odeField s lam) (-h) h h)), SurvivesUniquelyOn (odeField s lam) 1 Z) ∧
      AEMeasurable (fun Z => particlePath (odeField s lam) 1 Z timeOne)
        (eqTwoLaw (srcS d) μ (exactFlowAt (odeField s lam) (-h) h (-h))
          (exactFlowAt (odeField s lam) (-h) h h)) ∧
      ∀ i : Fin N, ∫ Z, φ ((particlePath (odeField s lam) 1 Z timeOne) i).1
          ∂(eqTwoLaw (srcS d) μ (exactFlowAt (odeField s lam) (-h) h (-h))
            (exactFlowAt (odeField s lam) (-h) h h)) ≤
        1 / 2 + L * h * (Real.sqrt (2 * N * G) / N) := by
  have hs0 : 0 ≤ s := hs.le
  set F := odeField (d := d) (N := N) s lam
  set Φm := exactFlowAt F (-h) h (-h)
  set Φp := exactFlowAt F (-h) h h
  set P := eqTwoLaw (srcS d) μ Φm Φp
  obtain ⟨Φ, -, hΦm, hΦeq, -⟩ := failure_liouville_I2 d N s lam h hsd hlam hh
  -- the branch maps agree with the global flow and with the measurable I2 flow
  have hbr : ∀ Z : Config d N, NoCollision Z → ∃ w : ℝ → Config d N, w 0 = Z ∧
      (∀ t, NoCollision (w t) ∧ HasDerivAt w (F (w t)) t) ∧
      Φm Z = w (-h) ∧ Φp Z = w h ∧ Φm Z = Φ (-h) Z ∧ Φp Z = Φ h Z := by
    intro Z hZ
    obtain ⟨w, hw0, hw⟩ := exists_global_flow hs0 hlam hZ
    have hwI : IsCFSolutionIcc F (-h) h Z w :=
      ⟨hw0, fun t _ => (hw t).1, fun t _ => (hw t).2.hasDerivWithinAt⟩
    have hm := exactFlowAt_eq hs0 hh hw0 hw (show -h ∈ Icc (-h) h from ⟨le_rfl, by linarith⟩)
    have hp := exactFlowAt_eq hs0 hh hw0 hw (show h ∈ Icc (-h) h from ⟨by linarith, le_rfl⟩)
    refine ⟨w, hw0, hw, hm, hp, ?_, ?_⟩
    · rw [show Φm Z = _ from hm, hΦeq Z w hwI (-h) ⟨le_rfl, by linarith⟩]
    · rw [show Φp Z = _ from hp, hΦeq Z w hwI h ⟨by linarith, le_rfl⟩]
  have hAEm : AEMeasurable Φm μ :=
    (hΦm (-h)).aemeasurable.congr (hμ.mono fun Z hZ => (hbr Z hZ.1).choose_spec.2.2.2.2.1.symm)
  have hAEp : AEMeasurable Φp μ :=
    (hΦm h).aemeasurable.congr (hμ.mono fun Z hZ => (hbr Z hZ.1).choose_spec.2.2.2.2.2.symm)
  -- a.e. collision-free under P
  have hU : MeasurableSet {Z : Config d N | NoCollision Z} := (isOpen_noCollision d N).measurableSet
  have hPU : ∀ᵐ Z ∂P, Z ∈ {Z : Config d N | NoCollision Z} := by
    refine eqTwoLaw_ae_mem (srcS d) μ hAEm hAEp hU (fun Z σ => noCollision_comp_perm σ) ?_ ?_
    · filter_upwards [hμ] with Z hZ
      obtain ⟨w, -, hw, hm, -⟩ := hbr Z hZ.1
      show NoCollision (Φm Z)
      rw [hm]; exact (hw _).1
    · filter_upwards [hμ] with Z hZ
      obtain ⟨w, -, hw, -, hp, -⟩ := hbr Z hZ.1
      show NoCollision (fun l => ((srcS d (Φp Z l).1), srcS d (Φp Z l).2))
      rw [hp]; exact noCollision_linIso (srcS d) (hw _).1
  refine ⟨hPU.mono fun Z hZ => survivesUniquelyOn_lam hs0 hlam hZ, ?_, fun i => ?_⟩
  · have h1 := (continuousOn_particlePath_lam (d := d) (N := N) hs0 hlam).aemeasurable (μ := P) hU
    rwa [Measure.restrict_eq_self_of_ae_mem hPU] at h1
  · have hΨ : ∀ (Z : Config d N) (σ : Equiv.Perm (Fin N)),
        particlePath F 1 (Z ∘ σ) timeOne = particlePath F 1 Z timeOne ∘ σ := fun Z σ =>
      particlePath_comp_perm (pairField_equivariant (lam / N) (rieszForce s)) 1 Z σ timeOne
    have hb : 0 ≤ 1 / 2 + (L : ℝ) * h * (Real.sqrt (2 * N * G) / N) := by positivity
    refine integral_eqTwoLaw_le hN (srcS d) μ hAEm hAEp (fun Z => particlePath F 1 Z timeOne) hΨ
      (fun x => (hφb x).1) hb ?_ i
    filter_upwards [hμ] with Z hZ
    obtain ⟨w, hw0, hw, hm, hp, -⟩ := hbr Z hZ.1
    have ex : particlePath F 1 (Φm Z) timeOne = w (1 + -h) := by
      rw [hm]; exact particlePath_shift hs0 hw (-h) timeOne
    have ey : particlePath F 1 (fun l => ((srcS d (Φp Z l).1), srcS d (Φp Z l).2)) timeOne =
        fun l => (srcS d (w (1 + h) l).1, srcS d (w (1 + h) l).2) := by
      rw [hp]; exact particlePath_linIso_shift (srcS d) hs0 hw h timeOne
    simp only [ex, ey]
    refine (eqTime_pointwise hN (srcS d) hφS hL (fun j => (w (1 + -h) j).1)
      (fun j => (w (1 + h) j).1)).trans ?_
    have hdisp := sum_disp_le hs hlam hw (a := 1 + -h) (b := 1 + h) (by linarith)
    rw [hw0] at hdisp
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hsq : Real.sqrt (2 * N * groupEnergy s (lam / N) Z) ≤ Real.sqrt (2 * N * G) :=
      Real.sqrt_le_sqrt (by nlinarith [hZ.2])
    have hsum : (N : ℝ)⁻¹ * ∑ j, ‖(w (1 + h) j).1 - (w (1 + -h) j).1‖ ≤
        (N : ℝ)⁻¹ * (2 * h * Real.sqrt (2 * N * G)) := by
      refine mul_le_mul_of_nonneg_left (hdisp.trans ?_) (inv_nonneg.2 hNr.le)
      have : (1 + h) - (1 + -h) = 2 * h := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hsq (by linarith)
    have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
    calc 1 / 2 + (L : ℝ) / 2 * ((N : ℝ)⁻¹ * ∑ j, ‖(w (1 + h) j).1 - (w (1 + -h) j).1‖)
        ≤ 1 / 2 + (L : ℝ) / 2 * ((N : ℝ)⁻¹ * (2 * h * Real.sqrt (2 * N * G))) := by
          gcongr
      _ = 1 / 2 + (L : ℝ) * h * (Real.sqrt (2 * N * G) / N) := by
          field_simp

end KineticRiesz.Impl.LaneG.Failure
