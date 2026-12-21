module

public import KineticRiesz.LaneG.FailureScale
public import KineticRiesz.LaneG.Sec5Symmetry
public import KineticRiesz.Frozen.Shared.particlePath
public import KineticRiesz.Frozen.LaneG.ExpectFirstAtOne
public import KineticRiesz.Frozen.LaneG.TimeOne

/-!
# th:failure, node F17b-1: dynamics under eq:scale at `T = 1` (l.5805-5817)

`D = scaleMap a a` with `λ a^{s+2} = 1`. It maps the coupling-`λ` dynamics on `[0,1]` to the
coupling-one dynamics:
* unique survival is preserved, and the particle path is mapped by `D` (`survivesUniquelyOn_scale`);
* a.e. survival, a.e.-measurability of the time-one map, and the first-particle expectation of a
  position test `φ` all transfer to `D_♯P`. The test seen by `P` is `φ(a ·)`, which is again
  admissible for I5-T (`admissible_comp_smul`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter KineticRiesz.LaneG KineticRiesz.LaneG.Scaling

variable {d N : ℕ}

theorem particlePath_eq_of_survives {F : Config d N → Config d N} {T : ℝ} {Z : Config d N}
    (h : SurvivesUniquelyOn F T Z) {z : ℝ → Config d N} (hz : IsCFSolution F T Z z)
    (t : Icc (0 : ℝ) T) : particlePath F T Z t = z t := by
  have hp : particlePath F T Z = fun t : Icc (0 : ℝ) T => Classical.choose h t := by
    simp only [particlePath, h, ↓reduceDIte]
  rw [hp]
  exact (Classical.choose_spec h).2 z hz t.2

theorem scaleMap_scaleMap_inv' {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (W : Config d N) :
    scaleMap a b (scaleMap a⁻¹ b⁻¹ W) = W := by
  simpa using scaleMap_scaleMap_inv (inv_ne_zero ha) (inv_ne_zero hb) W

theorem isCFSolution_scale1 {s lam a : ℝ} (ha : 0 < a) (hrel : lam * 1 ^ 2 * a ^ (s + 2) = 1)
    {Z : Config d N} {z : ℝ → Config d N} (h : IsCFSolution (odeField s lam) 1 Z z) :
    IsCFSolution (odeField s 1) 1 (scaleMap a a Z) (fun t => scaleMap a a (z t)) := by
  simpa only [mul_one, one_mul] using isCFSolution_scale one_pos ha hrel h

/-- The inverse direction of eq:scale at `T = 1`. -/
theorem isCFSolution_unscale1 {s lam a : ℝ} (ha : 0 < a) (hrel : lam * 1 ^ 2 * a ^ (s + 2) = 1)
    {Z : Config d N} {z : ℝ → Config d N} (h : IsCFSolution (odeField s 1) 1 (scaleMap a a Z) z) :
    IsCFSolution (odeField s lam) 1 Z (fun t => scaleMap a⁻¹ a⁻¹ (z t)) := by
  obtain ⟨h0, hnc, hd⟩ := h
  refine ⟨by simp only [h0]; exact scaleMap_scaleMap_inv ha.ne' ha.ne' Z, ?_, ?_⟩
  · intro t ht i j hij heq
    exact hnc t ht i j hij (smul_right_injective _ (inv_ne_zero ha.ne') heq)
  · intro t ht
    have hc := (scaleCLM d N a⁻¹ a⁻¹).hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)
    show HasDerivWithinAt ((scaleCLM d N a⁻¹ a⁻¹) ∘ z) _ _ _
    convert hc using 1
    have hW := scaleMap_scaleMap_inv' ha.ne' ha.ne' (z t)
    have hF := odeField_scale (T := 1) ha hrel (scaleMap a⁻¹ a⁻¹ (z t))
    rw [mul_one, hW, one_smul] at hF
    show odeField s lam (scaleMap a⁻¹ a⁻¹ (z t)) = scaleCLM d N a⁻¹ a⁻¹ (odeField s 1 (z t))
    rw [scaleCLM_apply, hF, scaleMap_scaleMap_inv ha.ne' ha.ne']

/-- eq:scale on unique survival and on the particle path (`T = 1`). -/
theorem survivesUniquelyOn_scale {s lam a : ℝ} (ha : 0 < a) (hrel : lam * 1 ^ 2 * a ^ (s + 2) = 1)
    {Z : Config d N} (h : SurvivesUniquelyOn (odeField s lam) 1 Z) :
    SurvivesUniquelyOn (odeField s 1) 1 (scaleMap a a Z) ∧
      ∀ t : Icc (0 : ℝ) 1, particlePath (odeField s 1) 1 (scaleMap a a Z) t =
        scaleMap a a (particlePath (odeField s lam) 1 Z t) := by
  obtain ⟨z, hz, huniq⟩ := h
  have hz1 := isCFSolution_scale1 ha hrel hz
  have h1 : SurvivesUniquelyOn (odeField s 1) 1 (scaleMap a a Z) := by
    refine ⟨_, hz1, fun z' hz' t ht => ?_⟩
    have hb := huniq _ (isCFSolution_unscale1 ha hrel hz') ht
    show scaleMap a a (z t) = z' t
    rw [show z t = scaleMap a⁻¹ a⁻¹ (z' t) from hb, scaleMap_scaleMap_inv' ha.ne' ha.ne']
  refine ⟨h1, fun t => ?_⟩
  rw [particlePath_eq_of_survives h1 hz1 t, particlePath_eq_of_survives ⟨z, hz, huniq⟩ hz t]

/-- The scaled test `φ(a ·)` satisfies the hypotheses of I5-T when `φ` does. -/
theorem admissible_comp_smul {φ : Pos d → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hφd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφs : HasCompactSupport φ)
    (hφb : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (hφS : ∀ x, φ x + φ (srcS d x) ≤ 1) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => φ (a • x)) ∧
      HasCompactSupport (fun x => φ (a • x)) ∧ (∀ x, 0 ≤ φ (a • x) ∧ φ (a • x) ≤ 1) ∧
      ∀ x, φ (a • x) + φ (a • srcS d x) ≤ 1 := by
  refine ⟨hφd.comp (contDiff_const_smul a), hφs.comp_smul ha, fun x => hφb _, fun x => ?_⟩
  rw [← map_smul]; exact hφS _

variable {M : ℕ}

/-- Transfer of a.e. unique survival, a.e.-measurability of the time-one map, and the first-particle
expectation from coupling `λ` under `P` to coupling one under `D_♯P` (`T = 1`). -/
theorem scale_transfer {s lam a : ℝ} (ha : 0 < a) (hrel : lam * 1 ^ 2 * a ^ (s + 2) = 1)
    {P : Measure (Config d (M + 1))}
    (hsurv : ∀ᵐ Z ∂P, SurvivesUniquelyOn (odeField s lam) 1 Z)
    (hmeas : AEMeasurable (fun Z => particlePath (odeField s lam) 1 Z timeOne) P)
    (φ : Pos d → ℝ) :
    (∀ᵐ Z ∂(P.map (scaleMap a a)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      AEMeasurable (fun Z => particlePath (odeField s 1) 1 Z timeOne) (P.map (scaleMap a a)) ∧
      expectFirstAtOne s φ (P.map (scaleMap a a)) =
        ∫ Z, φ (a • ((particlePath (odeField s lam) 1 Z timeOne) 0).1) ∂P := by
  let De : Config d (M + 1) ≃ᵐ Config d (M + 1) := (configScale d (M + 1) ha.ne' ha.ne').toHomeomorph.toMeasurableEquiv
  have hDe : (De : Config d (M + 1) → Config d (M + 1)) = scaleMap a a := rfl
  have hemb : MeasurableEmbedding (scaleMap (d := d) (N := M + 1) a a) := by
    rw [← hDe]; exact De.measurableEmbedding
  have hpath : ∀ᵐ Z ∂P, particlePath (odeField s 1) 1 (scaleMap a a Z) timeOne =
      scaleMap a a (particlePath (odeField s lam) 1 Z timeOne) :=
    hsurv.mono fun Z hZ => (survivesUniquelyOn_scale ha hrel hZ).2 timeOne
  refine ⟨?_, ?_, ?_⟩
  · rw [hemb.ae_map_iff]
    exact hsurv.mono fun Z hZ => (survivesUniquelyOn_scale ha hrel hZ).1
  · rw [← hDe, aemeasurable_map_equiv_iff, hDe]
    exact ((measurable_scaleMap a a).comp_aemeasurable hmeas).congr
      (hpath.mono fun Z hZ => hZ.symm)
  · unfold expectFirstAtOne
    rw [hemb.integral_map]
    refine integral_congr_ae (hpath.mono fun Z hZ => ?_)
    simp only [hZ, scaleMap]

end KineticRiesz.Impl.LaneG.Failure
