module

public import KineticRiesz.LaneG.FailureFlow
public import KineticRiesz.LaneG.FailureLiouville
public import KineticRiesz.LaneG.FailureLawGen
public import KineticRiesz.LaneG.FailureScaleDyn
public import KineticRiesz.Impl.LaneE.CriterionSurv

/-!
# th:failure, sub-chain (v), node Fv4a: the global flow at coupling `λ` and the two branches of eq:two

Source l.5777-5806: the data `Z(-h)` and `S Z(h)` of eq:two are followed for time one; by uniqueness
and the symmetry `S` of the equations of motion, the trajectories are `t ↦ x(t - h)` and
`t ↦ S x(t + h)` for the exact motion `x` through the central configuration.

* `exists_global_flow`: from every collision-free configuration the motion with coupling `λ > 0`
  exists for all times (repulsive interaction, `s ≥ 0`; the a priori bounds of F1).
* `isCFSolution_eqOn_lam`: forward uniqueness (E's `isCFSolution_eqOn` with the Riesz kernel bounds).
* `particlePath_shift`, `particlePath_linIso_shift`: the time-one map at the two branch data.
* `exactFlowAt_eq`: the branch maps of `failLawGen` are the global flow at `∓h`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open Set Filter Topology KineticRiesz.LaneG KineticRiesz.Impl.LaneE.Criterion

variable {d N : ℕ}

/-- The motion with coupling `λ > 0` from a collision-free configuration exists globally. -/
theorem exists_global_flow {s lam : ℝ} (hs : 0 ≤ s) (hlam : 0 < lam) {Z₀ : Config d N}
    (hZ : NoCollision Z₀) :
    ∃ w : ℝ → Config d N, w 0 = Z₀ ∧
      ∀ t, NoCollision (w t) ∧ HasDerivAt w (odeField s lam (w t)) t := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨fun _ => Z₀, rfl, fun t => ⟨hZ, ?_⟩⟩
    rw [Subsingleton.elim (odeField s lam Z₀) 0]
    exact hasDerivAt_const _ _
  have hc : (0 : ℝ) < lam / (N : ℝ) := by positivity
  obtain ⟨w, hw0, hw⟩ := KineticRiesz.ODECont.exists_global_of_apriori (isOpen_noCollision d N)
    (contDiffOn_pairField_riesz (lam / (N : ℝ)) s) (x₀ := Z₀) hZ (fun T _ => by
      obtain ⟨K, hK, hKU, hb⟩ := apriori_unif hs hc (groupEnergy s (lam / (N : ℝ)) Z₀)
        ‖posPart Z₀‖ T
      exact ⟨K, hK, hKU, fun γ a b h1 h2 h3 h4 h5 hsol =>
        hb γ a b h1 h2 h3 h4 (by rw [h5]) (by rw [h5]) hsol⟩)
  exact ⟨w, hw0, fun t => hw t⟩

/-- Forward uniqueness of collision-free solutions with coupling `λ`. -/
theorem isCFSolution_eqOn_lam {s lam T : ℝ} (hs : 0 ≤ s) {Z₀ : Config d N}
    {z z' : ℝ → Config d N} (hz : IsCFSolution (odeField s lam) T Z₀ z)
    (hz' : IsCFSolution (odeField s lam) T Z₀ z') : EqOn z z' (Icc 0 T) := by
  obtain ⟨CK, -, hKb⟩ := kernelBounds_rieszForce (d := d) hs
  exact isCFSolution_eqOn (lam / N) (contDiffOn_rieszForce s) hKb hs hz hz'

/-- A global flow restarted at `t₀` is a collision-free solution on `[0,T]`. -/
theorem isCFSolution_shift {F : Config d N → Config d N} {w : ℝ → Config d N}
    (hw : ∀ t, NoCollision (w t) ∧ HasDerivAt w (F (w t)) t) (t₀ T : ℝ) :
    IsCFSolution F T (w t₀) (fun t => w (t + t₀)) := by
  refine ⟨by simp, fun t _ => (hw _).1, fun t _ => ?_⟩
  have h := (hw (t + t₀)).2.scomp t ((hasDerivAt_id t).add_const t₀)
  simp only [id, one_smul] at h
  exact h.hasDerivWithinAt

/-- The time-one map at `w t₀` is the global flow at `1 + t₀`. -/
theorem particlePath_shift {s lam : ℝ} (hs : 0 ≤ s) {w : ℝ → Config d N}
    (hw : ∀ t, NoCollision (w t) ∧ HasDerivAt w (odeField s lam (w t)) t) (t₀ : ℝ)
    (t : Icc (0 : ℝ) 1) :
    particlePath (odeField s lam) 1 (w t₀) t = w (t + t₀) := by
  have hsol := isCFSolution_shift hw t₀ 1
  have hsurv : SurvivesUniquelyOn (odeField s lam) 1 (w t₀) :=
    ⟨_, hsol, fun z' hz' => isCFSolution_eqOn_lam hs hsol hz'⟩
  exact particlePath_eq_of_survives hsurv hsol t

/-- The phase map of a linear isometry, acting on every particle. -/
theorem rieszForce_linIso (S : Pos d ≃ₗᵢ[ℝ] Pos d) (s : ℝ) (x : Pos d) :
    rieszForce s (S x) = S (rieszForce s x) := by
  rw [rieszForce, rieszForce, LinearIsometryEquiv.norm_map, map_smul]

theorem odeField_linIso (S : Pos d ≃ₗᵢ[ℝ] Pos d) (s lam : ℝ) (Z : Config d N) :
    odeField s lam (fun i => (S (Z i).1, S (Z i).2)) =
      fun i => (S (odeField s lam Z i).1, S (odeField s lam Z i).2) := by
  funext i
  simp only [odeField, pairField]
  refine Prod.ext rfl ?_
  simp only [← map_sub, rieszForce_linIso, map_sum, map_smul]

theorem noCollision_linIso (S : Pos d ≃ₗᵢ[ℝ] Pos d) {Z : Config d N} (hZ : NoCollision Z) :
    NoCollision (fun i => (S (Z i).1, S (Z i).2)) := fun i j hij h =>
  hZ i j hij (S.injective h)

/-- The phase map of `S` as a continuous linear map on configurations. -/
@[expose] def linIsoCLM (S : Pos d ≃ₗᵢ[ℝ] Pos d) : Config d N →L[ℝ] Config d N :=
  ContinuousLinearMap.pi fun i =>
    ((S.toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ (Pos d) (Pos d))).prod
      (S.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)))).comp (ContinuousLinearMap.proj i)

theorem linIsoCLM_apply (S : Pos d ≃ₗᵢ[ℝ] Pos d) (Z : Config d N) :
    linIsoCLM S Z = fun i => (S (Z i).1, S (Z i).2) := rfl

/-- The `S`-image of a global flow is a global flow. -/
theorem linIso_flow (S : Pos d ≃ₗᵢ[ℝ] Pos d) {s lam : ℝ} {w : ℝ → Config d N}
    (hw : ∀ t, NoCollision (w t) ∧ HasDerivAt w (odeField s lam (w t)) t) (t : ℝ) :
    NoCollision (fun i => (S (w t i).1, S (w t i).2)) ∧
      HasDerivAt (fun u i => (S (w u i).1, S (w u i).2))
        (odeField s lam (fun i => (S (w t i).1, S (w t i).2))) t := by
  refine ⟨noCollision_linIso S (hw t).1, ?_⟩
  have h := (linIsoCLM (N := N) S).hasFDerivAt.comp_hasDerivAt t (hw t).2
  rw [odeField_linIso]
  exact h

/-- The time-one map at `S w(t₀)` is `S` of the global flow at `1 + t₀`. -/
theorem particlePath_linIso_shift (S : Pos d ≃ₗᵢ[ℝ] Pos d) {s lam : ℝ} (hs : 0 ≤ s)
    {w : ℝ → Config d N}
    (hw : ∀ t, NoCollision (w t) ∧ HasDerivAt w (odeField s lam (w t)) t) (t₀ : ℝ)
    (t : Icc (0 : ℝ) 1) :
    particlePath (odeField s lam) 1 (fun i => (S (w t₀ i).1, S (w t₀ i).2)) t =
      fun i => (S (w (t + t₀) i).1, S (w (t + t₀) i).2) :=
  particlePath_shift (w := fun u i => (S (w u i).1, S (w u i).2)) hs (linIso_flow S hw) t₀ t

/-- The branch maps of `failLawGen`: on `[-h,h]`, `exactFlowAt` is the global flow. -/
theorem exactFlowAt_eq {s lam h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) {Z : Config d N}
    {w : ℝ → Config d N} (hw0 : w 0 = Z)
    (hw : ∀ t, NoCollision (w t) ∧ HasDerivAt w (odeField s lam (w t)) t) {t : ℝ}
    (ht : t ∈ Icc (-h) h) :
    exactFlowAt (odeField s lam) (-h) h t Z = w t := by
  have hwI : IsCFSolutionIcc (odeField s lam) (-h) h Z w :=
    ⟨hw0, fun t _ => (hw t).1, fun t _ => (hw t).2.hasDerivWithinAt⟩
  have hex : ∃ x, IsCFSolutionIcc (odeField s lam) (-h) h Z x := ⟨w, hwI⟩
  have hx := exactFlowAt_spec hex
  set x := fun t => exactFlowAt (odeField s lam) (-h) h t Z with hxdef
  show x t = w t
  have Hx := isCFSolution_of_Icc (lam / N) (rieszForce s) hh hx
  have Hw := isCFSolution_of_Icc (lam / N) (rieszForce s) hh hwI
  rcases le_total 0 t with h0 | h0
  · exact isCFSolution_eqOn_lam hs Hx.1 Hw.1 ⟨h0, ht.2⟩
  · have := isCFSolution_eqOn_lam hs Hx.2 Hw.2 (show -t ∈ Icc 0 h from ⟨by linarith, by linarith [ht.1]⟩)
    simp only [neg_neg] at this
    have h2 := congrArg velRev this
    rwa [velRev_velRev, velRev_velRev] at h2

end KineticRiesz.Impl.LaneG.Failure
