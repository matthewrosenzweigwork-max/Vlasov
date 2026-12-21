module

public import KineticRiesz.Impl.LaneG.FailFlowCut
public import KineticRiesz.LaneG.FailureTimeFlow
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# th:failure (iv), node Fiv5b-1b: the local smooth flow through a collision-free trajectory

Source: sec:logpair, l.6540-6545 (first and second parameter derivatives of the exact motion; their existence is
taken for granted in the source). Plan: Workers/F/FIV5B_PLAN.txt, route (R1).

* `exists_localFlow` (generic): `F` is `C^∞` on an open `U`, and `w` solves `ẇ = F(w)` in `U` on `[-T,T]`. Then a
  compactly supported cutoff `G` of `F` (equal to `F` on an open `V ⊆ U` around the trajectory) has a global flow
  `Y` (A's `flow_smooth`): every `Y t` is `C^∞`, with joint continuity and the first and second variational
  identities. `Y t Z₀ = w t` on `[-T,T]`, and for `z` near `Z₀` the path `Y · z` stays in `V` on `[-T,T]` and
  solves `ẏ = F(y)` there.
* `fderiv_eq_of_eqOn`, `iteratedFDeriv_eq_of_eqOn`: on the open `V` the derivatives of `G` are those of `F`.
* `exactFlowAt_eq_of_icc`: on `[-h,h]`, `exactFlowAt (odeField s lam)` is any collision-free solution on `[-h,h]`
  (the proof pattern of G's staged `exactFlowAt_eq`, with an `IsCFSolutionIcc` input instead of a global flow).
* `exists_localFlow_ode`: the instance for the `N`-body field near a collision-free `Z₀`, with
  `exactFlowAt (odeField s lam) (-h) h t z = Y t z` for `z` near `Z₀`, `0 ≤ h ≤ T`, `t ∈ [-h,h]`.

Reuse (provenance): A's staged `LocalFlow.flow_smooth`, `IsJC.continuous`, `IsSmoothBddField.exists_bounds`,
`HasDerivBounds.lipschitz`; G's staged `exists_global_flow`, `isCFSolution_of_Icc`, `isCFSolution_eqOn_lam`,
`exactFlowAt_spec`, `velRev_velRev`. UNCONDITIONAL. Author F.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open Set Filter Topology KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.Failure

section Generic

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

omit [FiniteDimensional ℝ B] in
theorem fderiv_eq_of_eqOn {G F : B → B} {V : Set B} (hV : IsOpen V) (hGF : EqOn G F V) {x : B}
    (hx : x ∈ V) : fderiv ℝ G x = fderiv ℝ F x :=
  Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hV.mem_nhds hx) hGF)

omit [FiniteDimensional ℝ B] in
theorem iteratedFDeriv_eq_of_eqOn {G F : B → B} {V : Set B} (hV : IsOpen V) (hGF : EqOn G F V)
    (j : ℕ) {x : B} (hx : x ∈ V) : iteratedFDeriv ℝ j G x = iteratedFDeriv ℝ j F x :=
  (Filter.eventuallyEq_of_mem (hV.mem_nhds hx) hGF).iteratedFDeriv ℝ j |>.eq_of_nhds

/-- Time derivative of a path given by the flow integral identity with a continuous integrand. -/
theorem hasDerivAt_of_integral_eq {G : B → B} (hG : Continuous G) {y : ℝ → B} (hy : Continuous y)
    {z : B} (heq : ∀ t, y t = z + ∫ u in (0 : ℝ)..t, G (y u)) (t : ℝ) :
    HasDerivAt y (G (y t)) t := by
  have hc : Continuous fun u => G (y u) := hG.comp hy
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add z
  have hfun : y = fun t => z + ∫ u in (0 : ℝ)..t, G (y u) := funext heq
  rw [hfun]
  simpa only [← heq] using hd

/-- **Local smooth flow** through a solution of a field that is `C^∞` on an open set. -/
theorem exists_localFlow {F : B → B} {U : Set B} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F U) {T : ℝ} (hT : 0 < T) {Z₀ : B} {w : ℝ → B}
    (hw0 : w 0 = Z₀) (hw : ∀ t ∈ Icc (-T) T, w t ∈ U ∧ HasDerivAt w (F (w t)) t) :
    ∃ G : B → B, ∃ V : Set B, IsOpen V ∧ V ⊆ U ∧ EqOn G F V ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧
      ∃ Y : ℝ → B → B,
        (∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, G (Y u z)) ∧
        (∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t)) ∧
        (∀ j : ℕ, Continuous (fun p : ℝ × B => iteratedFDeriv ℝ j (Y p.1) p.2)) ∧
        (∀ t z, fderiv ℝ (Y t) z = ContinuousLinearMap.id ℝ B +
          ∫ u in (0 : ℝ)..t, (fderiv ℝ G (Y u z)).comp (fderiv ℝ (Y u) z)) ∧
        (∀ t z k, fderiv ℝ (fderiv ℝ (Y t)) z k =
          ∫ u in (0 : ℝ)..t, ((fderiv ℝ G (Y u z)).comp (fderiv ℝ (fderiv ℝ (Y u)) z k) +
            (fderiv ℝ (fderiv ℝ G) (Y u z) (fderiv ℝ (Y u) z k)).comp (fderiv ℝ (Y u) z))) ∧
        (∀ t ∈ Icc (-T) T, Y t Z₀ = w t) ∧
        ∃ O ∈ 𝓝 Z₀, ∀ z ∈ O, ∀ t ∈ Icc (-T) T,
          Y t z ∈ V ∧ HasDerivAt (fun u => Y u z) (F (Y t z)) t := by
  -- the compact trajectory and the cutoff
  have hwc : ContinuousOn w (Icc (-T) T) := fun t ht => (hw t ht).2.continuousAt.continuousWithinAt
  have hK : IsCompact (w '' Icc (-T) T) := isCompact_Icc.image_of_continuousOn hwc
  have hKU : w '' Icc (-T) T ⊆ U := by rintro _ ⟨t, ht, rfl⟩; exact (hw t ht).1
  obtain ⟨G, hGb, -, V, hV, hKV, hVU, hGF⟩ := exists_cutField hU hF hK hKU
  have hGs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G := hGb.1 0
  obtain ⟨Y, _Yi, hYeq, -, -, hYs, hYj, -, hvar1, hvar2, -⟩ := LaneA.LocalFlow.flow_smooth hGb
  have hJC : LaneA.LocalFlow.IsJC Y := ⟨fun t => (hYs t).1, hYj⟩
  have hYc : Continuous (fun p : ℝ × B => Y p.1 p.2) := hJC.continuous
  have hYt : ∀ z, Continuous fun t => Y t z := fun z => hYc.comp (continuous_id.prodMk continuous_const)
  have hYd : ∀ z t, HasDerivAt (fun u => Y u z) (G (Y t z)) t := fun z t =>
    hasDerivAt_of_integral_eq hGs.continuous (hYt z) (hYeq · z) t
  -- `Y · Z₀ = w` on `[-T,T]` (uniqueness for the globally Lipschitz `G`)
  obtain ⟨Cs, hCs⟩ := hGb.exists_bounds
  have hLip : LipschitzWith (Real.toNNReal (Cs 1)) G := by
    refine LipschitzWith.of_dist_le' fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact hCs.lipschitz (fun _ => hGs.differentiable (by simp)) 0 x y
  have hYw : ∀ t ∈ Icc (-T) T, Y t Z₀ = w t := by
    have hmem : (0 : ℝ) ∈ Ioo (-T) T := ⟨by linarith, hT⟩
    have := ODE_solution_unique_of_mem_Icc (v := fun _ => G) (s := fun _ => univ)
      (fun _ _ => hLip.lipschitzOnWith) hmem (hYt Z₀).continuousOn
      (fun t _ => hYd Z₀ t) (fun _ _ => trivial) hwc
      (fun t ht => by
        have h := hw t (Ioo_subset_Icc_self ht)
        rw [hGF (hKV ⟨t, Ioo_subset_Icc_self ht, rfl⟩)]
        exact h.2)
      (fun _ _ => trivial) (by rw [hw0, hYeq 0 Z₀, intervalIntegral.integral_same, add_zero])
    exact fun t ht => this ht
  -- the tube: `Y t z ∈ V` for `z` near `Z₀`, `t ∈ [-T,T]`
  have htube : ∀ᶠ z in 𝓝 Z₀, ∀ t ∈ Icc (-T) T, Y t z ∈ V := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hcont : ContinuousAt (fun q : B × ℝ => Y q.2 q.1) (Z₀, t) :=
      (hYc.comp continuous_swap).continuousAt
    have hmemV : Y t Z₀ ∈ V := by rw [hYw t ht]; exact hKV ⟨t, ht, rfl⟩
    exact hcont.preimage_mem_nhds (hV.mem_nhds hmemV)
  refine ⟨G, V, hV, hVU, hGF, hGs, Y, hYeq, fun t => (hYs t).1, hYj, hvar1, hvar2, hYw,
    {z | ∀ t ∈ Icc (-T) T, Y t z ∈ V}, htube, fun z hz t ht => ⟨hz t ht, ?_⟩⟩
  rw [← hGF (hz t ht)]
  exact hYd z t

end Generic

section Ode

variable {d N : ℕ}

/-- On `[-h,h]`, `exactFlowAt` of the `N`-body field is any collision-free solution on `[-h,h]` through `Z`.
(Proof pattern of G's staged `exactFlowAt_eq`.) -/
theorem exactFlowAt_eq_of_icc {s lam h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) {Z : Config d N}
    {w : ℝ → Config d N} (hwI : IsCFSolutionIcc (odeField s lam) (-h) h Z w) {t : ℝ}
    (ht : t ∈ Icc (-h) h) :
    exactFlowAt (odeField s lam) (-h) h t Z = w t := by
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

/-- **Local smooth flow of the `N`-body motion** near a collision-free configuration, identified with
`exactFlowAt` on every window `[-h,h]`, `h ≤ T`. -/
theorem exists_localFlow_ode {s lam : ℝ} (hs : 0 ≤ s) (hlam : 0 < lam) {T : ℝ} (hT : 0 < T)
    {Z₀ : Config d N} (hZ₀ : NoCollision Z₀) :
    ∃ G : Config d N → Config d N, ∃ V : Set (Config d N), IsOpen V ∧ V ⊆ {Z | NoCollision Z} ∧
      EqOn G (odeField s lam) V ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧
      ∃ Y : ℝ → Config d N → Config d N,
        (∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, G (Y u z)) ∧
        (∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t)) ∧
        (∀ j : ℕ, Continuous (fun p : ℝ × Config d N => iteratedFDeriv ℝ j (Y p.1) p.2)) ∧
        (∀ t z, fderiv ℝ (Y t) z = ContinuousLinearMap.id ℝ (Config d N) +
          ∫ u in (0 : ℝ)..t, (fderiv ℝ G (Y u z)).comp (fderiv ℝ (Y u) z)) ∧
        (∀ t z k, fderiv ℝ (fderiv ℝ (Y t)) z k =
          ∫ u in (0 : ℝ)..t, ((fderiv ℝ G (Y u z)).comp (fderiv ℝ (fderiv ℝ (Y u)) z k) +
            (fderiv ℝ (fderiv ℝ G) (Y u z) (fderiv ℝ (Y u) z k)).comp (fderiv ℝ (Y u) z))) ∧
        ∃ O ∈ 𝓝 Z₀, ∀ z ∈ O,
          (∀ t ∈ Icc (-T) T, Y t z ∈ V ∧ HasDerivAt (fun u => Y u z) (odeField s lam (Y t z)) t) ∧
          ∀ h : ℝ, 0 ≤ h → h ≤ T → ∀ t ∈ Icc (-h) h,
            exactFlowAt (odeField s lam) (-h) h t z = Y t z := by
  obtain ⟨w, hw0, hw⟩ := exists_global_flow hs hlam hZ₀
  obtain ⟨G, V, hV, hVU, hGF, hGs, Y, hYeq, hYs, hYj, hv1, hv2, -, O, hO, hYO⟩ :=
    exists_localFlow (isOpen_noCollision d N) (contDiffOn_odeField_top s lam) hT hw0
      (fun t _ => ⟨(hw t).1, (hw t).2⟩)
  refine ⟨G, V, hV, hVU, hGF, hGs, Y, hYeq, hYs, hYj, hv1, hv2, O, hO, fun z hz => ⟨hYO z hz, ?_⟩⟩
  intro h hh hhT t ht
  have hsub : Icc (-h) h ⊆ Icc (-T) T := Icc_subset_Icc (by linarith) hhT
  refine exactFlowAt_eq_of_icc hs hh ⟨?_, fun u hu => hVU (hYO z hz u (hsub hu)).1,
    fun u hu => (hYO z hz u (hsub hu)).2.hasDerivWithinAt⟩ ht
  rw [hYeq 0 z, intervalIntegral.integral_same, add_zero]

end Ode

end KineticRiesz.Impl.LaneG.FailEnt
