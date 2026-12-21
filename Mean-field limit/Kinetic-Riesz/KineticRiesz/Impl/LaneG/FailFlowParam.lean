module

public import KineticRiesz.Impl.LaneG.FailFlowLocal

/-!
# th:failure (iv), node Fiv5b-2: parameter derivatives of a smooth flow (generic part)

Source: sec:logpair, l.6540-6590 ("derivatives are in the variables eq:vars"; the source takes the existence
of first and second parameter derivatives of the exact and isolated motions, and their variational equations,
for granted). Plan: Workers/F/FIV5B_PLAN.txt, route (R1), file 5b-2.

For a flow `Y` of a `C^∞` field `G` with A's integral variational identities (the output of
`exists_localFlow` / `exists_localFlow_ode`) and a parameter map `Z : P → B`:

* `hasDerivAt_fderiv_flow`, `hasDerivAt_fderiv2_flow`: the first and second variations solve the variational
  equations in derivative form, `∂ₜ DYₜ = DG(Yₜ) DYₜ`, `∂ₜ D²Yₜ k = DG(Yₜ) D²Yₜ k + D²G(Yₜ)(DYₜ k) DYₜ`.
* `fderiv_comp_apply_param`, `fderiv_fderiv_comp_apply_param`: chain rules
  `∂_ξ (Φ ∘ Z) = DΦ(Z) DZ ξ`, `∂_η ∂_ξ (Φ ∘ Z) = D²Φ(Z)[DZ η, DZ ξ] + DΦ(Z) D²Z[η, ξ]`.
* `hasDerivAt_param_flow`, `hasDerivAt_param2_flow`: the parameter derivatives `∂_ξ x(t)`, `∂_η ∂_ξ x(t)` of
  `x(t; q) = Yₜ (Z q)` solve `∂ₜ ∂x = DG(x) ∂x` and `∂ₜ ∂²x = DG(x) ∂²x + D²G(x)[∂_η x, ∂_ξ x]`.
* `eqOn_Ioo_of_contDiffOn`: two solutions of `ẏ = F(y)` in an open set where `F` is `C¹`, agreeing at one time
  of an open interval, agree on it (used to identify the local flow of `intField` with the isolated motions).

UNCONDITIONAL. Reuse (provenance): A's staged `LocalFlow.IsJC`, `IsJC.continuous`, `isJC_fderiv`. Author F.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open Set Filter Topology KineticRiesz

section Generic

variable {B P : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Fundamental theorem of calculus for `t ↦ ∫₀ᵗ f` with a continuous integrand. -/
theorem hasDerivAt_integral_of_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, f u) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem two_le_top_nat : ((1 : WithTop ℕ∞) + 1) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.2 le_top

variable [FiniteDimensional ℝ B]

/-- The first variation of a smooth flow solves the variational equation. -/
theorem hasDerivAt_fderiv_flow {G : B → B} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    {Y : ℝ → B → B} (hYs : ∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t))
    (hYj : ∀ j : ℕ, Continuous (fun p : ℝ × B => iteratedFDeriv ℝ j (Y p.1) p.2))
    (hv1 : ∀ t z, fderiv ℝ (Y t) z = ContinuousLinearMap.id ℝ B +
      ∫ u in (0 : ℝ)..t, (fderiv ℝ G (Y u z)).comp (fderiv ℝ (Y u) z)) (z : B) (t : ℝ) :
    HasDerivAt (fun t => fderiv ℝ (Y t) z) ((fderiv ℝ G (Y t z)).comp (fderiv ℝ (Y t) z)) t := by
  have hJ : LaneA.LocalFlow.IsJC Y := ⟨hYs, hYj⟩
  have hYc : Continuous fun u => Y u z := hJ.continuous.comp (continuous_id.prodMk continuous_const)
  have hc1 : Continuous fun u => fderiv ℝ (Y u) z :=
    (LaneA.LocalFlow.isJC_fderiv hJ).continuous.comp (continuous_id.prodMk continuous_const)
  have hc0 : Continuous fun u => fderiv ℝ G (Y u z) :=
    (hG.continuous_fderiv (by simp)).comp hYc
  have hfun : (fun t => fderiv ℝ (Y t) z) = fun t => ContinuousLinearMap.id ℝ B +
      ∫ u in (0 : ℝ)..t, (fderiv ℝ G (Y u z)).comp (fderiv ℝ (Y u) z) := funext fun t => hv1 t z
  rw [hfun]
  exact (hasDerivAt_integral_of_continuous (hc0.clm_comp hc1) t).const_add _

/-- The second variation of a smooth flow solves the second variational equation. -/
theorem hasDerivAt_fderiv2_flow {G : B → B} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    {Y : ℝ → B → B} (hYs : ∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t))
    (hYj : ∀ j : ℕ, Continuous (fun p : ℝ × B => iteratedFDeriv ℝ j (Y p.1) p.2))
    (hv2 : ∀ t z k, fderiv ℝ (fderiv ℝ (Y t)) z k =
      ∫ u in (0 : ℝ)..t, ((fderiv ℝ G (Y u z)).comp (fderiv ℝ (fderiv ℝ (Y u)) z k) +
        (fderiv ℝ (fderiv ℝ G) (Y u z) (fderiv ℝ (Y u) z k)).comp (fderiv ℝ (Y u) z)))
    (z k : B) (t : ℝ) :
    HasDerivAt (fun t => fderiv ℝ (fderiv ℝ (Y t)) z k)
      ((fderiv ℝ G (Y t z)).comp (fderiv ℝ (fderiv ℝ (Y t)) z k) +
        (fderiv ℝ (fderiv ℝ G) (Y t z) (fderiv ℝ (Y t) z k)).comp (fderiv ℝ (Y t) z)) t := by
  have hJ : LaneA.LocalFlow.IsJC Y := ⟨hYs, hYj⟩
  have hJ1 := LaneA.LocalFlow.isJC_fderiv hJ
  have hJ2 := LaneA.LocalFlow.isJC_fderiv hJ1
  have hpath : Continuous fun u : ℝ => (u, z) := continuous_id.prodMk continuous_const
  have hYc : Continuous fun u => Y u z := hJ.continuous.comp hpath
  have hc1 : Continuous fun u => fderiv ℝ (Y u) z := hJ1.continuous.comp hpath
  have hc2 : Continuous fun u => fderiv ℝ (fderiv ℝ (Y u)) z k :=
    (hJ2.continuous.comp hpath).clm_apply continuous_const
  have hc0 : Continuous fun u => fderiv ℝ G (Y u z) :=
    (hG.continuous_fderiv (by simp)).comp hYc
  have hG1 : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right two_le_top_nat
  have hcG2 : Continuous fun u => fderiv ℝ (fderiv ℝ G) (Y u z) :=
    (hG1.continuous_fderiv one_ne_zero).comp hYc
  have hint : Continuous fun u => (fderiv ℝ G (Y u z)).comp (fderiv ℝ (fderiv ℝ (Y u)) z k) +
      (fderiv ℝ (fderiv ℝ G) (Y u z) (fderiv ℝ (Y u) z k)).comp (fderiv ℝ (Y u) z) :=
    (hc0.clm_comp hc2).add ((hcG2.clm_apply (hc1.clm_apply continuous_const)).clm_comp hc1)
  have hfun : (fun t => fderiv ℝ (fderiv ℝ (Y t)) z k) = fun t =>
      ∫ u in (0 : ℝ)..t, ((fderiv ℝ G (Y u z)).comp (fderiv ℝ (fderiv ℝ (Y u)) z k) +
        (fderiv ℝ (fderiv ℝ G) (Y u z) (fderiv ℝ (Y u) z k)).comp (fderiv ℝ (Y u) z)) :=
    funext fun t => hv2 t z k
  rw [hfun]
  exact hasDerivAt_integral_of_continuous hint t

omit [FiniteDimensional ℝ B] in
/-- First-order parameter chain rule. -/
theorem fderiv_comp_apply_param {Φ : B → B} (hΦ : Differentiable ℝ Φ) {Z : P → B} {q : P}
    (hZ : DifferentiableAt ℝ Z q) (ξ : P) :
    fderiv ℝ (fun q => Φ (Z q)) q ξ = fderiv ℝ Φ (Z q) (fderiv ℝ Z q ξ) := by
  rw [show (fun q => Φ (Z q)) = Φ ∘ Z from rfl, fderiv_comp q (hΦ _) hZ]
  rfl

omit [FiniteDimensional ℝ B] in
/-- Second-order parameter chain rule. -/
theorem fderiv_fderiv_comp_apply_param {Φ : B → B} (hΦ : ContDiff ℝ 2 Φ) {Z : P → B} {q : P}
    (hZ : ContDiffAt ℝ 2 Z q) (ξ η : P) :
    fderiv ℝ (fun q' => fderiv ℝ (fun q => Φ (Z q)) q' ξ) q η =
      fderiv ℝ (fderiv ℝ Φ) (Z q) (fderiv ℝ Z q η) (fderiv ℝ Z q ξ) +
        fderiv ℝ Φ (Z q) (fderiv ℝ (fderiv ℝ Z) q η ξ) := by
  have hΦd : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  have hΦ1 : ContDiff ℝ 1 (fderiv ℝ Φ) := hΦ.fderiv_right (by norm_num)
  have hev : ∀ᶠ q' in 𝓝 q, DifferentiableAt ℝ Z q' :=
    (hZ.eventually (by simp)).mono fun q' h => h.differentiableAt (by norm_num)
  have hloc : (fun q' => fderiv ℝ (fun q => Φ (Z q)) q' ξ) =ᶠ[𝓝 q]
      fun q' => fderiv ℝ Φ (Z q') (fderiv ℝ Z q' ξ) :=
    hev.mono fun q' h => fderiv_comp_apply_param hΦd h ξ
  rw [hloc.fderiv_eq]
  have hZd : DifferentiableAt ℝ Z q := hZ.differentiableAt (by norm_num)
  have hA : HasFDerivAt (fun q' => fderiv ℝ Φ (Z q'))
      ((fderiv ℝ (fderiv ℝ Φ) (Z q)).comp (fderiv ℝ Z q)) q :=
    ((hΦ1.differentiable one_ne_zero) (Z q)).hasFDerivAt.comp q hZd.hasFDerivAt
  have hZ1 : DifferentiableAt ℝ (fderiv ℝ Z) q :=
    (hZ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hb := hZ1.hasFDerivAt.clm_apply (hasFDerivAt_const ξ q)
  rw [(hA.clm_apply hb).fderiv]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add]
  rw [add_comm]

/-- Parameter derivative of `x(t; q) = Yₜ (Z q)`: it solves the variational equation. -/
theorem hasDerivAt_param_flow {G : B → B} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    {Y : ℝ → B → B} (hYs : ∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t))
    (hYj : ∀ j : ℕ, Continuous (fun p : ℝ × B => iteratedFDeriv ℝ j (Y p.1) p.2))
    (hv1 : ∀ t z, fderiv ℝ (Y t) z = ContinuousLinearMap.id ℝ B +
      ∫ u in (0 : ℝ)..t, (fderiv ℝ G (Y u z)).comp (fderiv ℝ (Y u) z))
    {Z : P → B} {q : P} (hZ : DifferentiableAt ℝ Z q) (ξ : P) (t : ℝ) :
    HasDerivAt (fun t => fderiv ℝ (fun q => Y t (Z q)) q ξ)
      (fderiv ℝ G (Y t (Z q)) (fderiv ℝ (fun q => Y t (Z q)) q ξ)) t := by
  have hd : ∀ t, Differentiable ℝ (Y t) := fun t => (hYs t).differentiable (by simp)
  have hfun : (fun t => fderiv ℝ (fun q => Y t (Z q)) q ξ) =
      fun t => fderiv ℝ (Y t) (Z q) (fderiv ℝ Z q ξ) :=
    funext fun t => fderiv_comp_apply_param (hd t) hZ ξ
  rw [hfun, fderiv_comp_apply_param (hd t) hZ ξ]
  have h := (hasDerivAt_fderiv_flow hG hYs hYj hv1 (Z q) t).clm_apply
    (hasDerivAt_const t (fderiv ℝ Z q ξ))
  simpa using h

/-- Second parameter derivative of `x(t; q) = Yₜ (Z q)`: it solves the second variational equation. -/
theorem hasDerivAt_param2_flow {G : B → B} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    {Y : ℝ → B → B} (hYs : ∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t))
    (hYj : ∀ j : ℕ, Continuous (fun p : ℝ × B => iteratedFDeriv ℝ j (Y p.1) p.2))
    (hv1 : ∀ t z, fderiv ℝ (Y t) z = ContinuousLinearMap.id ℝ B +
      ∫ u in (0 : ℝ)..t, (fderiv ℝ G (Y u z)).comp (fderiv ℝ (Y u) z))
    (hv2 : ∀ t z k, fderiv ℝ (fderiv ℝ (Y t)) z k =
      ∫ u in (0 : ℝ)..t, ((fderiv ℝ G (Y u z)).comp (fderiv ℝ (fderiv ℝ (Y u)) z k) +
        (fderiv ℝ (fderiv ℝ G) (Y u z) (fderiv ℝ (Y u) z k)).comp (fderiv ℝ (Y u) z)))
    {Z : P → B} {q : P} (hZ : ContDiffAt ℝ 2 Z q) (ξ η : P) (t : ℝ) :
    HasDerivAt (fun t => fderiv ℝ (fun q' => fderiv ℝ (fun q => Y t (Z q)) q' ξ) q η)
      (fderiv ℝ G (Y t (Z q)) (fderiv ℝ (fun q' => fderiv ℝ (fun q => Y t (Z q)) q' ξ) q η) +
        fderiv ℝ (fderiv ℝ G) (Y t (Z q)) (fderiv ℝ (fun q => Y t (Z q)) q η)
          (fderiv ℝ (fun q => Y t (Z q)) q ξ)) t := by
  have hZd : DifferentiableAt ℝ Z q := hZ.differentiableAt (by norm_num)
  have hs2 : ∀ t, ContDiff ℝ 2 (Y t) := fun t => (hYs t).of_le (WithTop.coe_le_coe.2 le_top)
  have hd : ∀ t, Differentiable ℝ (Y t) := fun t => (hYs t).differentiable (by simp)
  have hfun : (fun t => fderiv ℝ (fun q' => fderiv ℝ (fun q => Y t (Z q)) q' ξ) q η) =
      fun t => fderiv ℝ (fderiv ℝ (Y t)) (Z q) (fderiv ℝ Z q η) (fderiv ℝ Z q ξ) +
        fderiv ℝ (Y t) (Z q) (fderiv ℝ (fderiv ℝ Z) q η ξ) :=
    funext fun t => fderiv_fderiv_comp_apply_param (hs2 t) hZ ξ η
  rw [hfun, fderiv_fderiv_comp_apply_param (hs2 t) hZ ξ η, fderiv_comp_apply_param (hd t) hZd ξ,
    fderiv_comp_apply_param (hd t) hZd η]
  have h2 := ((hasDerivAt_fderiv2_flow hG hYs hYj hv2 (Z q) (fderiv ℝ Z q η) t).clm_apply
    (hasDerivAt_const t (fderiv ℝ Z q ξ)))
  have h1 := (hasDerivAt_fderiv_flow hG hYs hYj hv1 (Z q) t).clm_apply
    (hasDerivAt_const t (fderiv ℝ (fderiv ℝ Z) q η ξ))
  convert h2.add h1 using 1
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    map_add, map_zero, add_zero]
  abel

omit [FiniteDimensional ℝ B] in
/-- Uniqueness for `ẏ = F(y)` in an open set where `F` is `C¹`, on an open time interval. -/
theorem eqOn_Ioo_of_contDiffOn {F : B → B} {U : Set B} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) {f g : ℝ → B}
    (hf : ∀ t ∈ Ioo a b, f t ∈ U ∧ HasDerivAt f (F (f t)) t)
    (hg : ∀ t ∈ Ioo a b, g t ∈ U ∧ HasDerivAt g (F (g t)) t) (h0 : f t₀ = g t₀) :
    EqOn f g (Ioo a b) := by
  -- local uniqueness
  have hloc : ∀ t ∈ Ioo a b, f t = g t → ∀ᶠ u in 𝓝 t, f u = g u := by
    intro t ht hft
    obtain ⟨K, s, hs, hK⟩ := (hF.contDiffAt (hU.mem_nhds (hf t ht).1)).exists_lipschitzOnWith
    have hIoo : ∀ᶠ u in 𝓝 t, u ∈ Ioo a b := isOpen_Ioo.mem_nhds ht
    have hfs : ∀ᶠ u in 𝓝 t, f u ∈ s := (hf t ht).2.continuousAt.preimage_mem_nhds hs
    have hgs : ∀ᶠ u in 𝓝 t, g u ∈ s :=
      (hg t ht).2.continuousAt.preimage_mem_nhds (by rw [← hft]; exact hs)
    exact ODE_solution_unique_of_eventually (v := fun _ => F) (s := fun _ => s) (K := K)
      (Eventually.of_forall fun _ => hK)
      ((hIoo.and hfs).mono fun u hu => ⟨(hf u hu.1).2, hu.2⟩)
      ((hIoo.and hgs).mono fun u hu => ⟨(hg u hu.1).2, hu.2⟩) hft
  -- connectedness of `Ioo a b`
  have : PreconnectedSpace (Ioo a b) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hfc : Continuous fun t : Ioo a b => f t :=
    continuous_iff_continuousAt.2 fun t => (hf t t.2).2.continuousAt.comp continuous_subtype_val.continuousAt
  have hgc : Continuous fun t : Ioo a b => g t :=
    continuous_iff_continuousAt.2 fun t => (hg t t.2).2.continuousAt.comp continuous_subtype_val.continuousAt
  have hcl : IsClosed {t : Ioo a b | f t = g t} := isClosed_eq hfc hgc
  have hop : IsOpen {t : Ioo a b | f t = g t} := by
    refine isOpen_iff_mem_nhds.2 fun t ht => ?_
    exact continuous_subtype_val.continuousAt.eventually (hloc t t.2 ht)
  have huniv := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨⟨t₀, ht₀⟩, h0⟩
  intro t ht
  have : (⟨t, ht⟩ : Ioo a b) ∈ {t : Ioo a b | f t = g t} := by rw [huniv]; trivial
  exact this

end Generic

end KineticRiesz.Impl.LaneG.FailEnt
