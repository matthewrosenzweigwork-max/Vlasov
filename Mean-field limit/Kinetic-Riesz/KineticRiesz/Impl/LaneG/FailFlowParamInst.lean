module

public import KineticRiesz.Impl.LaneG.FailFlowParam
public import KineticRiesz.LaneG.PerturbCore
public import KineticRiesz.LaneG.PairOrbit
public import KineticRiesz.Frozen.LaneG.IsPairParamDomain

/-!
# th:failure (iv), node Fiv5b-2: the isolated motions as a smooth flow of the parameters (instance)

Source: sec:logpair, l.6540-6545 (derivatives "in the variables eq:vars" of the exact and isolated motions).
Plan: Workers/F/FIV5B_PLAN.txt, route (R1), file 5b-2.

UNCONDITIONAL part:
* `intNoColl_grpConfig`: isolated group motions stay in the intra-group collision-free set.
* `contDiffAt_grpConfig_zero`: the central configuration `grpConfig C P W 0` is `C^k` in the parameters when
  `C`, `P` and every `W · i 0` are.
* `exists_localFlow_int`: the local smooth flow `Ŷ` of the isolated-groups field `intField` through the isolated
  motion `grpConfig C₀ P₀ w₀`, with `Ŷₜ (grpConfig C P w 0) = grpConfig C P w t` on `(-T, T)` for EVERY family of
  isolated group orbits `w` whose central configuration lies in the tube neighbourhood (uniqueness:
  `eqOn_Ioo_of_contDiffOn`).

CONDITIONAL part (distinct names `…_of_I1C2`; never providers; not counted; LANES 42 pattern): the hypotheses
`ha`, `hb` are conjuncts (a) and (b) of the accepted I1-C2 interface (Workers/F/shared/Fiv5_I1C2_iface_v2.lean.txt,
c9262dcd) verbatim, for the interface's `Ψ`.
* `contDiffAt_pairCentral_of_I1C2`: `q ↦ Ψ N (pairK κ b u₀ q) 0` is `C²` (member 1 is `-` member 0 by G's
  staged `pair_antisymm`).
* `exists_isoFlow_param_of_I1C2`: with the complete pair `i₀` replaced by `Ψ (2n) (pairK κ b u₀ q)`, the
  central configuration `Z q` is `C²` at `q₀`, and `x̂(t; q) = Ŷₜ (Z q)` for `q` near `q₀`, `t ∈ (-T, T)`.

Reuse (provenance): G's staged `Perturb.grpConfig_hasDerivAt`, `grpConfig_fst`, `grpOf_apply`, `pair_antisymm`.
Author F.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb

variable {d : ℕ}

/-- Isolated group motions keep members of one group apart. -/
theorem intNoColl_grpConfig {m n : ℕ} {C P : Fin n → Pos d} {w : Fin n → ℝ → Config d m}
    (hw : ∀ i t, NoCollision (w i t)) (t : ℝ) : IntNoColl (grpConfig C P w t) := by
  intro j j' hne hg
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨a', i'⟩, rfl⟩ := finProdFinEquiv.surjective j'
  rw [grpOf_apply, grpOf_apply] at hg
  subst hg
  have ha : a' ≠ a := fun h => hne (by rw [h])
  rw [grpConfig_fst, grpConfig_fst]
  intro heq
  exact hw i' t a a' (Ne.symm ha) (add_left_cancel heq)

/-- The central configuration is as smooth as its parameters. -/
theorem contDiffAt_grpConfig_zero {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {m n : ℕ}
    {C Pm : P → Fin n → Pos d} {W : P → Fin n → ℝ → Config d m} {q : P} {k : WithTop ℕ∞}
    (hC : ContDiffAt ℝ k C q) (hP : ContDiffAt ℝ k Pm q)
    (hW : ∀ i, ContDiffAt ℝ k (fun q => W q i 0) q) :
    ContDiffAt ℝ k (fun q => grpConfig (C q) (Pm q) (W q) 0) q := by
  rw [contDiffAt_pi]
  intro j
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective j
  have h : (fun q => grpConfig (C q) (Pm q) (W q) 0 (finProdFinEquiv (a, i))) =
      fun q => (C q i + (W q i 0 a).1, Pm q i + (W q i 0 a).2) := by
    funext q; simp [grpConfig]
  rw [h]
  have hWa : ContDiffAt ℝ k (fun q => W q i 0 a) q := contDiffAt_pi.1 (hW i) a
  exact ((contDiffAt_pi.1 hC i).add hWa.fst).prodMk ((contDiffAt_pi.1 hP i).add hWa.snd)

/-- **Local smooth flow of the isolated groups** through an isolated motion, identified with every isolated
motion whose central configuration lies in the tube. -/
theorem exists_localFlow_int {m n : ℕ} (s lam : ℝ) {T : ℝ} (hT : 0 < T) {C₀ P₀ : Fin n → Pos d}
    {w₀ : Fin n → ℝ → Config d m} (hw₀ : ∀ i, IsGroupOrbit s (lam / (m * n : ℕ)) (w₀ i)) :
    ∃ G : Config d (m * n) → Config d (m * n), ∃ V : Set (Config d (m * n)), IsOpen V ∧
      V ⊆ {Z | IntNoColl Z} ∧ EqOn G (intField s lam) V ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧
      ∃ Y : ℝ → Config d (m * n) → Config d (m * n),
        (∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, G (Y u z)) ∧
        (∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t)) ∧
        (∀ j : ℕ, Continuous (fun p : ℝ × Config d (m * n) => iteratedFDeriv ℝ j (Y p.1) p.2)) ∧
        (∀ t z, fderiv ℝ (Y t) z = ContinuousLinearMap.id ℝ (Config d (m * n)) +
          ∫ u in (0 : ℝ)..t, (fderiv ℝ G (Y u z)).comp (fderiv ℝ (Y u) z)) ∧
        (∀ t z k, fderiv ℝ (fderiv ℝ (Y t)) z k =
          ∫ u in (0 : ℝ)..t, ((fderiv ℝ G (Y u z)).comp (fderiv ℝ (fderiv ℝ (Y u)) z k) +
            (fderiv ℝ (fderiv ℝ G) (Y u z) (fderiv ℝ (Y u) z k)).comp (fderiv ℝ (Y u) z))) ∧
        ∃ O ∈ 𝓝 (grpConfig C₀ P₀ w₀ 0),
          (∀ z ∈ O, ∀ t ∈ Icc (-T) T, Y t z ∈ V ∧ HasDerivAt (fun u => Y u z) (intField s lam (Y t z)) t) ∧
          ∀ (C P : Fin n → Pos d) (w : Fin n → ℝ → Config d m),
            (∀ i, IsGroupOrbit s (lam / (m * n : ℕ)) (w i)) → grpConfig C P w 0 ∈ O →
            ∀ t ∈ Ioo (-T) T, Y t (grpConfig C P w 0) = grpConfig C P w t := by
  have hU := isOpen_intNoColl (d := d) m n
  have hF : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (intField (d := d) (m := m) (n := n) s lam)
      {Z | IntNoColl Z} := contDiffOn_intField s lam
  have hF1 : ContDiffOn ℝ 1 (intField (d := d) (m := m) (n := n) s lam) {Z | IntNoColl Z} :=
    contDiffOn_intField s lam
  have hsol : ∀ (C P : Fin n → Pos d) (w : Fin n → ℝ → Config d m),
      (∀ i, IsGroupOrbit s (lam / (m * n : ℕ)) (w i)) → ∀ t,
      grpConfig C P w t ∈ {Z | IntNoColl Z} ∧
        HasDerivAt (grpConfig C P w) (intField s lam (grpConfig C P w t)) t :=
    fun C P w hw t => ⟨intNoColl_grpConfig (fun i t => (hw i).1 t) t, grpConfig_hasDerivAt hw t⟩
  obtain ⟨G, V, hV, hVU, hGF, hGs, Y, hYeq, hYs, hYj, hv1, hv2, -, O, hO, hYO⟩ :=
    exists_localFlow hU hF hT rfl (fun t _ => hsol C₀ P₀ w₀ hw₀ t)
  refine ⟨G, V, hV, hVU, hGF, hGs, Y, hYeq, hYs, hYj, hv1, hv2, O, hO, hYO, ?_⟩
  intro C P w hw hz t ht
  have hIoo : (0 : ℝ) ∈ Ioo (-T) T := ⟨by linarith, hT⟩
  refine eqOn_Ioo_of_contDiffOn (f := fun u => Y u (grpConfig C P w 0)) (g := grpConfig C P w)
    hU hF1 hIoo
    (fun u hu => ⟨hVU (hYO _ hz u (Ioo_subset_Icc_self hu)).1, (hYO _ hz u (Ioo_subset_Icc_self hu)).2⟩)
    (fun u _ => hsol C P w hw u) ?_ ht
  show Y 0 (grpConfig C P w 0) = grpConfig C P w 0
  rw [hYeq 0, intervalIntegral.integral_same, add_zero]

/-! ### Conditional instance on I1-C2 (a), (b) -/

/-- The pair parameter attached to a chart value `κ q = (p, A, B)` at fixed `(b, u₀)`. -/
@[expose] def pairK {P : Type} (κ : P → ℝ × Pos d × Pos d) (b u₀ : ℝ) (q : P) : PairParam d :=
  ((κ q).1, b, (κ q).2.1, (κ q).2.2, u₀)

/-- CONDITIONAL on I1-C2 (a), (b) (verbatim): the central pair phase is `C²` in the chart parameters. -/
theorem contDiffAt_pairCentral_of_I1C2 {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {lam : ℝ}
    {Ψ : ℕ → PairParam d → ℝ → Config d 2}
    (ha : ∀ N : ℕ, 0 < N → ∀ k : PairParam d, IsPairParamDomain 0 k →
      IsPairOrbit 0 lam N k (Ψ N k) ∧ ∀ w : ℝ → Config d 2, IsPairOrbit 0 lam N k w → w = Ψ N k)
    (hb : ∀ N : ℕ, 0 < N → ∀ b u₀ t : ℝ, 0 < b →
      ContDiffOn ℝ 2 (fun q : ℝ × Pos d × Pos d => Ψ N (q.1, b, q.2.1, q.2.2, u₀) t 0)
        {q : ℝ × Pos d × Pos d | 0 < q.1})
    {N : ℕ} (hN : 0 < N) {κ : P → ℝ × Pos d × Pos d} {b u₀ : ℝ} (hb0 : 0 < b) {q₀ : P}
    (hκ : ContDiffAt ℝ 2 κ q₀) (hp : 0 < (κ q₀).1)
    (hdom : ∀ᶠ q in 𝓝 q₀, IsPairParamDomain 0 (pairK κ b u₀ q)) :
    ContDiffAt ℝ 2 (fun q => Ψ N (pairK κ b u₀ q) 0) q₀ := by
  have h0 : ContDiffAt ℝ 2 (fun q => Ψ N (pairK κ b u₀ q) 0 0) q₀ := by
    have hopen : IsOpen {q : ℝ × Pos d × Pos d | 0 < q.1} := isOpen_lt continuous_const continuous_fst
    have hΨ := (hb N hN b u₀ 0 hb0).contDiffAt (hopen.mem_nhds hp)
    exact hΨ.comp q₀ hκ
  have h1 : (fun q => Ψ N (pairK κ b u₀ q) 0 1) =ᶠ[𝓝 q₀] fun q => -Ψ N (pairK κ b u₀ q) 0 0 := by
    refine hdom.mono fun q hq => ?_
    obtain ⟨h1, h2⟩ := pair_antisymm (ha N hN _ hq).1 0
    exact Prod.ext h1 h2
  rw [contDiffAt_pi]
  intro a
  fin_cases a
  · exact h0
  · exact h0.neg.congr_of_eventuallyEq h1

/-- CONDITIONAL on I1-C2 (a), (b) (verbatim): the isolated motions with the complete pair `i₀` driven by
the chart, as a smooth flow of the central configuration, which is `C²` in the parameters. -/
theorem exists_isoFlow_param_of_I1C2 {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {lam : ℝ}
    {Ψ : ℕ → PairParam d → ℝ → Config d 2}
    (ha : ∀ N : ℕ, 0 < N → ∀ k : PairParam d, IsPairParamDomain 0 k →
      IsPairOrbit 0 lam N k (Ψ N k) ∧ ∀ w : ℝ → Config d 2, IsPairOrbit 0 lam N k w → w = Ψ N k)
    (hb : ∀ N : ℕ, 0 < N → ∀ b u₀ t : ℝ, 0 < b →
      ContDiffOn ℝ 2 (fun q : ℝ × Pos d × Pos d => Ψ N (q.1, b, q.2.1, q.2.2, u₀) t 0)
        {q : ℝ × Pos d × Pos d | 0 < q.1})
    {n : ℕ} (hn : 0 < n) (i₀ : Fin n) {w₀ : Fin n → ℝ → Config d 2}
    (hw₀ : ∀ i, i ≠ i₀ → IsGroupOrbit 0 (lam / (2 * n : ℕ)) (w₀ i))
    {C Pm : P → Fin n → Pos d} {κ : P → ℝ × Pos d × Pos d} {b u₀ : ℝ} (hb0 : 0 < b) {q₀ : P}
    (hC : ContDiffAt ℝ 2 C q₀) (hP : ContDiffAt ℝ 2 Pm q₀) (hκ : ContDiffAt ℝ 2 κ q₀)
    (hp : 0 < (κ q₀).1) (hdom : ∀ᶠ q in 𝓝 q₀, IsPairParamDomain 0 (pairK κ b u₀ q))
    {T : ℝ} (hT : 0 < T) :
    ContDiffAt ℝ 2 (fun q => grpConfig (C q) (Pm q)
      (Function.update w₀ i₀ (Ψ (2 * n) (pairK κ b u₀ q))) 0) q₀ ∧
    ∃ G : Config d (2 * n) → Config d (2 * n), ∃ V : Set (Config d (2 * n)), IsOpen V ∧
      V ⊆ {Z | IntNoColl Z} ∧ EqOn G (intField 0 lam) V ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧
      ∃ Y : ℝ → Config d (2 * n) → Config d (2 * n),
        (∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, G (Y u z)) ∧
        (∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t)) ∧
        (∀ j : ℕ, Continuous (fun p : ℝ × Config d (2 * n) => iteratedFDeriv ℝ j (Y p.1) p.2)) ∧
        (∀ t z, fderiv ℝ (Y t) z = ContinuousLinearMap.id ℝ (Config d (2 * n)) +
          ∫ u in (0 : ℝ)..t, (fderiv ℝ G (Y u z)).comp (fderiv ℝ (Y u) z)) ∧
        (∀ t z k, fderiv ℝ (fderiv ℝ (Y t)) z k =
          ∫ u in (0 : ℝ)..t, ((fderiv ℝ G (Y u z)).comp (fderiv ℝ (fderiv ℝ (Y u)) z k) +
            (fderiv ℝ (fderiv ℝ G) (Y u z) (fderiv ℝ (Y u) z k)).comp (fderiv ℝ (Y u) z))) ∧
        ∀ᶠ q in 𝓝 q₀, ∀ t ∈ Ioo (-T) T,
          Y t (grpConfig (C q) (Pm q) (Function.update w₀ i₀ (Ψ (2 * n) (pairK κ b u₀ q))) 0) =
            grpConfig (C q) (Pm q) (Function.update w₀ i₀ (Ψ (2 * n) (pairK κ b u₀ q))) t := by
  have hN : 0 < 2 * n := by omega
  set W : P → Fin n → ℝ → Config d 2 := fun q => Function.update w₀ i₀ (Ψ (2 * n) (pairK κ b u₀ q))
    with hWdef
  have hWorb : ∀ q, IsPairParamDomain 0 (pairK κ b u₀ q) → ∀ i,
      IsGroupOrbit 0 (lam / (2 * n : ℕ)) (W q i) := by
    intro q hq i
    by_cases hi : i = i₀
    · subst hi
      simp only [hWdef, Function.update_self]
      exact (ha (2 * n) hN _ hq).1.1
    · simp only [hWdef, Function.update_of_ne hi]
      exact hw₀ i hi
  have hZ : ContDiffAt ℝ 2 (fun q => grpConfig (C q) (Pm q) (W q) 0) q₀ := by
    refine contDiffAt_grpConfig_zero hC hP fun i => ?_
    by_cases hi : i = i₀
    · subst hi
      simp only [hWdef, Function.update_self]
      exact contDiffAt_pairCentral_of_I1C2 ha hb hN hb0 hκ hp hdom
    · simp only [hWdef, Function.update_of_ne hi]
      exact contDiffAt_const
  refine ⟨hZ, ?_⟩
  obtain ⟨G, V, hV, hVU, hGF, hGs, Y, hYeq, hYs, hYj, hv1, hv2, O, hO, -, hid⟩ :=
    exists_localFlow_int (m := 2) 0 lam hT (C₀ := C q₀) (P₀ := Pm q₀) (hWorb q₀ hdom.self_of_nhds)
  refine ⟨G, V, hV, hVU, hGF, hGs, Y, hYeq, hYs, hYj, hv1, hv2, ?_⟩
  have hcont : ∀ᶠ q in 𝓝 q₀, grpConfig (C q) (Pm q) (W q) 0 ∈ O :=
    hZ.continuousAt.preimage_mem_nhds hO
  filter_upwards [hcont, hdom] with q hq hqd
  exact hid (C q) (Pm q) (W q) (hWorb q hqd) hq

end KineticRiesz.Impl.LaneG.FailEnt
