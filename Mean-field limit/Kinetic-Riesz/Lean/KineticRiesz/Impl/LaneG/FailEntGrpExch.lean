module

public import KineticRiesz.Impl.LaneG.FailEntUpper
public import KineticRiesz.Impl.LaneG.FailEntEquiv
public import KineticRiesz.Impl.LaneG.FailEntInternal
public import KineticRiesz.Impl.LaneG.FailEntLower

/-!
# th:failure (iv), node Fiv4-B2: the unpermuted law is exchangeable in the groups

Source l.6474-6497: "the groups are exchangeable", used to identify the law of any `j` distinct groups with the law
of the first `j` groups before the superadditivity (A's staged `ThClass.nat_div_mul_klDiv_marg_le`, eq:blocks).
The `n` groups are i.i.d. before conditioning, the allowed set is invariant under relabelling the groups,
`grpConfig` is equivariant, and the exact flow commutes with relabelling (staged `exactFlowAt_comp_perm`).

* `compPerm`, `pi_map_compPerm` (`μ^{⊗n}` is invariant under permuting coordinates, `μ` σ-finite),
  `cond_map_of_invariant`. (All push-forwards are by measurable maps: in the pinned Mathlib the push-forward by a
  non-a.e.-measurable map is an arbitrary Dirac mass, so measurability is proved, never skipped.)
* `grpLift`, `grpConfig_comp_perm`, `centralLaw_map_grpLift`;
* `card_filter_perm_eq`, `isAllowedCenters_comp_perm`, `isAllowedCenters_comp_perm_iff`;
* `mixLaw_map`, `failMix_map_grpLift`.

UNCONDITIONAL. Author F. Consumers: Fiv4-B5.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory ProbabilityTheory Set KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure

variable {d : ℕ}

/-- Right composition with a permutation, as a measurable equivalence. -/
@[expose] def compPerm {α : Type*} [MeasurableSpace α] {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (Fin n → α) ≃ᵐ (Fin n → α) where
  toFun ω := ω ∘ τ
  invFun ω := ω ∘ τ.symm
  left_inv ω := by funext i; simp
  right_inv ω := by funext i; simp
  measurable_toFun := measurable_pi_iff.mpr fun i => measurable_pi_apply (τ i)
  measurable_invFun := measurable_pi_iff.mpr fun i => measurable_pi_apply (τ.symm i)

theorem compPerm_apply {α : Type*} [MeasurableSpace α] {n : ℕ} (τ : Equiv.Perm (Fin n)) (ω : Fin n → α) :
    compPerm τ ω = ω ∘ τ := rfl

/-- `μ^{⊗n}` is invariant under permuting the coordinates. -/
theorem pi_map_compPerm {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] {n : ℕ}
    (τ : Equiv.Perm (Fin n)) :
    (Measure.pi fun _ : Fin n => μ).map (compPerm τ) = Measure.pi fun _ : Fin n => μ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (compPerm τ).measurable (MeasurableSet.univ_pi hs)]
  have hpre : (compPerm τ) ⁻¹' (univ.pi s) = univ.pi fun i => s (τ.symm i) := by
    ext ω
    simp only [mem_preimage, mem_univ_pi, compPerm_apply, Function.comp_apply]
    exact ⟨fun h i => by simpa using h (τ.symm i), fun h i => by simpa using h (τ i)⟩
  rw [hpre, Measure.pi_pi]
  exact Equiv.prod_comp τ.symm fun i => μ (s i)

/-- Conditioning commutes with a measure-preserving equivalence that preserves the conditioning set. -/
theorem cond_map_of_invariant {α : Type*} [MeasurableSpace α] (μ : Measure α) (e : α ≃ᵐ α)
    (he : μ.map e = μ) {S : Set α} (hS : e ⁻¹' S = S) : (μ[|S]).map e = μ[|S] := by
  have h1 : (μ.restrict S).map e = μ.restrict S := by
    have := MeasurableEquiv.restrict_map e μ S
    rw [hS, he] at this
    exact this.symm
  rw [ProbabilityTheory.cond, Measure.map_smul _ e.measurable.aemeasurable, h1]

/-- Group relabelling `τ` lifted to particles: member `a` of group `i` goes to member `a` of group `τ i`. -/
@[expose] def grpLift {m n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (m * n)) :=
  (finProdFinEquiv.symm.trans ((Equiv.refl (Fin m)).prodCongr τ)).trans finProdFinEquiv

theorem symm_grpLift_apply {m n : ℕ} (τ : Equiv.Perm (Fin n)) (j : Fin (m * n)) :
    finProdFinEquiv.symm (grpLift τ j) = ((finProdFinEquiv.symm j).1, τ (finProdFinEquiv.symm j).2) := by
  simp [grpLift]

theorem grpConfig_comp_perm {m n : ℕ} (τ : Equiv.Perm (Fin n)) (C P : Fin n → Pos d)
    (w : Fin n → ℝ → Config d m) (t : ℝ) :
    grpConfig (C ∘ τ) (P ∘ τ) (w ∘ τ) t = grpConfig C P w t ∘ grpLift τ := by
  funext j
  simp only [grpConfig, Function.comp_apply, symm_grpLift_apply]

/-- The central law is invariant under relabelling the groups, if the allowed set is. -/
theorem centralLaw_map_grpLift {m n : ℕ} {Θ : Type*} [MeasurableSpace Θ] (cp : Measure (Pos d × Pos d))
    (θ : Measure Θ) [SigmaFinite cp] [SigmaFinite θ]
    (allowed : (Fin n → Pos d) → (Fin n → Pos d) → Prop) (W : Θ → ℝ → Config d m)
    (τ : Equiv.Perm (Fin n)) (hall : ∀ C P, allowed (C ∘ τ) (P ∘ τ) ↔ allowed C P)
    (hW : Measurable fun ω : Fin n → (Pos d × Pos d) × Θ =>
      grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => W (ω i).2) 0) :
    (centralLaw cp θ allowed W).map (compPerm (grpLift τ)) = centralLaw cp θ allowed W := by
  set S := {ω : Fin n → (Pos d × Pos d) × Θ | allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)} with hSdef
  set Φ : (Fin n → (Pos d × Pos d) × Θ) → Config d (m * n) :=
    fun ω => grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => W (ω i).2) 0 with hΦdef
  have hpi := pi_map_compPerm (cp.prod θ) τ
  have hS : (compPerm τ) ⁻¹' S = S := by
    ext ω
    exact hall (fun i => (ω i).1.1) (fun i => (ω i).1.2)
  have hΦ : (compPerm (α := Phase d) (grpLift τ)) ∘ Φ = Φ ∘ compPerm τ := by
    funext ω
    exact (grpConfig_comp_perm τ (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => W (ω i).2) 0).symm
  change (((Measure.pi fun _ : Fin n => cp.prod θ)[|S]).map Φ).map (compPerm (grpLift τ)) =
    ((Measure.pi fun _ : Fin n => cp.prod θ)[|S]).map Φ
  rw [Measure.map_map (compPerm _).measurable hW, hΦ, ← Measure.map_map hW (compPerm τ).measurable,
    cond_map_of_invariant _ _ hpi hS]

theorem card_filter_perm_eq {n : ℕ} (τ : Equiv.Perm (Fin n)) {p q : Fin n → Prop} [DecidablePred p]
    [DecidablePred q] (hpq : ∀ l, p l ↔ q (τ l)) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  refine Finset.card_bij (fun l _ => τ l) (fun l hl => ?_) (fun a _ b _ h => τ.injective h) (fun b hb => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    exact (hpq l).1 hl
  · refine ⟨τ.symm b, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact (hpq _).2 (by simpa using hb)

theorem isAllowedCenters_comp_perm {s D ρC ρP C₀ R₀ r ρ₄ c : ℝ} {m n : ℕ} (τ : Equiv.Perm (Fin n))
    {C P : Fin n → Pos d} (h : IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c m n C P) :
    IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c m n (C ∘ τ) (P ∘ τ) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i => h1 (τ i), fun i l hil => h2 (τ i) (τ l) (τ.injective.ne hil),
    fun hs i R hR => ?_, fun hs j hj σ hσ => ?_⟩
  · rw [card_filter_perm_eq τ (q := fun l => l ≠ τ i ∧ ‖C l - C (τ i)‖ ≤ R)
      (fun l => by simp only [Function.comp_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq])]
    exact h3 hs (τ i) R hR
  · refine (h4 hs j hj σ hσ).trans (le_of_eq ?_)
    exact congrArg Nat.cast (card_filter_perm_eq τ (fun i => Iff.rfl)).symm

theorem isAllowedCenters_comp_perm_iff {s D ρC ρP C₀ R₀ r ρ₄ c : ℝ} {m n : ℕ} (τ : Equiv.Perm (Fin n))
    (C P : Fin n → Pos d) :
    IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c m n (C ∘ τ) (P ∘ τ) ↔
      IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c m n C P := by
  refine ⟨fun h => ?_, isAllowedCenters_comp_perm τ⟩
  have := isAllowedCenters_comp_perm τ.symm h
  simpa [Function.comp_assoc] using this

theorem mixLaw_map {α : Type*} [MeasurableSpace α] (μ ν : Measure α) (e : α ≃ᵐ α) :
    (mixLaw μ ν).map e = mixLaw (μ.map e) (ν.map e) := by
  rw [mixLaw, mixLaw, Measure.map_smul _ e.measurable.aemeasurable, Measure.map_add _ _ e.measurable]

/-- **Fiv4-B2.** `failMix` is invariant under relabelling the groups. -/
theorem failMix_map_grpLift {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {lam : ℝ} (hlam : 0 < lam)
    (δ : FailData d) (j n : ℕ) [SigmaFinite (cpLaw δ j)] [SigmaFinite (internalLaw δ s lam (grpSize d * n))]
    (τ : Equiv.Perm (Fin n)) :
    (failMix δ s j lam n).map (compPerm (grpLift τ)) = failMix δ s j lam n := by
  rw [failMix, mixLaw_map]
  set h := stepH δ.H (grpSize d * n) with hhdef
  have hh : 0 ≤ h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  set cL := centralLaw (cpLaw δ j) (internalLaw δ s lam (grpSize d * n))
    (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
    (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X) with hcL
  have hWm : Measurable fun ω : Fin n → (Pos d × Pos d) × Config d (grpSize d) =>
      grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
        (fun i => groupOrbitOf s (lam / (grpSize d * n : ℕ)) (ω i).2) 0 := by
    have : (fun ω : Fin n → (Pos d × Pos d) × Config d (grpSize d) =>
        grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2)
          (fun i => groupOrbitOf s (lam / (grpSize d * n : ℕ)) (ω i).2) 0) =
        fun ω j => ((ω (finProdFinEquiv.symm j).2).1.1 + ((ω (finProdFinEquiv.symm j).2).2
            (finProdFinEquiv.symm j).1).1,
          (ω (finProdFinEquiv.symm j).2).1.2 + ((ω (finProdFinEquiv.symm j).2).2 (finProdFinEquiv.symm j).1).2) := by
      funext ω j
      simp [grpConfig, groupOrbitOf_zero]
    rw [this]
    fun_prop
  have hc : cL.map (compPerm (grpLift τ)) = cL :=
    centralLaw_map_grpLift _ _ _ _ τ (fun C P => isAllowedCenters_comp_perm_iff τ C P) hWm
  set g := compPerm (α := Phase d) (grpLift (m := grpSize d) τ) with hg
  have hflow : ∀ t ∈ Icc (-h) h, ∀ Z : Config d (grpSize d * n),
      exactFlowAt (odeField s lam) (-h) h t (g Z) = g (exactFlowAt (odeField s lam) (-h) h t Z) :=
    fun t ht Z => exactFlowAt_comp_perm hs hlam hh ht (grpLift τ) Z
  have hm : -h ∈ Icc (-h) h := ⟨le_rfl, by linarith⟩
  have hp : h ∈ Icc (-h) h := ⟨by linarith, le_rfl⟩
  have hΨm : Measurable (exactFlowAt (odeField s lam) (-h) h (-h) : Config d (grpSize d * n) → _) :=
    measurable_exactFlowAt hs hlam hh hm
  have hΨp : Measurable (exactFlowAt (odeField s lam) (-h) h h : Config d (grpSize d * n) → _) :=
    measurable_exactFlowAt hs hlam hh hp
  have hΨs : Measurable fun Z : Config d (grpSize d * n) => fun i =>
      (srcS d (exactFlowAt (odeField s lam) (-h) h h Z i).1,
        srcS d (exactFlowAt (odeField s lam) (-h) h h Z i).2) := by
    have hS : Measurable (srcS d) := (srcS d).continuous.measurable
    refine measurable_pi_iff.mpr fun i => ?_
    have hi := (measurable_pi_apply i).comp hΨp
    exact ((hS.comp (measurable_fst.comp hi))).prodMk (hS.comp (measurable_snd.comp hi))
  have h1 : (cL.map (exactFlowAt (odeField s lam) (-h) h (-h))).map g =
      cL.map (exactFlowAt (odeField s lam) (-h) h (-h)) := by
    rw [Measure.map_map g.measurable hΨm]
    have : (g ∘ exactFlowAt (odeField s lam) (-h) h (-h)) = exactFlowAt (odeField s lam) (-h) h (-h) ∘ g := by
      funext Z; exact (hflow _ hm Z).symm
    rw [this, ← Measure.map_map hΨm g.measurable, hc]
  have h2 : (cL.map fun Z i => (srcS d (exactFlowAt (odeField s lam) (-h) h h Z i).1,
        srcS d (exactFlowAt (odeField s lam) (-h) h h Z i).2)).map g =
      cL.map fun Z i => (srcS d (exactFlowAt (odeField s lam) (-h) h h Z i).1,
        srcS d (exactFlowAt (odeField s lam) (-h) h h Z i).2) := by
    rw [Measure.map_map g.measurable hΨs]
    have : (g ∘ fun Z i => (srcS d (exactFlowAt (odeField s lam) (-h) h h Z i).1,
          srcS d (exactFlowAt (odeField s lam) (-h) h h Z i).2)) =
        (fun Z i => (srcS d (exactFlowAt (odeField s lam) (-h) h h Z i).1,
          srcS d (exactFlowAt (odeField s lam) (-h) h h Z i).2)) ∘ g := by
      funext Z
      funext i
      simp only [Function.comp_apply, hflow _ hp Z]
      rfl
    rw [this, ← Measure.map_map hΨs g.measurable, hc]
  rw [h1, h2]

end KineticRiesz.Impl.LaneG.FailEnt
