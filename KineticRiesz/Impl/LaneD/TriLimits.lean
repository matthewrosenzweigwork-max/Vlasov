module

public import KineticRiesz.Impl.LaneD.TriOrbit
public import KineticRiesz.Frozen.LaneG.IsTripleOrbit

/-!
# th:failure (i), node Fi6: limiting velocities of triples near `tripleRef`, continuity, reversal

Author: worker-D. Reviewer: worker-B. Route PRD-48 (accepted), notes N2/N3.

Source: l.6026-6067 ("the limiting velocity vectors `U±` exist and depend [continuously] on the
phase"), l.6131 ("At `-∞` the velocities are their negatives by time reversal").

Definitions: `triLp s X` is the `+∞` velocity limit of the chosen orbit through `X`;
`triUp s X = triLp s (π X) + v̄(X)` and `triUm s X = -triLp s (rev (π X)) + v̄(X)`, where `π` is the
mean-zero projection, `v̄` the mean velocity and `rev` the velocity reversal. For mean-zero `X` these
are the true limits at `±∞` (`fi6_core`); the Galilean extension only makes them continuous on the
open set `triV r = π⁻¹(ball tripleRef r)`. Reversal `triUm s (rev X) = -triUp s X` holds for every `X`
(N2: `π ∘ rev = rev ∘ π`, `rev ∘ rev = id`).

`fi6_core` supplies conjuncts 1-4 of I1-tri v2 (hypothesis `hI1` of the staged
`exists_isFailData_triple_of_I1tri`) with `V = triV r`, `Up = triUp s`, `Um = triUm s`; Fi7 supplies
conjunct 5 and Fi8 assembles.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.FailTriple

open Set Filter Topology Metric KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb

/-- the chosen unit-coupling orbit through `X` (constant if there is none) -/
@[expose] def triOrbit (s : ℝ) (X : Config 1 3) : ℝ → Config 1 3 :=
  open Classical in
  if h : ∃ w : ℝ → Config 1 3, IsGroupOrbit s 1 w ∧ w 0 = X then Classical.choose h else fun _ => X

/-- limiting velocities at `+∞` of the chosen orbit -/
@[expose] def triLp (s : ℝ) (X : Config 1 3) : Fin 3 → Pos 1 :=
  limUnder atTop fun t => triVel (triOrbit s X t)

/-- mean position -/
@[expose] def meanPos (X : Config 1 3) : Pos 1 := (3 : ℝ)⁻¹ • ∑ b, (X b).1

/-- mean velocity -/
@[expose] def meanVel (X : Config 1 3) : Pos 1 := (3 : ℝ)⁻¹ • ∑ b, (X b).2

/-- the mean-zero projection `π` -/
@[expose] def triProj (X : Config 1 3) : Config 1 3 :=
  fun a => ((X a).1 - meanPos X, (X a).2 - meanVel X)

/-- velocity reversal (the map `fun a => ((X a).1, -(X a).2)` of I1-tri v2) -/
@[expose] def velRevL (X : Config 1 3) : Config 1 3 := fun a => ((X a).1, -(X a).2)

/-- `U₊` -/
@[expose] def triUp (s : ℝ) (X : Config 1 3) : Fin 3 → Pos 1 :=
  fun a => triLp s (triProj X) a + meanVel X

/-- `U₋` -/
@[expose] def triUm (s : ℝ) (X : Config 1 3) : Fin 3 → Pos 1 :=
  fun a => -triLp s (velRevL (triProj X)) a + meanVel X

/-- the neighbourhood `π⁻¹(ball tripleRef r)` -/
@[expose] def triV (r : ℝ) : Set (Config 1 3) := triProj ⁻¹' ball (tripleRef (0 : Fin 1)) r

/-! ### the projection and the reversal -/

theorem continuous_meanPos : Continuous meanPos := by
  unfold meanPos; fun_prop

theorem continuous_meanVel : Continuous meanVel := by
  unfold meanVel; fun_prop

theorem continuous_triProj : Continuous triProj :=
  continuous_pi fun a => (((continuous_apply a).fst).sub continuous_meanPos).prodMk
    (((continuous_apply a).snd).sub continuous_meanVel)

theorem continuous_velRevL : Continuous velRevL :=
  continuous_pi fun a => ((continuous_apply a).fst).prodMk ((continuous_apply a).snd.neg)

theorem isMeanZero_triProj (X : Config 1 3) : IsMeanZero (triProj X) := by
  constructor
  · simp only [triProj, meanPos, Fin.sum_univ_three]
    module
  · simp only [triProj, meanVel, Fin.sum_univ_three]
    module

theorem meanPos_eq_zero {X : Config 1 3} (hX : IsMeanZero X) : meanPos X = 0 := by
  simp [meanPos, hX.1]

theorem meanVel_eq_zero {X : Config 1 3} (hX : IsMeanZero X) : meanVel X = 0 := by
  simp [meanVel, hX.2]

theorem triProj_of_isMeanZero {X : Config 1 3} (hX : IsMeanZero X) : triProj X = X := by
  funext a
  simp [triProj, meanPos_eq_zero hX, meanVel_eq_zero hX]

theorem velRevL_velRevL (X : Config 1 3) : velRevL (velRevL X) = X := by
  funext a; simp [velRevL]

theorem meanVel_velRevL (X : Config 1 3) : meanVel (velRevL X) = -meanVel X := by
  simp [meanVel, velRevL, Finset.sum_neg_distrib]

/-- N2: `π ∘ rev = rev ∘ π` -/
theorem triProj_velRevL (X : Config 1 3) : triProj (velRevL X) = velRevL (triProj X) := by
  funext a
  refine Prod.ext rfl ?_
  simp only [triProj, velRevL, meanVel_velRevL]
  abel

theorem isMeanZero_velRevL {X : Config 1 3} (hX : IsMeanZero X) : IsMeanZero (velRevL X) := by
  refine ⟨hX.1, ?_⟩
  simp [velRevL, Finset.sum_neg_distrib, hX.2]

theorem norm_velRevL (Z : Config 1 3) : ‖velRevL Z‖ = ‖Z‖ := by
  have h : ∀ a, ‖velRevL Z a‖ = ‖Z a‖ := fun a => by simp [velRevL, Prod.norm_def]
  exact le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => (h a).le.trans (norm_le_pi_norm Z a))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a =>
      (h a).ge.trans (norm_le_pi_norm (velRevL Z) a))

theorem velRevL_sub (X Y : Config 1 3) : velRevL X - velRevL Y = velRevL (X - Y) := by
  funext a
  refine Prod.ext rfl ?_
  simp only [velRevL, Pi.sub_apply, Prod.snd_sub]
  abel

theorem velRevL_tripleRef : velRevL (tripleRef (0 : Fin 1)) = tripleRef 0 := by
  funext a; fin_cases a <;> simp [velRevL, tripleRef]

theorem dist_velRevL_ref (X : Config 1 3) :
    dist (velRevL X) (tripleRef (0 : Fin 1)) = dist X (tripleRef 0) := by
  conv_lhs => rw [← velRevL_tripleRef]
  rw [dist_eq_norm, dist_eq_norm, velRevL_sub, norm_velRevL]

theorem isMeanZero_tripleRef : IsMeanZero (tripleRef (0 : Fin 1)) := by
  constructor <;> simp [tripleRef, Fin.sum_univ_three]

theorem triProj_tripleRef : triProj (tripleRef (0 : Fin 1)) = tripleRef 0 :=
  triProj_of_isMeanZero isMeanZero_tripleRef

/-- time reversal of orbits -/
theorem isGroupOrbit_rev {s : ℝ} {u : ℝ → Config 1 3} (hu : IsGroupOrbit s 1 u) :
    IsGroupOrbit s 1 (fun t => velRevL (u (-t))) := by
  refine ⟨fun t i j hij => hu.1 (-t) i j hij, fun t => ?_⟩
  have hc : HasDerivAt (fun x => u (-x)) ((-1 : ℝ) • pairField 1 (rieszForce s) (u (-t))) t :=
    (hu.2 (-t)).scomp t (hasDerivAt_neg t)
  rw [hasDerivAt_pi]
  intro a
  have h1 := ((ContinuousLinearMap.fst ℝ (Pos 1) (Pos 1)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Phase 1) a)).hasFDerivAt.comp_hasDerivAt
      t hc
  have h2 := ((ContinuousLinearMap.snd ℝ (Pos 1) (Pos 1)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Phase 1) a)).hasFDerivAt.comp_hasDerivAt
      t hc
  refine (h1.prodMk h2.neg).congr_deriv ?_
  simp [pairField, velRevL]

/-! ### limits on the mean-zero ball -/

section Ball

variable {s r c : ℝ}

theorem triOrbit_spec (hs : 0 < s) {X : Config 1 3} (hX : NoCollision X) :
    IsGroupOrbit s 1 (triOrbit s X) ∧ triOrbit s X 0 = X := by
  obtain ⟨w, hw0, hw⟩ := exists_groupOrbit hs one_pos X hX
  have hex : ∃ w : ℝ → Config 1 3, IsGroupOrbit s 1 w ∧ w 0 = X := ⟨w, hw, hw0⟩
  have e : triOrbit s X = Classical.choose hex := by simp only [triOrbit, hex, ↓reduceDIte]
  rw [e]; exact Classical.choose_spec hex

/-- the hypotheses produced by `tri_setup` -/
@[expose] def TriSetup (s r c : ℝ) : Prop :=
  0 < r ∧ r ≤ 1 / 4 ∧ 0 < c ∧
    ball (tripleRef (0 : Fin 1)) r ⊆ {X : Config 1 3 | NoCollision X} ∧
    ∀ X ∈ ball (tripleRef (0 : Fin 1)) r, IsMeanZero X → ∀ u : ℝ → Config 1 3,
      IsGroupOrbit s 1 u → u 0 = X → ∀ t,
        c * (1 + |t|) ≤ (u t 1).1 0 - (u t 0).1 0 ∧ c * (1 + |t|) ≤ (u t 2).1 0 - (u t 1).1 0

theorem triLp_spec (hs : 0 < s) (H : TriSetup s r c) {X : Config 1 3}
    (hX : X ∈ ball (tripleRef (0 : Fin 1)) r) (hmz : IsMeanZero X) {u : ℝ → Config 1 3}
    (hu : IsGroupOrbit s 1 u) (hu0 : u 0 = X) :
    Tendsto (fun t => triVel (u t)) atTop (𝓝 (triLp s X)) := by
  obtain ⟨-, -, hc, hnc, hgap⟩ := H
  obtain ⟨ho, ho0⟩ := triOrbit_spec hs (hnc hX)
  obtain ⟨-, ⟨ℓ, ℓ', hℓ, hℓ', hle⟩⟩ := tri_cmp hs hc hu ho (hgap X hX hmz u hu hu0)
    (hgap X hX hmz _ ho ho0)
  rw [hu0, ho0, dist_self, mul_zero, zero_mul] at hle
  have e : ℓ = ℓ' := sub_eq_zero.1 (norm_le_zero_iff.1 hle)
  have hl : triLp s X = ℓ' := hℓ'.limUnder_eq
  rw [hl, ← e]; exact hℓ

theorem triLp_lipschitz (hs : 0 < s) (H : TriSetup s r c) :
    LipschitzOnWith (2 * Real.exp (4 * (s + 1) * c ^ (-(s + 2)) / s)).toNNReal (triLp s)
      (ball (tripleRef (0 : Fin 1)) r ∩ {X | IsMeanZero X}) := by
  refine LipschitzOnWith.of_dist_le' fun X hX Y hY => ?_
  obtain ⟨-, -, hc, hnc, hgap⟩ := H
  obtain ⟨hoX, hoX0⟩ := triOrbit_spec hs (hnc hX.1)
  obtain ⟨hoY, hoY0⟩ := triOrbit_spec hs (hnc hY.1)
  obtain ⟨-, ⟨ℓ, ℓ', hℓ, hℓ', hle⟩⟩ := tri_cmp hs hc hoX hoY (hgap X hX.1 hX.2 _ hoX hoX0)
    (hgap Y hY.1 hY.2 _ hoY hoY0)
  rw [hoX0, hoY0] at hle
  have e1 : triLp s X = ℓ := hℓ.limUnder_eq
  have e2 : triLp s Y = ℓ' := hℓ'.limUnder_eq
  rw [e1, e2, dist_eq_norm]
  calc ‖ℓ - ℓ'‖ ≤ 2 * dist X Y * Real.exp (4 * (s + 1) * c ^ (-(s + 2)) / s) := hle
    _ = 2 * Real.exp (4 * (s + 1) * c ^ (-(s + 2)) / s) * dist X Y := by ring

theorem velRevL_mem {X : Config 1 3}
    (hX : X ∈ ball (tripleRef (0 : Fin 1)) r ∩ {X | IsMeanZero X}) :
    velRevL X ∈ ball (tripleRef (0 : Fin 1)) r ∩ {X | IsMeanZero X} :=
  ⟨by rw [mem_ball, dist_velRevL_ref]; exact hX.1, isMeanZero_velRevL hX.2⟩

/-- the limit at `-∞`, by time reversal -/
theorem triLp_spec_atBot (hs : 0 < s) (H : TriSetup s r c) {X : Config 1 3}
    (hX : X ∈ ball (tripleRef (0 : Fin 1)) r) (hmz : IsMeanZero X) {u : ℝ → Config 1 3}
    (hu : IsGroupOrbit s 1 u) (hu0 : u 0 = X) :
    Tendsto (fun t => triVel (u t)) atBot (𝓝 (-triLp s (velRevL X))) := by
  obtain ⟨hR, hRm⟩ := velRevL_mem ⟨hX, hmz⟩
  have hv := triLp_spec hs H hR hRm (isGroupOrbit_rev hu) (by simp [hu0])
  have h2 := (hv.comp tendsto_neg_atBot_atTop).neg
  refine h2.congr fun t => ?_
  funext a
  simp [triVel, velRevL]

end Ball

/-! ### the Fi6 export -/

/-- Fi6 (PRD-48): near `tripleRef`, `V = triV r`, `Up = triUp s`, `Um = triUm s` satisfy
conjuncts 1-4 of I1-tri v2; also the data Fi7 uses (the setup and the mean-zero ball inside `V`). -/
theorem fi6_core {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ r c : ℝ, TriSetup s r c ∧
      triV r ∈ 𝓝 (tripleRef (⟨0, Nat.one_pos⟩ : Fin 1)) ∧
      (∀ X ∈ ball (tripleRef (0 : Fin 1)) r, IsMeanZero X → X ∈ triV r ∧ triUp s X = triLp s X) ∧
      ContinuousOn (triUp s) (triV r) ∧ ContinuousOn (triUm s) (triV r) ∧
      (∀ X ∈ triV r, IsMeanZero X → ∀ w, IsTripleOrbit s 1 1 X w → ∀ a,
        Tendsto (fun t => (w t a).2) atTop (𝓝 (triUp s X a)) ∧
        Tendsto (fun t => (w t a).2) atBot (𝓝 (triUm s X a))) ∧
      (∀ X : Config 1 3, triUm s (fun a => ((X a).1, -(X a).2)) = fun a => -triUp s X a) := by
  obtain ⟨r, c, hr, hr4, hc, hnc, hgap⟩ := tri_setup hs hs1
  have H : TriSetup s r c := ⟨hr, hr4, hc, hnc, hgap⟩
  set S := ball (tripleRef (0 : Fin 1)) r ∩ {X | IsMeanZero X} with hS
  have hLc := (triLp_lipschitz hs H).continuousOn
  have hmapP : MapsTo triProj (triV r) S := fun X hX => ⟨hX, isMeanZero_triProj X⟩
  have hmapR : MapsTo (fun X => velRevL (triProj X)) (triV r) S := fun X hX =>
    velRevL_mem (hmapP hX)
  have hmzV : ∀ X ∈ ball (tripleRef (0 : Fin 1)) r, IsMeanZero X → X ∈ triV r ∧
      triUp s X = triLp s X := fun X hX hmz => by
    refine ⟨by show triProj X ∈ ball (tripleRef (0 : Fin 1)) r; rw [triProj_of_isMeanZero hmz]; exact hX, ?_⟩
    funext a
    simp [triUp, triProj_of_isMeanZero hmz, meanVel_eq_zero hmz]
  refine ⟨r, c, H, ?_, hmzV, ?_, ?_, ?_, ?_⟩
  · refine continuous_triProj.continuousAt.preimage_mem_nhds ?_
    show ball (tripleRef (0 : Fin 1)) r ∈ 𝓝 (triProj (tripleRef 0))
    rw [triProj_tripleRef]; exact ball_mem_nhds _ hr
  · have e : triUp s = fun X => triLp s (triProj X) + fun _ => meanVel X := rfl
    rw [e]
    exact (hLc.comp continuous_triProj.continuousOn hmapP).add
      (continuous_pi fun _ => continuous_meanVel).continuousOn
  · have e : triUm s = fun X => -triLp s (velRevL (triProj X)) + fun _ => meanVel X := rfl
    rw [e]
    exact (hLc.comp (continuous_velRevL.comp continuous_triProj).continuousOn hmapR).neg.add
      (continuous_pi fun _ => continuous_meanVel).continuousOn
  · intro X hXV hmz w hw a
    have hw' : IsGroupOrbit s 1 w ∧ w 0 = X := by simpa [IsTripleOrbit] using hw
    have hXb : X ∈ ball (tripleRef (0 : Fin 1)) r := by
      have := hXV; simp only [triV, mem_preimage, triProj_of_isMeanZero hmz] at this; exact this
    have h1 := tendsto_pi_nhds.1 (triLp_spec hs H hXb hmz hw'.1 hw'.2) a
    have h2 := tendsto_pi_nhds.1 (triLp_spec_atBot hs H hXb hmz hw'.1 hw'.2) a
    refine ⟨?_, ?_⟩
    · simpa [triUp, triProj_of_isMeanZero hmz, meanVel_eq_zero hmz, triVel] using h1
    · simpa [triUm, triProj_of_isMeanZero hmz, meanVel_eq_zero hmz, triVel] using h2
  · intro X
    show triUm s (velRevL X) = _
    funext a
    simp only [triUm, triUp, triProj_velRevL, velRevL_velRevL, meanVel_velRevL]
    abel

end KineticRiesz.Impl.LaneD.FailTriple
