module

public import KineticRiesz.LaneG.GroupOrbit

/-! lem:perturb provider, piece P0: the non-vacuity conjuncts (orbit existence). -/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Perturb

open Set Filter Topology KineticRiesz.LaneG

theorem noCollision_tripleRef {d : ℕ} (j : Fin d) : NoCollision (tripleRef j) := by
  have he : (EuclideanSpace.single j (1 : ℝ) : Pos d) ≠ 0 := by
    intro h
    have := congrArg (fun x : Pos d => x j) h
    simp at this
  have h2 : (EuclideanSpace.single j (1 : ℝ) : Pos d) ≠ -EuclideanSpace.single j 1 := by
    intro h
    have : (2 : ℝ) • (EuclideanSpace.single j (1 : ℝ) : Pos d) = 0 := by
      rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel _
    exact he ((smul_eq_zero.mp this).resolve_left two_ne_zero)
  intro a b hab
  have h3 : (-EuclideanSpace.single j (1 : ℝ) : Pos d) ≠ 0 := neg_ne_zero.mpr he
  fin_cases a <;> fin_cases b <;>
    simp [tripleRef, he, Ne.symm he, h2, Ne.symm h2, h3, Ne.symm h3] at hab ⊢

/-- The collision-free set is a neighbourhood of the reference triple. -/
theorem noCollision_mem_nhds_tripleRef {d : ℕ} (j : Fin d) :
    {X : Config d 3 | NoCollision X} ∈ 𝓝 (tripleRef j) :=
  (isOpen_noCollision d 3).mem_nhds (noCollision_tripleRef j)

/-- P0 for pairs: every parameter in the domain has an isolated pair orbit (`0 ≤ s`). -/
theorem pairs_nonvacuous {d : ℕ} {s lam : ℝ} (hs : 0 ≤ s) (hlam : 0 < lam) (K : Set (PairParam d))
    (hK : ∀ k ∈ K, IsPairParamDomain s k) :
    ∀ N : ℕ, 0 < N → ∀ k ∈ K, ∃ w, IsPairOrbit s lam N k w :=
  fun _ hN k hk => exists_isPairOrbit hs hlam hN k (hK k hk)

/-- P0 for triples: inside any `U` within the collision-free set, every phase has an orbit (`s > 0`). -/
theorem triples_nonvacuous {d : ℕ} {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) {U K : Set (Config d 3)}
    (hU : U ⊆ {X | NoCollision X}) (hKU : K ⊆ U) :
    ∀ N : ℕ, 0 < N → ∀ X ∈ K, ∃ w, IsTripleOrbit s lam N X w :=
  fun _ hN X hX => exists_isTripleOrbit_of_pos hs hlam hN X (hU (hKU hX))

end KineticRiesz.Impl.LaneG.Perturb
