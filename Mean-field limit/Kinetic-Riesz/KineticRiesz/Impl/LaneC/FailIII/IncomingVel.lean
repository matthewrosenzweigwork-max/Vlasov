module

public import KineticRiesz.Impl.LaneD.PairInverse
public import KineticRiesz.Impl.LaneD.PairInverse0
public import KineticRiesz.Impl.LaneD.PairUnique

/-!
# th:failure (iii), node Fiii5 (E1/5d glue): the pair parameters are determined by the phase

Source l.5841-5866 (pair parameters `(p, n₋, n₊, u₀)` of an isolated pair orbit) and FIII5E_DESIGN
(OPEN ISSUE, 13:21 ET): E1 works at the phase level `Θ = Config d 2`, so E3 needs a function
`kf : Config d 2 → PairParam d` reading the orbit parameters (in particular the incoming velocity
`k.1 • n₋`) off a phase.

* `qParam_eq_of_orbit`: two pair orbits (same `s, lam, N`) through the same time-`0` phase have the
  same `(p, n₋, n₊, u₀)`; from D's staged inverse-Lipschitz bounds (`central_inverse_lip`, `s > 0`;
  `central_inverse_lip0`, `s = 0`) on a box containing both parameters;
* `pairParam_eq_of_orbit`: hence the same `k` (D's `pairParam_eq`);
* `incoming_eq_of_orbit`: the incoming velocity `k.1 • pairNMinus s k` is determined by the phase;
* `phaseParam`: the parameter of a phase (chosen; `0` if there is none), and `phaseParam_eq`.

Provenance: D's staged `PairInverse.central_inverse_lip`, `PairInverse0.central_inverse_lip0`,
`PairUnique.pairParam_eq`, reused as staged. Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open Set KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneD.PairInverse
open KineticRiesz.Impl.LaneD.PairInverse0 KineticRiesz.Impl.LaneD.PairMeas

variable {d : ℕ}

/-- Two pair orbits through the same time-`0` phase have the same `(p, n₋, n₊, u₀)`. -/
theorem qParam_eq_of_orbit {s lam : ℝ} {N : ℕ} (hs : 0 ≤ s) (hlam : 0 < lam) (hN : 0 < N)
    {k k' : PairParam d} {w w' : ℝ → Config d 2} (hk : IsPairParamDomain s k)
    (hk' : IsPairParamDomain s k') (hw : IsPairOrbit s lam N k w) (hw' : IsPairOrbit s lam N k' w')
    (h0 : w 0 = w' 0) : qParam s k = qParam s k' := by
  have hd0 : dist (w 0 0) (w' 0 0) = 0 := by rw [h0, dist_self]
  rcases hs.lt_or_eq with hs | hs
  · obtain ⟨hp, he, -, -, -, -⟩ := id hk
    obtain ⟨hp', he', -, -, -, -⟩ := id hk'
    obtain ⟨he0, he1⟩ := he hs
    obtain ⟨he0', he1'⟩ := he' hs
    obtain ⟨L, hL⟩ := central_inverse_lip (d := d) hs hlam hN
      (pmin := min k.1 k'.1) (pmax := max k.1 k'.1) (a := min k.2.1 k'.2.1)
      (b := max k.2.1 k'.2.1) (U := max |k.2.2.2.2| |k'.2.2.2.2|) (lt_min hp hp')
      (lt_min he0 he0') (max_lt he1 he1')
    have h := hL k k' w w' hk hk' hw hw' ⟨min_le_left _ _, le_max_left _ _⟩
      ⟨min_le_left _ _, le_max_left _ _⟩ (le_max_left _ _) ⟨min_le_right _ _, le_max_right _ _⟩
      ⟨min_le_right _ _, le_max_right _ _⟩ (le_max_right _ _)
    rw [hd0, mul_zero] at h
    exact dist_le_zero.1 h
  · subst hs
    obtain ⟨hp, -, he, hA, hB, hAB⟩ := hk
    obtain ⟨hp', -, he', hA', hB', hAB'⟩ := hk'
    have hb := he rfl
    have hb' := he' rfl
    obtain ⟨L, hL⟩ := central_inverse_lip0 (d := d) hlam hN (Kp := {k.1, k'.1})
      (Ku := {k.2.2.2.2, k'.2.2.2.2}) (Set.toFinite _).isCompact
      (by
        intro x hx
        rcases hx with rfl | hx
        · exact hp
        · rw [mem_singleton_iff.1 hx]; exact hp')
      (Set.toFinite _).isCompact (a := min k.2.1 k'.2.1) (b := max k.2.1 k'.2.1) (lt_min hb hb')
    have hmk : k ∈ kSet d {k.1, k'.1} {k.2.2.2.2, k'.2.2.2.2} (min k.2.1 k'.2.1)
        (max k.2.1 k'.2.1) :=
      ⟨⟨Or.inl rfl, ⟨min_le_left _ _, le_max_left _ _⟩, by simpa using hA, by simpa using hB,
        Or.inl rfl⟩, hAB⟩
    have hmk' : k' ∈ kSet d {k.1, k'.1} {k.2.2.2.2, k'.2.2.2.2} (min k.2.1 k'.2.1)
        (max k.2.1 k'.2.1) :=
      ⟨⟨Or.inr rfl, ⟨min_le_right _ _, le_max_right _ _⟩, by simpa using hA', by simpa using hB',
        Or.inr rfl⟩, hAB'⟩
    have h := hL k hmk k' hmk' w w' hw hw'
    rw [hd0, mul_zero] at h
    exact dist_le_zero.1 h

/-- Two pair orbits through the same time-`0` phase have the same parameters. -/
theorem pairParam_eq_of_orbit {s lam : ℝ} {N : ℕ} (hs : 0 ≤ s) (hlam : 0 < lam) (hN : 0 < N)
    {k k' : PairParam d} {w w' : ℝ → Config d 2} (hk : IsPairParamDomain s k)
    (hk' : IsPairParamDomain s k') (hw : IsPairOrbit s lam N k w) (hw' : IsPairOrbit s lam N k' w')
    (h0 : w 0 = w' 0) : k = k' := by
  have h := qParam_eq_of_orbit hs hlam hN hk hk' hw hw' h0
  simp only [qParam, Prod.mk.injEq] at h
  exact KineticRiesz.Impl.LaneD.PairUnique.pairParam_eq hs hk hk' h.1 h.2.1 h.2.2.1 h.2.2.2

/-- The incoming velocity `k.1 • n₋` is determined by the time-`0` phase. -/
theorem incoming_eq_of_orbit {s lam : ℝ} {N : ℕ} (hs : 0 ≤ s) (hlam : 0 < lam) (hN : 0 < N)
    {k k' : PairParam d} {w w' : ℝ → Config d 2} (hk : IsPairParamDomain s k)
    (hk' : IsPairParamDomain s k') (hw : IsPairOrbit s lam N k w) (hw' : IsPairOrbit s lam N k' w')
    (h0 : w 0 = w' 0) : k.1 • pairNMinus s k = k'.1 • pairNMinus s k' := by
  rw [pairParam_eq_of_orbit hs hlam hN hk hk' hw hw' h0]

/-- The pair parameter of a time-`0` phase (chosen; `0` when no pair orbit passes through it). -/
@[expose] def phaseParam (s lam : ℝ) (N : ℕ) (z : Config d 2) : PairParam d :=
  open Classical in
  if h : ∃ k : PairParam d, IsPairParamDomain s k ∧ ∃ w, IsPairOrbit s lam N k w ∧ w 0 = z
  then Classical.choose h else 0

/-- `phaseParam` returns the parameter of any pair orbit through the phase. -/
theorem phaseParam_eq {s lam : ℝ} {N : ℕ} (hs : 0 ≤ s) (hlam : 0 < lam) (hN : 0 < N)
    {k : PairParam d} {w : ℝ → Config d 2} (hk : IsPairParamDomain s k)
    (hw : IsPairOrbit s lam N k w) : phaseParam s lam N (w 0) = k := by
  have hex : ∃ k : PairParam d, IsPairParamDomain s k ∧ ∃ w', IsPairOrbit s lam N k w' ∧ w' 0 = w 0 :=
    ⟨k, hk, w, hw, rfl⟩
  have he : phaseParam s lam N (w 0) = Classical.choose hex := by
    unfold phaseParam
    exact dite_eq_left_of_eq_true (eq_true hex)
  rw [he]
  obtain ⟨hk', w', hw', h0⟩ := Classical.choose_spec hex
  exact pairParam_eq_of_orbit hs hlam hN hk' hk hw' hw h0

end KineticRiesz.Impl.LaneC.FailIII
