module

public import KineticRiesz.Impl.LaneC.FailIII.SecPairMap

/-!
# th:failure (iii), node Fiii5 (part 5c (α), triples): the unscaled section map, `d = 1`

Source l.6324-6344 for triples: the same change of variables as for pairs (`section_pair_map_le`), with
the triple clause of the SEALED `lem_perturb` (`section_triple`, Fiii2) and the carrier `3 * n`.

`section_triple_map_le`: for every `m > 1` (PRD-63 C3: `m` first, `η₀(m)` inside), eventually in `n`,
the unscaled endpoint map of the selected members is AEMeasurable on (the unscaled image of) every
measurable subset `A` of an allowed section (PRD-63 C1) and pushes Lebesgue measure on it below `m`
times Lebesgue measure, uniformly in the triple orbits with central phases in `K`, `t ∈ [-h, h]`, `e`,
`a`, `C₀`, `P₀`.

Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal NNReal

/-- Fiii5 5c (α), triples (`d = 1`, `0 < s < 1`). -/
theorem section_triple_map_le {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {δ : FailData 1}
    (hδ : IsFailData 1 s δ) {lam : ℝ} (hlam : 0 < lam) {K : Set (Config 1 3)} (hK : IsCompact K)
    (hKU : K ⊆ tripleNbhd 1 s) (hK0 : ∀ X ∈ K, IsMeanZero X) {m : ℝ≥0} (hm : 1 < m) (q : ℕ) :
    ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → ∀ w : Fin n → ℝ → Config 1 3,
      (∀ i, ∃ X ∈ K, IsTripleOrbit s lam (3 * n) X (w i)) →
      ∀ t ∈ Icc (-stepH δ.H (3 * n)) (stepH δ.H (3 * n)), ∀ e : Fin q → Fin n,
      Function.Injective e → ∀ (a : Fin q → Fin 3) (C₀ P₀ : Fin n → Pos 1)
        (A : Set (Fin q → Pos 1 × Pos 1)), MeasurableSet A →
        A ⊆ {z | IsAllowedCenters 1 s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ 3 n
            (secC e (stepH δ.H (3 * n)) C₀ z) (secP e P₀ z)} →
        ∃ hh : stepH δ.H (3 * n) ≠ 0,
        AEMeasurable (fun y => scaleC _ hh (secMap e a (stepH δ.H (3 * n))
              (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n)) t
                (grpConfig C P w 0)) C₀ P₀ ((scaleC _ hh).symm y)))
            ((volume : Measure (Fin q → Pos 1 × Pos 1)).restrict (scaleC _ hh '' A)) ∧
        ((volume : Measure (Fin q → Pos 1 × Pos 1)).restrict (scaleC _ hh '' A)).map
            (fun y => scaleC _ hh (secMap e a (stepH δ.H (3 * n))
              (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n)) t
                (grpConfig C P w 0)) C₀ P₀ ((scaleC _ hh).symm y))) ≤ (m : ℝ≥0∞) • volume := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hDH, hDH0⟩ := id hδ
  have hs' : (0 < s ∧ s < ((1 : ℕ) : ℝ)) ∨ (s = 0 ∧ 2 ≤ 1) := Or.inl ⟨hs, by simpa using hs1⟩
  obtain ⟨Cst, hCst, N₀, hsec⟩ := section_triple hs hs1 hδ hlam hK hKU hK0
  obtain ⟨η₀, hη₀, hun⟩ := map_restrict_unscaled_le (d := 1) (k := q) hm
  have hlim := tendsto_stepH_sq_mul_lipL (d := 1) hs' hDH hDH0
  have hlim' : Tendsto (fun N : ℕ => Cst * (stepH δ.H N ^ 2 * lipL 1 s δ.D N)) atTop (𝓝 0) := by
    simpa using hlim.const_mul Cst
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    (hlim'.eventually (eventually_lt_nhds (show (0 : ℝ) < η₀ from hη₀)))
  refine ⟨max (max N₀ N₂) 1, fun n hn w hw t ht e he a C₀ P₀ A hA hAsub => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hN0 : N₀ ≤ 3 * n := by have := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn); omega
  have hN2 : N₂ ≤ 3 * n := by have := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn); omega
  have hpos : (0 : ℝ) < ((3 * n : ℕ) : ℝ) := by
    have : 1 ≤ 3 * n := by omega
    exact_mod_cast this
  have hh : 0 < stepH δ.H (3 * n) := Real.rpow_pos_of_pos hpos _
  refine ⟨hh.ne', ?_⟩
  obtain ⟨hL, hF⟩ := hsec n hN0 w hw t ht q e he a C₀ P₀
  have hσ : ∀ i : Fin q, |(fun _ => t / stepH δ.H (3 * n)) i| ≤ 1 := by
    intro i
    rw [abs_div, abs_of_pos hh, div_le_one hh, abs_le]
    exact ht
  have hη : Real.toNNReal (Cst * stepH δ.H (3 * n) ^ 2 * lipL 1 s δ.D (3 * n)) ≤ η₀ := by
    rw [Real.toNNReal_le_iff_le_coe, mul_assoc]
    exact (hN₂ _ hN2).le
  exact hun _ hh.ne' _ hσ _ A _ _ _ hη hA (hL.mono hAsub) (fun z _ => hF z)

end KineticRiesz.Impl.LaneC.FailIII
