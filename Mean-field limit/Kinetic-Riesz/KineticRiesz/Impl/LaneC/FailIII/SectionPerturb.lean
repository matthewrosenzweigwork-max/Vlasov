module

public import KineticRiesz.Impl.LaneC.FailIII.Section
public import KineticRiesz.Impl.LaneC.FailIII.Endpoint

/-!
# th:failure (iii), node Fiii2: the section decomposition from lem:perturb

Source l.6324-6337 with the Lipschitz clause of the SEALED `lem_perturb` (eq:motion, second conjunct).
For admissible data (`IsFailData`), coupling `lam > 0` and a compact set of internal parameters
(pairs: `K ⊆` parameter domain; triples: `K ⊆ tripleNbhd`, mean zero), there are `Cst > 0` and `N₀`
such that for `N = m n ≥ N₀`, any internal orbits `w` from `K`, any time `t ∈ [-h, h]`, any selected
groups `e` (injective), members `a`, and frozen unselected centres/boosts `(C₀, P₀)`, the scaled
endpoint map `secMap` of the exact flow `exactFlowAt` on the allowed section is
`secT + shearK (t/h) + secErr` with `Lip(secErr) ≤ Cst h² L_N`.

* `hX_of_perturb` (generic: the lem:perturb clauses give the Lipschitz hypothesis of
  `lipschitzOnWith_secErr` for `exactFlowAt`);
* `section_pair` (`2 ≤ d`), `section_triple` (`d = 1`, `0 < s < 1`): node Fiii2.

Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal NNReal

/-- The lem:perturb clauses (existence, uniqueness, Lipschitz) give the Lipschitz hypothesis of
`lipschitzOnWith_secErr` for the exact flow at time `t ∈ [-h, h]`. -/
theorem hX_of_perturb {d m n : ℕ} {F : Config d (m * n) → Config d (m * n)} {h t η : ℝ}
    (ht : t ∈ Icc (-h) h) (w : Fin n → ℝ → Config d m)
    (Al : (Fin n → Pos d) → (Fin n → Pos d) → Prop)
    (hsol : ∀ C P, Al C P → ∃ x : ℝ → Config d (m * n),
      IsCFSolutionIcc F (-h) h (grpConfig C P w 0) x ∧
      ∀ x', IsCFSolutionIcc F (-h) h (grpConfig C P w 0) x' → ∀ t ∈ Icc (-h) h, x' t = x t)
    (hlip : ∀ C P C' P', Al C P → Al C' P' → ∀ x x' : ℝ → Config d (m * n),
      IsCFSolutionIcc F (-h) h (grpConfig C P w 0) x →
      IsCFSolutionIcc F (-h) h (grpConfig C' P' w 0) x' → ∀ t ∈ Icc (-h) h, ∀ j,
        max (‖((x t j).1 - (grpConfig C P w t j).1) - ((x' t j).1 - (grpConfig C' P' w t j).1)‖ / h)
          ‖((x t j).2 - (grpConfig C P w t j).2) - ((x' t j).2 - (grpConfig C' P' w t j).2)‖ ≤
        η * ⨆ i, max (‖C i - C' i‖ / h) ‖P i - P' i‖) :
    ∀ C P C' P', Al C P → Al C' P' → ∀ j,
      max (‖((exactFlowAt F (-h) h t (grpConfig C P w 0) j).1 - (grpConfig C P w t j).1) -
          ((exactFlowAt F (-h) h t (grpConfig C' P' w 0) j).1 - (grpConfig C' P' w t j).1)‖ / h)
        ‖((exactFlowAt F (-h) h t (grpConfig C P w 0) j).2 - (grpConfig C P w t j).2) -
          ((exactFlowAt F (-h) h t (grpConfig C' P' w 0) j).2 - (grpConfig C' P' w t j).2)‖ ≤
      η * ⨆ i, max (‖C i - C' i‖ / h) ‖P i - P' i‖ := by
  intro C P C' P' hA hA' j
  obtain ⟨x, hx, hu⟩ := hsol C P hA
  obtain ⟨x', hx', hu'⟩ := hsol C' P' hA'
  rw [exactFlowAt_eq_of_unique hx hu ht, exactFlowAt_eq_of_unique hx' hu' ht]
  exact hlip C P C' P' hA hA' x x' hx hx' t ht j

/-- Fiii2 (pairs, `2 ≤ d`). -/
theorem section_pair {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {δ : FailData d} (hδ : IsFailData d s δ) {lam : ℝ} (hlam : 0 < lam) {K : Set (PairParam d)}
    (hK : IsCompact K) (hKdom : ∀ k ∈ K, IsPairParamDomain s k) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ 2 * n → ∀ w : Fin n → ℝ → Config d 2,
      (∀ i, ∃ k ∈ K, IsPairOrbit s lam (2 * n) k (w i)) →
      ∀ t ∈ Icc (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)), ∀ (q : ℕ) (e : Fin q → Fin n),
      Function.Injective e → ∀ (a : Fin q → Fin 2) (C₀ P₀ : Fin n → Pos d),
        LipschitzOnWith (Real.toNNReal (Cst * stepH δ.H (2 * n) ^ 2 * lipL d s δ.D (2 * n)))
          (secErr e a (stepH δ.H (2 * n)) t w
            (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)) t
              (grpConfig C P w 0)) C₀ P₀)
          {z | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ 2 n
            (secC e (stepH δ.H (2 * n)) C₀ z) (secP e P₀ z)} ∧
        ∀ z, secMap e a (stepH δ.H (2 * n))
            (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)) t
              (grpConfig C P w 0)) C₀ P₀ z =
          secT e a (stepH δ.H (2 * n)) t w + shearK (fun _ => t / stepH δ.H (2 * n)) z +
            secErr e a (stepH δ.H (2 * n)) t w
              (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)) t
                (grpConfig C P w 0)) C₀ P₀ z := by
  obtain ⟨hρC, hρP, -, -, -, -, -, -, -, -, -, -, -, hC₀, hR₀, -, h4, hDH, hDH0⟩ := hδ
  obtain ⟨-, Cst, hCst, N₀, hN⟩ := (Impl.LaneG.lem_perturb d s hs').1 hd lam hlam δ.D δ.H
    ⟨hDH, hDH0⟩ δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ hρC hρP hC₀ hR₀
    (fun h0 => by obtain ⟨a, b, c, e, -⟩ := h4 h0; exact ⟨a, b, by linarith, e⟩) K hK hKdom
  refine ⟨Cst, hCst, max N₀ 1, fun n hn w hw t ht q e he a C₀ P₀ => ?_⟩
  have hnN : N₀ ≤ 2 * n := le_trans (le_max_left _ _) hn
  have hpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by
    have : 1 ≤ 2 * n := le_trans (le_max_right _ _) hn
    exact_mod_cast this
  have hh : 0 < stepH δ.H (2 * n) := Real.rpow_pos_of_pos hpos _
  have hL0 : 0 ≤ lipL d s δ.D (2 * n) := Impl.LaneG.Perturb.lipL_nonneg _
  have hη : 0 ≤ Cst * stepH δ.H (2 * n) ^ 2 * lipL d s δ.D (2 * n) := by positivity
  refine ⟨lipschitzOnWith_secErr he a hh hη w _ _ (hX_of_perturb ht w _ ?_ ?_) C₀ P₀,
    fun z => secMap_eq he a hh.ne' t w _ C₀ P₀ z⟩
  · intro C P hA
    obtain ⟨x, hx, hu, -⟩ := (hN n hnN).1 C P w hA hw
    exact ⟨x, hx, hu⟩
  · intro C P C' P' hA hA' x x' hx hx'
    exact (hN n hnN).2 C P C' P' w hA hA' hw x x' hx hx'

/-- Fiii2 (triples, `d = 1`, `0 < s < 1`): the compact set `K` of mean-zero internal phases lies in the
lem:perturb neighbourhood `tripleNbhd 1 s` (as `meanZeroLift '' tsupport χ` does by `IsFailData`). -/
theorem section_triple {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {δ : FailData 1}
    (hδ : IsFailData 1 s δ) {lam : ℝ} (hlam : 0 < lam) {K : Set (Config 1 3)} (hK : IsCompact K)
    (hKU : K ⊆ tripleNbhd 1 s) (hK0 : ∀ X ∈ K, IsMeanZero X) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ 3 * n → ∀ w : Fin n → ℝ → Config 1 3,
      (∀ i, ∃ X ∈ K, IsTripleOrbit s lam (3 * n) X (w i)) →
      ∀ t ∈ Icc (-stepH δ.H (3 * n)) (stepH δ.H (3 * n)), ∀ (q : ℕ) (e : Fin q → Fin n),
      Function.Injective e → ∀ (a : Fin q → Fin 3) (C₀ P₀ : Fin n → Pos 1),
        LipschitzOnWith (Real.toNNReal (Cst * stepH δ.H (3 * n) ^ 2 * lipL 1 s δ.D (3 * n)))
          (secErr e a (stepH δ.H (3 * n)) t w
            (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n)) t
              (grpConfig C P w 0)) C₀ P₀)
          {z | IsAllowedCenters 1 s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ 3 n
            (secC e (stepH δ.H (3 * n)) C₀ z) (secP e P₀ z)} ∧
        ∀ z, secMap e a (stepH δ.H (3 * n))
            (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n)) t
              (grpConfig C P w 0)) C₀ P₀ z =
          secT e a (stepH δ.H (3 * n)) t w + shearK (fun _ => t / stepH δ.H (3 * n)) z +
            secErr e a (stepH δ.H (3 * n)) t w
              (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n)) t
                (grpConfig C P w 0)) C₀ P₀ z := by
  obtain ⟨hρC, hρP, -, -, -, -, -, -, -, -, -, -, -, hC₀, hR₀, -, -, hDH, -⟩ := hδ
  have hs' : (0 < s ∧ s < ((1 : ℕ) : ℝ)) ∨ (s = 0 ∧ 2 ≤ 1) := Or.inl ⟨hs, by simpa using hs1⟩
  have hU' : tripleNbhd 1 s = Classical.choose ((lem_perturb 1 s hs').2 rfl) := by
    unfold tripleNbhd
    split_ifs with h
    · rfl
    · exact absurd ⟨hs', rfl⟩ h
  obtain ⟨-, hall⟩ := Classical.choose_spec ((lem_perturb 1 s hs').2 rfl)
  have hKU' : K ⊆ Classical.choose ((lem_perturb 1 s hs').2 rfl) := hU' ▸ hKU
  obtain ⟨-, Cst, hCst, N₀, hN⟩ := hall lam hlam δ.D δ.H ⟨hDH, fun h => absurd h hs.ne'⟩ δ.ρC δ.ρP
    δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ hρC hρP hC₀ hR₀ (fun h => absurd h hs.ne') K hK hKU' hK0
  refine ⟨Cst, hCst, max N₀ 1, fun n hn w hw t ht q e he a C₀ P₀ => ?_⟩
  have hnN : N₀ ≤ 3 * n := le_trans (le_max_left _ _) hn
  have hpos : (0 : ℝ) < ((3 * n : ℕ) : ℝ) := by
    have : 1 ≤ 3 * n := le_trans (le_max_right _ _) hn
    exact_mod_cast this
  have hh : 0 < stepH δ.H (3 * n) := Real.rpow_pos_of_pos hpos _
  have hL0 : 0 ≤ lipL 1 s δ.D (3 * n) := Impl.LaneG.Perturb.lipL_nonneg _
  have hη : 0 ≤ Cst * stepH δ.H (3 * n) ^ 2 * lipL 1 s δ.D (3 * n) := by positivity
  refine ⟨lipschitzOnWith_secErr he a hh hη w _ _ (hX_of_perturb ht w _ ?_ ?_) C₀ P₀,
    fun z => secMap_eq he a hh.ne' t w _ C₀ P₀ z⟩
  · intro C P hA
    obtain ⟨x, hx, hu, -⟩ := (hN n hnN).1 C P w hA hw
    exact ⟨x, hx, hu⟩
  · intro C P C' P' hA hA' x x' hx hx'
    exact (hN n hnN).2 C P C' P' w hA hA' hw x x' hx hx'

/-- Fiii2 (rate): the Lipschitz constant `h² L_N` of the error is `o(1)` (source "an error of Lipschitz
constant `o(1)`"), under the scale conditions of `IsFailData`. -/
theorem tendsto_stepH_sq_mul_lipL {d : ℕ} {s D H : ℝ} (hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (hDH : 0 < s → 1 / (d : ℝ) < D ∧ D < H ∧ H < 1 / s) (hDH0 : s = 0 → D = 3 ∧ H = 1000) :
    Tendsto (fun N : ℕ => stepH H N ^ 2 * lipL d s D N) atTop (𝓝 0) := by
  rcases hs' with ⟨hs, hsd⟩ | ⟨rfl, -⟩
  · obtain ⟨hD1, hDH', hH1⟩ := hDH hs
    have hd0 : (0 : ℝ) < 1 / (d : ℝ) := by
      have : (0 : ℝ) < d := lt_trans hs hsd
      positivity
    have hD : 0 < D := lt_trans hd0 hD1
    have hDs : D * s < 1 := by
      have := lt_trans hDH' hH1
      rwa [lt_div_iff₀ hs] at this
    have h1 := Impl.LaneG.Perturb.tendsto_accelA_mul_stepH (d := d) hs hsd hD hDH' hDs
    have h2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(H - D))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    have h3 := h1.mul h2
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [lipL, hs.ne', ite_false, stepH, sepB]
    rw [show -(H - D) = -H + D by ring, Real.rpow_add hNr, Real.rpow_neg hNr.le D, div_inv_eq_mul]
    ring
  · obtain ⟨-, hH⟩ := hDH0 rfl
    subst hH
    refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1980)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [Function.comp_apply, lipL, ite_true, stepH]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNr.le, ← Real.rpow_add hNr]
    norm_num

end KineticRiesz.Impl.LaneC.FailIII
