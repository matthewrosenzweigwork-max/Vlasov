module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.freeFlow
public import KineticRiesz.Frozen.Shared.rieszFieldSmooth
public import KineticRiesz.Impl.LaneD.LocalKappaDeriv
public import KineticRiesz.Impl.LaneD.LocalContBasic

/-!
# F: L6 of lem:local (owner D), clauses (3b) and (3c), the κ → 0 limit (provider node)

The conclusion is the clause-(3b) and clause-(3c) conjuncts of the frozen `lem_local`, verbatim,
inside the frozen `∀ a b : ℝ, a ≤ 0 → 0 ≤ b →` binder, under the frozen premises
`s, hs, f₀, hf₀, hreg`. Route: PRD-21 (RD-L6), accepted by G with conditions.

The other lem:local nodes enter as three explicit hypotheses. D discharges them in L10.
Each one concerns the fixed datum `f₀` only.

- `hEx` (L5 with L4): clause (3a) verbatim, existence on `[a, b]` for small coupling.
- `hU` (A's L8 `lemLocal_uniq`): clause (1b) verbatim, uniqueness on every `[a, b] ∋ 0`.
- `hB` (L4, the bootstrap bounds): on every `[a, b] ∋ 0` there is a coupling threshold `κ₀ > 0`.
  For every order `j` there is a bound `C` on the `j`-th derivative of the field
  `rieszFieldSmooth s (f t)`. The bound is uniform in `t ∈ [a, b]`, in `|κ| < κ₀` and in the
  solution `f`. This is G's condition (d): field bounds through order `k + 1`, uniform in `κ`.
  The threshold `κ₀` does not depend on `j`. Source l.9812-9816: the higher norms propagate
  on the interval fixed by the low-order bootstrap.

Proof route, G's conditions (a)-(c):
- (a) `δ = min(κ₀, ε / (C + 1))`.
- (b) The 3b uniqueness conjunct over `(f', Φ')` is proved separately, from `hU` and uniqueness of
  the characteristic ODE.
- (c) `f t = f₀ ∘ (backward flow at time t)`. The backward map is compared with
  `freeFlow (-t)`, as in 3c.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.LocalKappa

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal SchwartzMap
open KineticRiesz.LaneA.LocalFlow

/-- The datum is `C^∞` with every derivative globally bounded, in both cases of `hreg`. -/
theorem datum_derivBounds {d : ℕ} {f₀ : Phase d → ℝ}
    (hreg : (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∨
      ∃ φ : 𝓢(Phase d, ℝ), ⇑φ = f₀) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧
      ∀ l : ℕ, ∃ G : ℝ, ∀ y, ‖iteratedFDeriv ℝ l f₀ y‖ ≤ G := by
  rcases hreg with ⟨hc, hcs⟩ | ⟨φ, rfl⟩
  · exact ⟨hc, fun l => (hc.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hcs.iteratedFDeriv l)⟩
  · exact ⟨φ.smooth ⊤, fun l => ⟨_, fun y => φ.norm_iteratedFDeriv_le_seminorm ℝ l y⟩⟩

/-- L6: lem:local clauses (3b), (3c), from (3a)-existence, (1b)-uniqueness and the L4 field bounds. -/
theorem lemLocal_kappa {d : ℕ} (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
    (hreg : (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∨
      ∃ φ : 𝓢(Phase d, ℝ), ⇑φ = f₀)
    (hEx : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, |κ| < κ₀ → ∃ f, IsSmoothRieszSol s κ f₀ a b f)
    (hU : ∀ (κ a b : ℝ), a ≤ 0 → 0 ≤ b → ∀ (f f' : ℝ → Phase d → ℝ),
      IsSmoothRieszSol s κ f₀ a b f → IsSmoothRieszSol s κ f₀ a b f' → ∀ t ∈ Icc a b, f t = f' t)
    (hB : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ j : ℕ, ∃ C : ℝ,
      ∀ κ : ℝ, |κ| < κ₀ → ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ a b f →
        ∀ t ∈ Icc a b, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ C) :
    (∀ a b : ℝ, a ≤ 0 → 0 ≤ b →
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ κ : ℝ, |κ| < δ →
        ∃ (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d),
          IsSmoothRieszSol s κ f₀ a b f ∧ IsSmoothCharFlow s κ f a b Φ ∧
          (∀ (f' : ℝ → Phase d → ℝ) (Φ' : ℝ → Phase d → Phase d), IsSmoothRieszSol s κ f₀ a b f' →
            IsSmoothCharFlow s κ f' a b Φ' → ∀ t ∈ Icc a b, f' t = f t ∧ Φ' t = Φ t) ∧
          ∀ t ∈ Icc a b, ∀ z, ‖Φ t z - freeFlow t z‖ < ε) ∧
      (∀ (k : ℕ) (C : Set (Phase d)), IsCompact C → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ κ : ℝ, |κ| < δ → ∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ a b f ∧
          (∀ f' : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ a b f' → ∀ t ∈ Icc a b, f' t = f t) ∧
          ∀ t ∈ Icc a b, ∀ z ∈ C, ∀ j ≤ k,
            ‖iteratedFDeriv ℝ j (f t) z -
              iteratedFDeriv ℝ j (fun z' => f₀ (freeFlow (-t) z')) z‖ < ε)) := by
  intro a b ha hb
  have hab' : a < b + 1 := by linarith
  have hb' : (0 : ℝ) ≤ b + 1 := by linarith
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = b + 1 - a := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hTdef]; linarith
  have hTt : ∀ t ∈ Icc a (b + 1), |t| ≤ T := fun t ht =>
    abs_le.2 ⟨by rw [hTdef]; linarith [ht.1], by rw [hTdef]; linarith [ht.2]⟩
  have hsub : ∀ t ∈ Icc a b, t ∈ Icc a (b + 1) := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨κ₁, hκ₁, hex⟩ := hEx a (b + 1) ha hb'
  obtain ⟨κ₂, hκ₂, hBj⟩ := hB a (b + 1) ha hb'
  choose Cs hCs using hBj
  obtain ⟨κm, hκm⟩ : ∃ κm : ℝ, κm = min κ₁ κ₂ := ⟨_, rfl⟩
  have hκm0 : 0 < κm := by rw [hκm]; exact lt_min hκ₁ hκ₂
  have hsetup : ∀ κ : ℝ, |κ| < κm → ∃ (f : ℝ → Phase d → ℝ) (F : ℝ → Pos d → Pos d),
      IsSmoothRieszSol s κ f₀ a (b + 1) f ∧ IsJC F ∧
      (∀ j t x, ‖iteratedFDeriv ℝ j (F t) x‖ ≤ Cs j) ∧
      ∀ t ∈ Icc a (b + 1), F t = rieszFieldSmooth s (f t) := by
    intro κ hκ
    have hκa : |κ| < κ₁ := lt_of_lt_of_le hκ (by rw [hκm]; exact min_le_left _ _)
    have hκb : |κ| < κ₂ := lt_of_lt_of_le hκ (by rw [hκm]; exact min_le_right _ _)
    obtain ⟨f, hf⟩ := hex κ hκa
    refine ⟨f, extField s hab'.le f, hf, (extField_reg hs hab' hf).1, fun j t x => ?_,
      fun t ht => extField_of_mem s hab'.le f ht⟩
    obtain ⟨t', ht', e⟩ := extField_eq s hab'.le f t
    rw [e]
    exact hCs j κ hκb f hf t' ht' x
  refine ⟨fun ε hε => ?_, fun k C _ ε hε => ?_⟩
  · -- (3b)
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |Cs 0| * (T + T ^ 2) := ⟨_, rfl⟩
    have hM0 : 0 ≤ M := by rw [hM]; exact mul_nonneg (abs_nonneg _) (by positivity)
    refine ⟨min κm (ε / (M + 1)), lt_min hκm0 (div_pos hε (by linarith)), fun κ hκ => ?_⟩
    have hκ1 : |κ| < κm := lt_of_lt_of_le hκ (min_le_left _ _)
    have hκ2 : |κ| * (M + 1) < ε :=
      (lt_div_iff₀ (by linarith)).1 (lt_of_lt_of_le hκ (min_le_right _ _))
    obtain ⟨f, F, hf, hF, hFb, hFf⟩ := hsetup κ hκ1
    have hFc : Continuous (fun p : ℝ × Pos d => F p.1 p.2) := hF.continuous
    have hbd := kinF_hasDerivBounds hF hFb (le_refl |κ|)
    obtain ⟨Y, hY⟩ := exists_gflow (kinF_bdd hF (fun j => ⟨Cs j, hFb j⟩) κ).isJC hbd
    obtain ⟨K, hL⟩ := kinF_lipschitz hF (fun j => ⟨Cs j, hFb j⟩) κ
    have hfab : IsSmoothRieszSol s κ f₀ a b f :=
      KineticRiesz.Impl.LaneD.LocalCont.sol_mono hf le_rfl (by linarith)
    have hFf' : ∀ t ∈ Icc a b, F t = rieszFieldSmooth s (f t) := fun t ht => hFf t (hsub t ht)
    refine ⟨f, Y, hfab, charFlow_of_gflow hFc hFf' hY, fun f' Φ' hf' hΦ' t ht => ?_,
      fun t ht z => ?_⟩
    · have hff : ∀ u ∈ Icc a b, f' u = f u := fun u hu => hU κ a b ha hb f' f hf' hfab u hu
      exact ⟨hff t ht, charFlow_unique ha hb hFc (fun u hu => by rw [hFf' u hu, hff u hu]) hL hY
        hΦ' t ht⟩
    · have hB0 : ∀ u x, ‖F u x‖ ≤ |Cs 0| := fun u x => by
        have h := hFb 0 u x
        rw [norm_iteratedFDeriv_zero] at h
        exact h.trans (le_abs_self _)
      have h := gflow_free_close hFc hB0 hY (hTt t (hsub t ht)) z
      calc ‖Y t z - freeFlow t z‖ ≤ |κ| * |Cs 0| * (T + T ^ 2) := h
        _ = |κ| * M := by rw [hM]; ring
        _ ≤ |κ| * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg κ)
        _ < ε := hκ2
  · -- (3c)
    obtain ⟨hf₀s, hf₀b⟩ := datum_derivBounds hreg
    obtain ⟨Gb, hGb⟩ := exists_uniform (P := fun l G => ∀ y, ‖iteratedFDeriv ℝ l f₀ y‖ ≤ G)
      (fun _ _ _ hcc h y => (h y).trans hcc) hf₀b (k + 1)
    have hGb0 : 0 ≤ Gb := (norm_nonneg _).trans (hGb 0 (Nat.zero_le _) 0)
    obtain ⟨c, hc⟩ := exists_uniform (P := fun i c => ∀ (κ : ℝ) (F : ℝ → Pos d → Pos d), IsJC F →
        (∀ j t x, ‖iteratedFDeriv ℝ j (F t) x‖ ≤ Cs j) → |κ| ≤ κm →
        ∀ t : ℝ, |t| ≤ T → ∀ K : ℝ → Phase d → Phase d, IsGFlow (reflF (kinF κ F) t) K →
          ∀ z, ‖iteratedFDeriv ℝ i (K t) z - iteratedFDeriv ℝ i (freeFlow (-t)) z‖ ≤ |κ| * c)
      (fun _ _ _ hcc h κ F hF hFb hκ t ht K hK z =>
        (h κ F hF hFb hκ t ht K hK z).trans (mul_le_mul_of_nonneg_left hcc (abs_nonneg κ)))
      (fun i => inv_deriv_close hT0 Cs i) k
    obtain ⟨Ck, hCk⟩ := gflow_bounds (B := Phase d) T hT0 (fun j => 1 + κm * Cs j)
    obtain ⟨Mk, hMk⟩ : ∃ Mk : ℝ, Mk = ∑ p ∈ Finset.range (k + 1), |Ck p| + κm * |c| := ⟨_, rfl⟩
    have hMk0 : 0 ≤ Mk := by
      rw [hMk]
      exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (mul_nonneg hκm0.le (abs_nonneg _))
    have hRt : ∀ j : ℕ, 0 ≤ (Fintype.card (OrderedFinpartition j) : ℝ) *
        (Gb * j * (Mk + 1) ^ j + Gb * (Mk + 1) ^ j) := fun j =>
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (mul_nonneg hGb0 (Nat.cast_nonneg _))
        (pow_nonneg (by linarith) _)) (mul_nonneg hGb0 (pow_nonneg (by linarith) _)))
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ∑ j ∈ Finset.range (k + 1),
        (Fintype.card (OrderedFinpartition j) : ℝ) * (Gb * j * (Mk + 1) ^ j + Gb * (Mk + 1) ^ j) :=
      ⟨_, rfl⟩
    have hR0 : 0 ≤ R := by rw [hR]; exact Finset.sum_nonneg fun j _ => hRt j
    have hRc : 0 ≤ R * |c| := mul_nonneg hR0 (abs_nonneg _)
    refine ⟨min κm (ε / (R * |c| + 1)), lt_min hκm0 (div_pos hε (by linarith)), fun κ hκ => ?_⟩
    have hκ1 : |κ| < κm := lt_of_lt_of_le hκ (min_le_left _ _)
    have hκ2 : |κ| * (R * |c| + 1) < ε :=
      (lt_div_iff₀ (by linarith)).1 (lt_of_lt_of_le hκ (min_le_right _ _))
    obtain ⟨f, F, hf, hF, hFb, hFf⟩ := hsetup κ hκ1
    have hfab : IsSmoothRieszSol s κ f₀ a b f :=
      KineticRiesz.Impl.LaneD.LocalCont.sol_mono hf le_rfl (by linarith)
    have hH : IsJC (kinF κ F) := (kinF_bdd hF (fun j => ⟨Cs j, hFb j⟩) κ).isJC
    have hbd := kinF_hasDerivBounds hF hFb hκ1.le
    obtain ⟨Y, hY⟩ := exists_gflow hH hbd
    have hKex := fun c' : ℝ => exists_gflow (isJC_reflF hH c') (hasDerivBounds_reflF hbd c')
    choose Kf hKf using hKex
    have hrep := sol_eq_comp_inv hab' ha hb' hf hF (fun j => ⟨Cs j, hFb j⟩) hFf hY hKf
    refine ⟨f, hfab, fun f' hf' t ht => hU κ a b ha hb f' f hf' hfab t ht,
      fun t ht z _ j hj => ?_⟩
    have ht' := hsub t ht
    have htT := hTt t ht'
    have hft : f t = f₀ ∘ Kf t t := funext fun z' => hrep t ht' z'
    have hKJ := gflow_isJC (isJC_reflF hH t) (hasDerivBounds_reflF hbd t) (hKf t)
    have hKb := hCk _ (Kf t) (isJC_reflF hH t) (hasDerivBounds_reflF hbd t) (hKf t)
    have hfree : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (freeFlow (d := d) (-t)) :=
      ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).contDiff.add
        ((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).contDiff.const_smul _)).prodMk
        (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).contDiff
    have hη : ∀ p ≤ j, ‖iteratedFDeriv ℝ p (Kf t t) z -
        iteratedFDeriv ℝ p (freeFlow (-t)) z‖ ≤ |κ| * |c| := fun p hp =>
      (hc p (by omega) κ F hF hFb hκ1.le t htT (Kf t) (hKf t) z).trans
        (mul_le_mul_of_nonneg_left (le_abs_self c) (abs_nonneg κ))
    have hMb : ∀ p, 1 ≤ p → p ≤ j → ‖iteratedFDeriv ℝ p (Kf t t) z‖ ≤ Mk ∧
        ‖iteratedFDeriv ℝ p (freeFlow (-t)) z‖ ≤ Mk := fun p hp1 hp => by
      have h1 : ‖iteratedFDeriv ℝ p (Kf t t) z‖ ≤ ∑ q ∈ Finset.range (k + 1), |Ck q| :=
        (hKb p hp1 t (abs_le.1 htT) z).trans (le_sum_range_abs Ck (by omega))
      have h2 : |κ| * |c| ≤ κm * |c| := mul_le_mul_of_nonneg_right hκ1.le (abs_nonneg _)
      have h3 : 0 ≤ κm * |c| := mul_nonneg hκm0.le (abs_nonneg _)
      refine ⟨by rw [hMk]; linarith, ?_⟩
      have h4 : ‖iteratedFDeriv ℝ p (freeFlow (-t)) z‖ ≤ ‖iteratedFDeriv ℝ p (Kf t t) z‖ +
          ‖iteratedFDeriv ℝ p (Kf t t) z - iteratedFDeriv ℝ p (freeFlow (-t)) z‖ := by
        have := norm_sub_le (iteratedFDeriv ℝ p (Kf t t) z)
          (iteratedFDeriv ℝ p (Kf t t) z - iteratedFDeriv ℝ p (freeFlow (-t)) z)
        rwa [sub_sub_cancel] at this
      have h5 := hη p hp
      rw [hMk]; linarith
    have h := norm_iteratedFDeriv_comp_sub_le hf₀s (hKJ.1 t) hfree j hMk0
      (fun l hl y => hGb l (by omega) y) z hMb hη
    rw [hft, show (fun z' => f₀ (freeFlow (-t) z')) = f₀ ∘ freeFlow (-t) from rfl]
    have hsum : (Fintype.card (OrderedFinpartition j) : ℝ) *
        (Gb * j * (Mk + 1) ^ j + Gb * (Mk + 1) ^ j) ≤ R := by
      rw [hR]
      exact Finset.single_le_sum (f := fun j : ℕ => (Fintype.card (OrderedFinpartition j) : ℝ) *
        (Gb * j * (Mk + 1) ^ j + Gb * (Mk + 1) ^ j)) (fun i _ => hRt i)
        (Finset.mem_range.2 (by omega))
    have hκc : 0 ≤ |κ| * |c| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    calc _ ≤ _ := h
      _ = (Fintype.card (OrderedFinpartition j) : ℝ) *
          (Gb * j * (Mk + 1) ^ j + Gb * (Mk + 1) ^ j) * (|κ| * |c|) := by ring
      _ ≤ R * (|κ| * |c|) := mul_le_mul_of_nonneg_right hsum hκc
      _ = |κ| * (R * |c|) := by ring
      _ ≤ |κ| * (R * |c| + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg κ)
      _ < ε := hκ2

end KineticRiesz.Impl.LaneD.LocalKappa
