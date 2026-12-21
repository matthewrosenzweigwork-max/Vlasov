module

public import KineticRiesz.Impl.LaneO.Packet.GlobalInverseFdB
public import KineticRiesz.Impl.LaneO.Packet.GlobalInverseSmooth
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Lane O checked helper: lem:packet S-E1, part B and the statement `global_inverse`
Author: worker-O (Claude Sonnet 5.5), 2026-12-15. Integration owner: H. Reviewer: C.
Statement of record: Workers/H/notes/P12_P16_SPLIT.txt, item S-E1 (amended sha c81ea916…), with the amended `CkB`
(smoothness is part of `CkB`), source l.7373-7386 ("Its derivatives of positive orders through `m-1` are uniformly bounded").
Route (the plan's: contraction + implicit differentiation + Faà di Bruno): with `V = W - τ⁻¹(y - ξ)` the inverse identity gives
`V = -τ⁻¹ e ∘ U`, `U(ξ,y) = (ξ, W(ξ,y))`, `e = Φ - (ξ + τ w)`. The top-order Faà di Bruno bound (affine in the top order of `U`,
`GlobalInverseFdB`) and `‖D^j e‖ ≤ ε ≤ ε₀(m)` give, pointwise, `‖D^j V‖ ≤ ½‖D^j V‖ + C(lower orders)`; strong induction on `j`.
No frozen statement. Constants depend on `m` only (not on `d`, `τ`, `ε`, `Φ`). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneO.Packet

open Set Filter Topology KineticRiesz

variable {d : ℕ}

/-- Iterated derivatives of order `≥ 2` of a continuous linear map vanish. -/
theorem iteratedFDeriv_clm_add_two {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (a : ℕ) (x : E) :
    iteratedFDeriv ℝ (a + 2) (fun q => L q) x = 0 := by
  have h1 : fderiv ℝ (fun q => L q) = fun _ => L := funext fun q => L.fderiv
  rw [iteratedFDeriv_succ_eq_comp_right]
  simp only [Function.comp_apply, h1, iteratedFDeriv_succ_const]
  exact (continuousMultilinearCurryRightEquiv' ℝ (a + 1) E F).symm.map_zero

/-- Derivatives of `U = (ξ, W)` against those of `V = W - τ⁻¹ (y - ξ)`. -/
theorem norm_iteratedFDeriv_U_le {τ : ℝ} (hτ : 1 / 2 ≤ τ) {n : ℕ} {W : Phase d → Pos d}
    (hW : ContDiff ℝ (n : WithTop ℕ∞) W) (q : Phase d) :
    (1 ≤ n → ‖iteratedFDeriv ℝ 1 (fun q : Phase d => (q.1, W q)) q‖ ≤
        4 + ‖iteratedFDeriv ℝ 1 (fun q : Phase d => W q - τ⁻¹ • (q.2 - q.1)) q‖) ∧
    (∀ i, 2 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i (fun q : Phase d => (q.1, W q)) q‖ ≤
        ‖iteratedFDeriv ℝ i (fun q : Phase d => W q - τ⁻¹ • (q.2 - q.1)) q‖) := by
  have hτ0 : 0 < τ := by linarith
  let Lin : Phase d →L[ℝ] Phase d := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).prod
    (τ⁻¹ • (ContinuousLinearMap.snd ℝ (Pos d) (Pos d) - ContinuousLinearMap.fst ℝ (Pos d) (Pos d)))
  have hLin : ∀ x, Lin x = (x.1, τ⁻¹ • (x.2 - x.1)) := fun x => by simp [Lin]
  let V : Phase d → Pos d := fun q => W q - τ⁻¹ • (q.2 - q.1)
  have hVc : ContDiff ℝ (n : WithTop ℕ∞) V :=
    hW.sub (ContDiff.const_smul τ⁻¹ (contDiff_snd.sub contDiff_fst))
  let inr' : Pos d →L[ℝ] Phase d := ContinuousLinearMap.inr ℝ (Pos d) (Pos d)
  have hU : (fun q : Phase d => (q.1, W q)) = (fun q => Lin q) + (inr' ∘ V) := by
    funext x
    simp only [Pi.add_apply, Function.comp_apply, hLin, V, inr', ContinuousLinearMap.inr_apply]
    refine Prod.ext (by simp) ?_
    simp
  have hLinnorm : ‖Lin‖ ≤ 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
    rw [hLin, Prod.norm_def]
    refine max_le ?_ ?_
    · have := norm_fst_le x; linarith [norm_nonneg x]
    · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hτ0]
      have h1 : τ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hτ0 (by norm_num)]; linarith
      have h2 : ‖x.2 - x.1‖ ≤ 2 * ‖x‖ := by
        calc ‖x.2 - x.1‖ ≤ ‖x.2‖ + ‖x.1‖ := norm_sub_le _ _
          _ ≤ ‖x‖ + ‖x‖ := add_le_add (norm_snd_le x) (norm_fst_le x)
          _ = 2 * ‖x‖ := by ring
      calc τ⁻¹ * ‖x.2 - x.1‖ ≤ 2 * (2 * ‖x‖) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
        _ = 4 * ‖x‖ := by ring
  have hinr : ‖inr'‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ (Pos d) (Pos d)
  have hsplit : ∀ i : ℕ, i ≤ n → iteratedFDeriv ℝ i (fun q : Phase d => (q.1, W q)) q =
      iteratedFDeriv ℝ i (fun q => Lin q) q + iteratedFDeriv ℝ i (inr' ∘ V) q := by
    intro i hi
    have hi' : (i : WithTop ℕ∞) ≤ n := by exact_mod_cast hi
    have hVi : ContDiffAt ℝ (i : WithTop ℕ∞) V q := hVc.contDiffAt.of_le hi'
    rw [hU]
    exact iteratedFDeriv_add_apply Lin.contDiff.contDiffAt (inr'.contDiff.contDiffAt.comp q hVi)
  have hinrle : ∀ i : ℕ, i ≤ n → ‖iteratedFDeriv ℝ i (inr' ∘ V) q‖ ≤ ‖iteratedFDeriv ℝ i V q‖ := by
    intro i hi
    have hi' : (i : WithTop ℕ∞) ≤ n := by exact_mod_cast hi
    have hVi : ContDiffAt ℝ (i : WithTop ℕ∞) V q := hVc.contDiffAt.of_le hi'
    have h := inr'.norm_iteratedFDeriv_comp_left hVi (le_refl (i : WithTop ℕ∞))
    exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hinr)
  refine ⟨fun h1n => ?_, fun i hi2 hin => ?_⟩
  · rw [hsplit 1 h1n]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hinrle 1 h1n))
    rw [norm_iteratedFDeriv_one, Lin.fderiv]
    exact hLinnorm
  · rw [hsplit i hin]
    obtain ⟨a, rfl⟩ : ∃ a, i = a + 2 := ⟨i - 2, by omega⟩
    rw [iteratedFDeriv_clm_add_two, zero_add]
    exact hinrle _ hin

/-- The inverse identity: `V = -τ⁻¹ (e ∘ U)` with `U = (ξ, W)`. -/
theorem norm_iteratedFDeriv_V_le {τ : ℝ} (hτ : 1 / 2 ≤ τ) {n : ℕ} {e W : Phase d → Pos d}
    (he : ContDiff ℝ (n : WithTop ℕ∞) e) (hW : ContDiff ℝ (n : WithTop ℕ∞) W)
    (hinv : ∀ q : Phase d, q.1 + τ • W q + e (q.1, W q) = q.2) {i : ℕ} (hi : i ≤ n) (q : Phase d) :
    ‖iteratedFDeriv ℝ i (fun q : Phase d => W q - τ⁻¹ • (q.2 - q.1)) q‖ ≤
      2 * ‖iteratedFDeriv ℝ i (e ∘ fun q : Phase d => (q.1, W q)) q‖ := by
  have hτ0 : 0 < τ := by linarith
  have hid : ∀ q : Phase d, W q - τ⁻¹ • (q.2 - q.1) = (-τ⁻¹) • e (q.1, W q) := by
    intro q
    have h1 : τ • W q = q.2 - q.1 - e (q.1, W q) := by
      have := hinv q
      rw [← this]; abel
    calc W q - τ⁻¹ • (q.2 - q.1) = τ⁻¹ • (τ • W q) - τ⁻¹ • (q.2 - q.1) := by
          rw [inv_smul_smul₀ hτ0.ne']
      _ = τ⁻¹ • (τ • W q - (q.2 - q.1)) := (smul_sub _ _ _).symm
      _ = τ⁻¹ • (-(e (q.1, W q))) := by rw [h1]; congr 1; abel
      _ = (-τ⁻¹) • e (q.1, W q) := by rw [smul_neg, neg_smul]
  have hfun : (fun q : Phase d => W q - τ⁻¹ • (q.2 - q.1)) =
      fun q => (-τ⁻¹) • (e ∘ fun q : Phase d => (q.1, W q)) q := funext hid
  have hU : ContDiff ℝ (n : WithTop ℕ∞) (fun q : Phase d => (q.1, W q)) := contDiff_fst.prodMk hW
  have hi' : (i : WithTop ℕ∞) ≤ n := by exact_mod_cast hi
  have hcd : ContDiffAt ℝ (i : WithTop ℕ∞) (e ∘ fun q : Phase d => (q.1, W q)) q :=
    (he.comp hU).contDiffAt.of_le hi'
  rw [hfun, iteratedFDeriv_const_smul_apply' hcd, norm_smul, norm_neg, norm_inv, Real.norm_eq_abs,
    abs_of_pos hτ0]
  have h1 : τ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hτ0 (by norm_num)]; linarith
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- Numerical consequences of `ε ≤ ε₀`. -/
theorem eps_facts {N : ℕ} {ε : ℝ} (hε : ε ≤ 1 / (16 * ((N : ℝ) + 1))) (hε0 : 0 ≤ ε) :
    ε ≤ 1 / 16 ∧ (N : ℝ) * ε ≤ 1 / 16 := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h : 16 * ((N : ℝ) + 1) * ε ≤ 1 := by
    have hp : 0 < 16 * ((N : ℝ) + 1) := by positivity
    rw [le_div_iff₀ hp] at hε
    linarith
  constructor <;> nlinarith

/-- **Bounds on the derivatives of `V = W - τ⁻¹ (y - ξ)`**, by strong induction on the order,
with constants depending only on `n` and `N` (a bound for the numbers of ordered finpartitions up to order `n`). -/
theorem bound_aux {n N : ℕ} (hn : 1 ≤ n) (hN : ∀ j ≤ n, Fintype.card (OrderedFinpartition j) ≤ N) :
    ∀ j : ℕ, 1 ≤ j → j ≤ n → ∃ B : ℝ, 0 ≤ B ∧
      ∀ {τ ε : ℝ} {e W : Phase d → Pos d}, 1 / 2 ≤ τ → ε ≤ 1 / (16 * ((N : ℝ) + 1)) →
        ContDiff ℝ (n : WithTop ℕ∞) e →
        (∀ i : ℕ, i ≤ n → ∀ p : Phase d, ‖iteratedFDeriv ℝ i e p‖ ≤ ε) →
        ContDiff ℝ (n : WithTop ℕ∞) W → (∀ q : Phase d, q.1 + τ • W q + e (q.1, W q) = q.2) →
        ∀ i : ℕ, 1 ≤ i → i ≤ j → ∀ q : Phase d,
          ‖iteratedFDeriv ℝ i (fun q : Phase d => W q - τ⁻¹ • (q.2 - q.1)) q‖ ≤ B := by
  intro j hj1
  induction j, hj1 using Nat.le_induction with
  | base =>
    intro _
    refine ⟨2, by norm_num, ?_⟩
    intro τ ε e W hτ hε he heB hW hinv i hi1 hi q
    have hi1' : i = 1 := le_antisymm hi hi1
    subst hi1'
    have hε0 : 0 ≤ ε := (norm_nonneg _).trans (heB 0 (Nat.zero_le _) 0)
    obtain ⟨hε16, -⟩ := eps_facts hε hε0
    have hUc : ContDiff ℝ (n : WithTop ℕ∞) (fun q : Phase d => (q.1, W q)) := contDiff_fst.prodMk hW
    have h1 := norm_iteratedFDeriv_V_le hτ he hW hinv (le_refl 1 |>.trans hn) q
    have h2 := norm_iteratedFDeriv_comp_le he hUc (n := 1) (by exact_mod_cast hn) q (C := ε)
      (D := ‖iteratedFDeriv ℝ 1 (fun q : Phase d => (q.1, W q)) q‖)
      (fun i hi => heB i (hi.trans hn) _) (fun i hi1 hi => by
        have : i = 1 := le_antisymm hi hi1
        subst this; simp)
    have h3 := (norm_iteratedFDeriv_U_le hτ hW q).1 hn
    simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at h2
    set h := ‖iteratedFDeriv ℝ 1 (fun q : Phase d => W q - τ⁻¹ • (q.2 - q.1)) q‖ with hh
    set u := ‖iteratedFDeriv ℝ 1 (fun q : Phase d => (q.1, W q)) q‖ with hu
    have hu0 : 0 ≤ u := norm_nonneg _
    have hh0 : 0 ≤ h := norm_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hε16 hu0]
  | succ j hj ih =>
    intro hjn
    obtain ⟨B, hB0, hB⟩ := ih (by omega)
    set D0 : ℝ := max 1 (B + 4) with hD0
    have hD01 : 1 ≤ D0 := le_max_left _ _
    have hD0B : B + 4 ≤ D0 := le_max_right _ _
    refine ⟨max B (D0 ^ (j + 1)), (hB0.trans (le_max_left _ _)), ?_⟩
    intro τ ε e W hτ hε he heB hW hinv i hi1 hi q
    rcases Nat.lt_or_ge j i with hij | hij
    · -- the top order `i = j + 1`
      have hik : i = j + 1 := by omega
      subst hik
      refine le_trans ?_ (le_max_right _ _)
      have hε0 : 0 ≤ ε := (norm_nonneg _).trans (heB 0 (Nat.zero_le _) 0)
      obtain ⟨-, hNε⟩ := eps_facts hε hε0
      have hk2 : 2 ≤ j + 1 := by omega
      have hkn : j + 1 ≤ n := hjn
      have hUc : ContDiff ℝ (n : WithTop ℕ∞) (fun q : Phase d => (q.1, W q)) :=
        contDiff_fst.prodMk hW
      have hi' : ((j + 1 : ℕ) : WithTop ℕ∞) ≤ n := by exact_mod_cast hkn
      have hV := norm_iteratedFDeriv_V_le hτ he hW hinv hkn q
      have hU := norm_iteratedFDeriv_U_le hτ hW q
      have hlow : ∀ l : ℕ, 1 ≤ l → l < j + 1 →
          ‖iteratedFDeriv ℝ l (fun q : Phase d => (q.1, W q)) q‖ ≤ D0 ^ l := by
        intro l hl1 hl
        have hVl := hB hτ hε he heB hW hinv l hl1 (by omega) q
        have hle : ‖iteratedFDeriv ℝ l (fun q : Phase d => (q.1, W q)) q‖ ≤ D0 := by
          rcases Nat.eq_or_lt_of_le hl1 with h1 | h2
          · subst h1
            have := hU.1 hn
            linarith
          · have := hU.2 l h2 (by omega)
            linarith
        exact hle.trans (le_self_pow₀ hD01 (by omega))
      set h' := ‖iteratedFDeriv ℝ (j + 1) (fun q : Phase d => W q - τ⁻¹ • (q.2 - q.1)) q‖ with hh'
      have hh'0 : 0 ≤ h' := norm_nonneg _
      have hfn : ‖iteratedFDeriv ℝ (j + 1) (fun q : Phase d => (q.1, W q)) q‖ ≤ D0 ^ (j + 1) + h' := by
        have := hU.2 (j + 1) hk2 hkn
        have : 0 ≤ D0 ^ (j + 1) := by positivity
        linarith
      have hfd := norm_iteratedFDeriv_comp_le_top_of_contDiffAt (g := e)
        (f := fun q : Phase d => (q.1, W q)) hk2 q
        (he.contDiffAt.of_le hi') (hUc.contDiffAt.of_le hi') (C := ε) (D := D0) (h := 0) (h' := h')
        hε0 (by linarith) le_rfl hh'0
        (fun l hl => heB l (by omega) _) (by rw [add_zero]; exact heB _ hkn _)
        hlow hfn
      have hc : (Fintype.card (OrderedFinpartition (j + 1)) : ℝ) * ε ≤ 1 / 16 := by
        have hcN : (Fintype.card (OrderedFinpartition (j + 1)) : ℝ) ≤ N := by exact_mod_cast hN _ hkn
        calc (Fintype.card (OrderedFinpartition (j + 1)) : ℝ) * ε ≤ N * ε :=
              mul_le_mul_of_nonneg_right hcN hε0
          _ ≤ 1 / 16 := hNε
      set c : ℝ := (Fintype.card (OrderedFinpartition (j + 1)) : ℝ) with hcdef
      have hDpos : 0 ≤ D0 ^ (j + 1) := by positivity
      have hexp : c * (ε * D0 ^ (j + 1) + D0 ^ (j + 1) * 0 + ε * h') = (c * ε) * (D0 ^ (j + 1) + h') := by ring
      rw [hexp] at hfd
      have hbound : (c * ε) * (D0 ^ (j + 1) + h') ≤ (1 / 16) * (D0 ^ (j + 1) + h') :=
        mul_le_mul_of_nonneg_right hc (by linarith)
      linarith
    · -- orders `i ≤ j`: induction hypothesis
      refine le_trans ?_ (le_max_left _ _)
      exact hB hτ hε he heB hW hinv i hi1 hij q

/-- **S-E1 `global_inverse`** (plan statement, amended `CkB`). For `m ≥ 2` there are `ε₀ > 0` and `K` (depending only
on `m`) such that: if `1/2 ≤ τ < 1`, `ε ≤ ε₀` and `Φ - (ξ + τ w)` has `CkB (m-1) ε` (it is `C^(m-1)` with all
derivatives of orders `0 … m-1` bounded by `ε`), then every `w ↦ Φ(ξ,w)` is a bijection `E → E`, whose inverse `W(ξ,y)` is
jointly `C^(m-1)`, and `W - (y - ξ)/τ` has `CkB (m-1) K` for orders `≥ 1` (it is `C^(m-1)` with derivatives of
orders `1 … m-1` bounded by `K`). (`Φ` is `C^(m-1)` because `Φ - (ξ + τ w)` is; `τ < 1` is not needed.) -/
theorem global_inverse (m : ℕ) (hm : 2 ≤ m) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ (τ ε : ℝ), 1 / 2 ≤ τ → τ < 1 → ε ≤ ε₀ → ∀ Φ : Phase d → Pos d,
        ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (fun p : Phase d => Φ p - (p.1 + τ • p.2)) →
        (∀ j : ℕ, j ≤ m - 1 → ∀ p : Phase d,
          ‖iteratedFDeriv ℝ j (fun p : Phase d => Φ p - (p.1 + τ • p.2)) p‖ ≤ ε) →
        ∃ W : Phase d → Pos d,
          (∀ ξ : Pos d, Function.Bijective fun w : Pos d => Φ (ξ, w)) ∧
          (∀ ξ w : Pos d, W (ξ, Φ (ξ, w)) = w) ∧ (∀ ξ y : Pos d, Φ (ξ, W (ξ, y)) = y) ∧
          ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) W ∧
          ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (fun p : Phase d => W p - τ⁻¹ • (p.2 - p.1)) ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → ∀ p : Phase d,
            ‖iteratedFDeriv ℝ j (fun p : Phase d => W p - τ⁻¹ • (p.2 - p.1)) p‖ ≤ K := by
  obtain ⟨n, hnm⟩ : ∃ n : ℕ, n = m - 1 := ⟨_, rfl⟩
  rw [← hnm]
  have hn : 1 ≤ n := by omega
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ j ≤ n, Fintype.card (OrderedFinpartition j) ≤ N :=
    ⟨(Finset.range (n + 1)).sup fun j => Fintype.card (OrderedFinpartition j), fun j hj =>
      Finset.le_sup (f := fun j => Fintype.card (OrderedFinpartition j))
        (Finset.mem_range.2 (Nat.lt_succ_of_le hj))⟩
  obtain ⟨B, hB0, hB⟩ := bound_aux (d := d) hn hN n hn le_rfl
  refine ⟨1 / (16 * ((N : ℝ) + 1)), by positivity, B, hB0, ?_⟩
  intro τ ε hτ _hτ1 hε Φ hecd heB
  have heB' : ∀ i : ℕ, i ≤ n → ∀ p : Phase d,
      ‖iteratedFDeriv ℝ i (fun p : Phase d => Φ p - (p.1 + τ • p.2)) p‖ ≤ ε := heB
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (heB' 0 (Nat.zero_le _) 0)
  have hε4 : ε ≤ 1 / 4 := by
    have := (eps_facts hε hε0).1
    linarith
  obtain ⟨W, hWc, hW1, hW2⟩ := exists_inverse_contDiff hn hτ hε4 hecd (fun p => heB' 1 hn p)
  have hΦe : ∀ ξ w : Pos d, ξ + τ • w + (Φ (ξ, w) - ((ξ, w).1 + τ • (ξ, w).2)) = Φ (ξ, w) :=
    fun ξ w => by simp
  have hright : ∀ ξ y : Pos d, Φ (ξ, W (ξ, y)) = y := fun ξ y => by
    have := hW1 ξ y
    rwa [hΦe] at this
  have hleft : ∀ ξ w : Pos d, W (ξ, Φ (ξ, w)) = w := fun ξ w => by
    have := hW2 ξ w
    rwa [hΦe] at this
  refine ⟨W, fun ξ => ⟨fun a b hab => ?_, fun y => ⟨W (ξ, y), hright ξ y⟩⟩, hleft, hright, hWc,
    hWc.sub (ContDiff.const_smul τ⁻¹ (contDiff_snd.sub contDiff_fst)), ?_⟩
  · have := congrArg (fun y => W (ξ, y)) hab
    simpa only [hleft] using this
  · intro j hj1 hj p
    exact hB hτ hε hecd heB' hWc (fun q => hW1 q.1 q.2) j hj1 hj p

end KineticRiesz.Impl.LaneO.Packet
