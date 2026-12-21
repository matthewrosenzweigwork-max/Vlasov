module

public import KineticRiesz.Impl.LaneD.FivRepDefs
public import KineticRiesz.Impl.LaneG.FailFiv5Chart
public import KineticRiesz.Impl.LaneG.FailFiv5DefsA
public import KineticRiesz.Impl.LaneD.PairI1M0
public import KineticRiesz.Impl.LaneG.I1C2Psi
public import KineticRiesz.Impl.LaneG.FailEntInternal

set_option autoImplicit false

/-!
# th:failure (iv), Fiv5 node 5g: [B2] identification (REP_SPLIT c74a0b96, source l.6510-6528, 6646-6650)

For `z` in the restricted chart set `fiv5SIn`, the selected endpoint phases of `failMix` at the central configuration
`centCfg lam n (chartOmega lam hd l σ ρ pr z)` equal `selOut σ (fiv5Out lam 1000 hkn hk l σ ρ pr (patOf hd pat) z)`.

Content of the proof:
* `rep_B2_pairCentral`: `pairCentral 0 lam (grpSize d * n) (qParam 0 κ) = Ψ lam (2n) κ 0` on the domain
  (`pairCentral_qParam0` for the orbit, `Psi_spec` for its uniqueness, `grpSize d = 2`);
* `rep_B2_cent`: `castCfg (grpSize d * n = 2n) (centCfg …) = chartZ …` (the group data of the chart are the central
  configuration `grpConfig` of the chart; domain of every pair parameter comes from membership in `K`);
* `rep_B2_exactFlowAt_cast`, `rep_B2_endPt`: the endpoint map of `failMix` at `s = 0` is the chart endpoint through
  `endS σ`, using `δ.H = 1000` (the `s = 0` scale clause of `IsFailData`);
* `rep_B2_idx_lt`, `rep_B2_idx_ge`, `selOut_apply_*`: the label bookkeeping (member pattern `patOf`).
The statement `rep_B2` is the [B2] block of REP_SPLIT, byte for byte (script `Workers/T/tools/assemble_B2.py`).
Nothing about `K` beyond the hypothesis `∀ κ ∈ K, IsPairParamDomain 0 κ` and nothing about `ρ₄`, `r` is used.
Author T; reviewer B.
-/

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.Fiv5

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
  KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal

variable {d : ℕ}

/-- The central internal phase of a pair in the group convention: `pairCentral (qParam κ) = Ψ κ 0`
(`pairCentral_qParam0` and the uniqueness half of `Psi_spec`), with `grpSize d = 2`. -/
theorem rep_B2_pairCentral {lam : ℝ} (hlam : 0 < lam) (hd : 2 ≤ d) {n : ℕ} (hn : 0 < n) {κ : PairParam d}
    (hκ : IsPairParamDomain 0 κ) :
    pairCentral 0 lam (grpSize d * n) (PairInverse.qParam 0 κ) =
      KineticRiesz.Impl.LaneG.I1C2.Psi lam (2 * n) κ 0 := by
  have hN : 0 < grpSize d * n := Nat.mul_pos (by rw [grpSize_two hd]; norm_num) hn
  obtain ⟨w, hw, hcw⟩ := PairI1M0.pairCentral_qParam0 hlam hN hκ
  have hww := (KineticRiesz.Impl.LaneG.I1C2.Psi_spec hlam hN hκ).2 w hw
  rw [hcw, hww, grpSize_two hd]

theorem rep_B2_castCfg_grpConfig {m m' n : ℕ} (hm : m = m') (C P : Fin n → Pos d)
    (w : Fin n → ℝ → Config d m) (t : ℝ) :
    castCfg (by rw [hm]) (grpConfig C P w t) = grpConfig C P (fun i s => castCfg hm (w i s)) t := by
  subst hm
  funext j
  simp [castCfg, grpConfig]

theorem rep_B2_grpConfig_congr {m n : ℕ} (C P : Fin n → Pos d) (w w' : Fin n → ℝ → Config d m) (t : ℝ)
    (h : ∀ i, w i t = w' i t) : grpConfig C P w t = grpConfig C P w' t := by
  funext j
  simp [grpConfig, h]

theorem rep_B2_exactFlowAt_cast {N N' : ℕ} (hN : N = N') (s lam a b t : ℝ) (Z : Config d N) (j : Fin N) :
    exactFlowAt (odeField (d := d) (N := N) s lam) a b t Z j =
      exactFlowAt (odeField (d := d) (N := N') s lam) a b t (castCfg hN Z) (Fin.cast hN j) := by
  subst hN
  rfl


theorem rep_B2_cent (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam) {n k : ℕ} (hk : 2 ≤ k) (l : Fin n) (σ : ℝ)
    (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) {K : Set (PairParam d)}
    (hK : ∀ κ ∈ K, IsPairParamDomain 0 κ) {R δa : ℝ} {z : Fiv5In d k}
    (hz : z ∈ fiv5SIn hk l σ ρ pr K R δa) :
    castCfg (by rw [grpSize_two hd]) (centCfg lam n (chartOmega lam hd l σ ρ pr z)) =
      chartZ lam l σ ρ pr z := by
  have hn : 0 < n := Fin.pos l
  obtain ⟨-, -, hρK, -, -, -, hchart, -⟩ := hz
  unfold centCfg chartZ
  rw [rep_B2_castCfg_grpConfig (grpSize_two hd)]
  refine rep_B2_grpConfig_congr _ _ _ _ _ (fun i => ?_)
  show castCfg _ (groupOrbitOf _ _ (chartOmega lam hd l σ ρ pr z i).2 0) = chartX lam σ ρ pr z i
  rw [groupOrbitOf_zero]
  unfold chartOmega chartX
  dsimp only
  rw [castCfg_castCfg]
  split_ifs with hi
  · exact rep_B2_pairCentral hlam hd hn (hK _ hchart)
  · exact rep_B2_pairCentral hlam hd hn (hK _ (hρK i (by omega)))

theorem endS_one (v : Pos d) : endS d 1 v = srcS d v := by simp [endS]

theorem endS_neg_one (v : Pos d) : endS d (-1) v = v := by
  have h : ¬ ((-1 : ℝ) = 1) := by norm_num
  simp [endS, h]

theorem rep_B2_endPt (hd : 2 ≤ d) (δ : FailData d) (hH : δ.H = 1000) (lam : ℝ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (n : ℕ) (Z : Config d (grpSize d * n)) (j : Fin (grpSize d * n)) :
    endPt δ lam σ n Z j =
      (endS d σ (exactFlowAt (odeField (d := d) (N := 2 * n) 0 lam) (-stepH 1000 (2 * n)) (stepH 1000 (2 * n))
          (σ * stepH 1000 (2 * n)) (castCfg (by rw [grpSize_two hd]) Z) (Fin.cast (by rw [grpSize_two hd]) j)).1,
        endS d σ (exactFlowAt (odeField (d := d) (N := 2 * n) 0 lam) (-stepH 1000 (2 * n)) (stepH 1000 (2 * n))
          (σ * stepH 1000 (2 * n)) (castCfg (by rw [grpSize_two hd]) Z) (Fin.cast (by rw [grpSize_two hd]) j)).2) := by
  have e : stepH δ.H (grpSize d * n) = stepH 1000 (2 * n) := by rw [hH, grpSize_two hd]
  rcases hσ with rfl | rfl
  · simp only [endPt, ite_true, endS_one, one_mul]
    rw [e, rep_B2_exactFlowAt_cast (show grpSize d * n = 2 * n by rw [grpSize_two hd])]
  · simp only [endPt, show ¬ ((-1 : ℝ) = 1) by norm_num, ite_false, endS_neg_one, neg_one_mul]
    rw [e, rep_B2_exactFlowAt_cast (show grpSize d * n = 2 * n by rw [grpSize_two hd])]

theorem rep_B2_idx_lt (hd : 2 ≤ d) {n k : ℕ} (hkn : k ≤ n) (pat : Fin k → Fin (grpSize d)) (i : Fin k)
    (hi : i.val < 2) :
    Fin.cast (by rw [grpSize_two hd]) (onePairIdxA (two_le_grpSize d) hkn pat i) =
      finProdFinEquiv ((⟨i.val, hi⟩ : Fin 2), (⟨0, by have := i.isLt; omega⟩ : Fin n)) := by
  apply Fin.ext
  simp [onePairIdxA, hi, finProdFinEquiv]

theorem rep_B2_idx_ge (hd : 2 ≤ d) {n k : ℕ} (hkn : k ≤ n) (pat : Fin k → Fin (grpSize d)) (j : Fin (k - 2)) :
    Fin.cast (by rw [grpSize_two hd]) (onePairIdxA (two_le_grpSize d) hkn pat ⟨j.val + 2, by omega⟩) =
      finProdFinEquiv (patOf hd pat j, (⟨j.val + 1, by omega⟩ : Fin n)) := by
  apply Fin.ext
  simp [onePairIdxA, patOf, finProdFinEquiv]


theorem selOut_apply_zero (σ : ℝ) {k : ℕ} (o : Fiv5Out d k) (i : Fin k) (h : i.val = 0) :
    selOut σ o i = (endS d σ (o.1.1 + o.2.2.2), endS d σ (o.1.2 + o.2.2.1)) := by
  simp [selOut, h]

theorem selOut_apply_one (σ : ℝ) {k : ℕ} (o : Fiv5Out d k) (i : Fin k) (h : i.val = 1) :
    selOut σ o i = (endS d σ (o.1.1 - o.2.2.2), endS d σ (o.1.2 - o.2.2.1)) := by
  simp [selOut, h]

theorem selOut_apply_ge (σ : ℝ) {k : ℕ} (o : Fiv5Out d k) (j : Fin (k - 2)) :
    selOut σ o ⟨j.val + 2, by omega⟩ = (endS d σ (o.2.1 j).1, endS d σ (o.2.1 j).2) := by
  simp [selOut]


theorem rep_B2 (d : ℕ) (δ : FailData d) :
  ∀ hd : 2 ≤ d, IsFailData d 0 δ → ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, ∀ hk : 2 ≤ k,
  ∀ K : Set (PairParam d), (∀ κ ∈ K, IsPairParamDomain 0 κ) → ∀ R δa : ℝ,
  ∀ (n : ℕ) (hkn : k ≤ n) (l : Fin n), k - 1 ≤ l.val → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (pat : Fin k → Fin (grpSize d)),
    ∀ z ∈ fiv5SIn hk l σ ρ pr K R δa,
      (fun i : Fin k => endPt δ lam σ n (centCfg lam n (chartOmega lam hd l σ ρ pr z))
          (onePairIdxA (two_le_grpSize d) hkn pat i)) =
        selOut σ (fiv5Out lam 1000 hkn hk l σ ρ pr (patOf hd pat) z) := by
  intro hd hδ lam hlam k hk K hK R δa n hkn l hl σ hσ ρ pr pat z hz
  have hH : δ.H = 1000 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hDH⟩ := hδ
    exact (hDH rfl).2
  have hc := rep_B2_cent hd hlam hk l σ ρ pr hK hz
  funext i
  rw [rep_B2_endPt hd δ hH lam hσ n, hc]
  show (endS d σ (chartEnd lam 1000 l σ ρ pr z (Fin.cast _ (onePairIdxA (two_le_grpSize d) hkn pat i))).1,
    endS d σ (chartEnd lam 1000 l σ ρ pr z (Fin.cast _ (onePairIdxA (two_le_grpSize d) hkn pat i))).2) = _
  by_cases hi : i.val < 2
  · rw [rep_B2_idx_lt hd hkn pat i hi]
    by_cases hi0 : i.val = 0
    · have h0 : (⟨i.val, hi⟩ : Fin 2) = 0 := Fin.ext hi0
      rw [h0, selOut_apply_zero σ _ i hi0]
      simp only [fiv5Out]
      refine Prod.ext ?_ ?_
      · show endS d σ _ = endS d σ _
        congr 1
        module
      · show endS d σ _ = endS d σ _
        congr 1
        module
    · have hi1 : i.val = 1 := by omega
      have h1 : (⟨i.val, hi⟩ : Fin 2) = 1 := Fin.ext (by simpa using hi1)
      rw [h1, selOut_apply_one σ _ i hi1]
      simp only [fiv5Out]
      refine Prod.ext ?_ ?_
      · show endS d σ _ = endS d σ _
        congr 1
        module
      · show endS d σ _ = endS d σ _
        congr 1
        module
  · obtain ⟨j, hij⟩ : ∃ j : Fin (k - 2), i.val = j.val + 2 :=
      ⟨⟨i.val - 2, by have := i.isLt; omega⟩, by simp only; omega⟩
    have hi' : i = ⟨j.val + 2, by omega⟩ := Fin.ext hij
    rw [hi', rep_B2_idx_ge hd hkn pat j, selOut_apply_ge σ _ j]
    rfl

end KineticRiesz.Impl.LaneD.Fiv5
