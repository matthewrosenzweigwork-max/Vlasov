module

public import KineticRiesz.Impl.LaneC.FailIII.Endpoint

/-!
# th:failure (iii), node Fiii5 (part 5c (β)): closeness of the endpoint to `(C, P + u)` (pairs)

Source l.6346-6352 ("the endpoint phases are `(C_i + O(h), P_i + u_{a_i} + o(1))` uniformly, by
eq:tails and eq:motion"), with the SEALED `lem_perturb` (eq:motion) and the pair tails
(`pairOrbit_tails_pos`, `pairOrbit_tails_log`); same pattern as `endpoint_pair` (Fiii4 part 4b).

`endpoint_close_pair` (deterministic, carrier `2 * n`): for every `ε > 0` and bound `RP` on the boosts,
eventually in `n`, for every allowed configuration with `‖P i‖ ≤ RP` whose isolated pair orbits have
parameters in the compact `K`, member `a` of group `i` of the exact motion has at `∓h` position within
`ε` of `C i` and velocity within `ε` of `P i + pairSgn a • k.1 • n∓` (`pairSgn 0 = 1`, `pairSgn 1 = -1`).

Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure

variable {d : ℕ}

/-- The sign of member `a` of a pair (member `1` is the reflection of member `0`). -/
@[expose] def pairSgn (a : Fin 2) : ℝ := if a = 0 then 1 else -1

theorem abs_pairSgn (a : Fin 2) : |pairSgn a| = 1 := by
  unfold pairSgn; split_ifs <;> simp

/-- Member `a` of a pair orbit is `pairSgn a` times member `0`. -/
theorem pair_member_eq {s lam : ℝ} {N : ℕ} {k : PairParam d} {w : ℝ → Config d 2}
    (hw : IsPairOrbit s lam N k w) (t : ℝ) (a : Fin 2) :
    (w t a).1 = pairSgn a • (w t 0).1 ∧ (w t a).2 = pairSgn a • (w t 0).2 := by
  fin_cases a
  · simp [pairSgn]
  · obtain ⟨h1, h2⟩ := pair_antisymm hw t
    simp [pairSgn, h1, h2]

/-- One member: closeness to `(c, p + u₀)` from the decoupled phase and the eq:motion errors. -/
theorem close_of_motion {x v c p y u u₀ : Pos d} {t h e₁ RP Y : ℝ} (ht : |t| ≤ h)
    (hx : ‖x - (c + t • p + y)‖ ≤ h * e₁) (hv : ‖v - (p + u)‖ ≤ e₁) (hp : ‖p‖ ≤ RP)
    (hy : ‖y‖ ≤ Y) (hu : ‖u - u₀‖ ≤ e₁) :
    ‖x - c‖ ≤ h * e₁ + h * RP + Y ∧ ‖v - (p + u₀)‖ ≤ e₁ + e₁ := by
  have hh : 0 ≤ h := (abs_nonneg t).trans ht
  constructor
  · have htp : ‖t • p‖ ≤ h * RP := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ht hp (norm_nonneg _) hh
    calc ‖x - c‖ = ‖(x - (c + t • p + y)) + t • p + y‖ := by congr 1; abel
      _ ≤ ‖x - (c + t • p + y)‖ + ‖t • p‖ + ‖y‖ := norm_add₃_le
      _ ≤ h * e₁ + h * RP + Y := by linarith
  · calc ‖v - (p + u₀)‖ = ‖(v - (p + u)) + (u - u₀)‖ := by congr 1; abel
      _ ≤ ‖v - (p + u)‖ + ‖u - u₀‖ := norm_add_le _ _
      _ ≤ e₁ + e₁ := by linarith

/-- Fiii5 5c (β), pairs: the endpoint phases are uniformly close to `(C i, P i + pairSgn a • k.1 • n∓)`. -/
theorem endpoint_close_pair (hd : 2 ≤ d) {s : ℝ} (hsr : (0 < s ∧ s < d) ∨ s = 0) {δ : FailData d}
    (hδ : IsFailData d s δ) {lam : ℝ} (hlam : 0 < lam) {K : Set (PairParam d)} (hK : IsCompact K)
    (hKdom : ∀ k ∈ K, IsPairParamDomain s k) (RP : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (Cc P : Fin n → Pos d) (X : Fin n → Config d 2),
      IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ 2 n Cc P →
      (∀ i, ‖P i‖ ≤ RP) →
      (∀ i, ∃ k ∈ K, ∃ w, IsPairOrbit s lam (2 * n) k w ∧ w 0 = X i) →
      ∀ (i : Fin n) (k : PairParam d), k ∈ K → (∃ w, IsPairOrbit s lam (2 * n) k w ∧ w 0 = X i) →
      ∀ a : Fin 2,
        (‖(exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)) (-stepH δ.H (2 * n))
            (grpConfig Cc P (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) 0)
              (finProdFinEquiv (a, i))).1 - Cc i‖ ≤ ε ∧
          ‖(exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)) (-stepH δ.H (2 * n))
            (grpConfig Cc P (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) 0)
              (finProdFinEquiv (a, i))).2 - (P i + pairSgn a • (k.1 • pairNMinus s k))‖ ≤ ε) ∧
        (‖(exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)) (stepH δ.H (2 * n))
            (grpConfig Cc P (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) 0)
              (finProdFinEquiv (a, i))).1 - Cc i‖ ≤ ε ∧
          ‖(exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)) (stepH δ.H (2 * n))
            (grpConfig Cc P (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) 0)
              (finProdFinEquiv (a, i))).2 - (P i + pairSgn a • (k.1 • pairNPlus s k))‖ ≤ ε) := by
  have hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := hsr.imp id (fun h => ⟨h, hd⟩)
  obtain ⟨hρC, hρP, -, -, -, -, -, -, -, -, -, -, -, hC₀, hR₀, -, h4, hDH, hDH0⟩ := hδ
  set ε₁ : ℝ := ε / 2 with hε₁def
  have hε₁ : 0 < ε₁ := by positivity
  have hd0 : (0 : ℝ) < 1 / (d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  obtain ⟨hH, hT, hrate⟩ : 0 < δ.H ∧
      (∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ w : ℝ → Config d 2, IsPairOrbit s lam N k w →
        ‖(w ((N : ℝ) ^ (-δ.H)) 0).2 - k.1 • pairNPlus s k‖ ≤ ε₁ ∧
        ‖(w (-(N : ℝ) ^ (-δ.H)) 0).2 - k.1 • pairNMinus s k‖ ≤ ε₁ ∧
        ‖((N : ℝ) ^ (-δ.H))⁻¹ • (w ((N : ℝ) ^ (-δ.H)) 0).1 - k.1 • pairNPlus s k‖ ≤ ε₁ ∧
        ‖((N : ℝ) ^ (-δ.H))⁻¹ • (w (-(N : ℝ) ^ (-δ.H)) 0).1 + k.1 • pairNMinus s k‖ ≤ ε₁) ∧
      Tendsto (fun N : ℕ => accelA d s δ.D N * stepH δ.H N) atTop (𝓝 0) := by
    rcases hsr with ⟨hs, hsd⟩ | rfl
    · obtain ⟨hD1, hDH', hH1⟩ := hDH hs
      have hD : 0 < δ.D := lt_trans hd0 hD1
      have hH : 0 < δ.H := lt_trans hD hDH'
      have hDs : δ.D * s < 1 := by
        have := lt_trans hDH' hH1
        rwa [lt_div_iff₀ hs] at this
      exact ⟨hH, (pairOrbit_tails_pos hs hlam hH hH1 hK hKdom).2.1 ε₁ hε₁,
        Impl.LaneG.Perturb.tendsto_accelA_mul_stepH hs hsd hD hDH' hDs⟩
    · obtain ⟨hD3, hH⟩ := hDH0 rfl
      refine ⟨by rw [hH]; norm_num,
        (pairOrbit_tails_log (H := δ.H) hlam (by rw [hH]; norm_num) hK hKdom).2 ε₁ hε₁, ?_⟩
      rw [hD3, hH]
      exact tendsto_accelA_mul_stepH_zero
  obtain ⟨hex, Cst, hCst, N₀, hN⟩ := (Impl.LaneG.lem_perturb d s hs').1 hd lam hlam δ.D δ.H
    ⟨hDH, hDH0⟩ δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ hρC hρP hC₀ hR₀
    (fun h0 => by obtain ⟨a, b, c, e, -⟩ := h4 h0; exact ⟨a, b, by linarith, e⟩) K hK hKdom
  obtain ⟨Pm, hPm⟩ := compact_upper hK (f := fun k : PairParam d => k.1) continuous_fst
  set Pm' : ℝ := max Pm 0
  set RP' : ℝ := max RP 0
  have hgN : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by norm_num)) tendsto_id
  have hstep : Tendsto (fun N : ℕ => stepH δ.H N) atTop (𝓝 0) := by
    unfold stepH
    exact (tendsto_rpow_neg_atTop hH).comp tendsto_natCast_atTop_atTop
  have hsmall1 : ∀ᶠ n : ℕ in atTop, Cst * (accelA d s δ.D (2 * n) * stepH δ.H (2 * n)) ≤ ε₁ := by
    have h0 : Tendsto (fun n : ℕ => Cst * (accelA d s δ.D (2 * n) * stepH δ.H (2 * n)))
        atTop (𝓝 0) := by
      simpa using (hrate.comp hgN).const_mul Cst
    exact h0.eventually (ge_mem_nhds hε₁)
  have hsmall2 : ∀ᶠ n : ℕ in atTop, stepH δ.H (2 * n) * (RP' + Pm' + 2 * ε₁) ≤ ε := by
    have h0 : Tendsto (fun n : ℕ => stepH δ.H (2 * n) * (RP' + Pm' + 2 * ε₁)) atTop (𝓝 0) := by
      simpa using (hstep.comp hgN).mul_const (RP' + Pm' + 2 * ε₁)
    exact h0.eventually (ge_mem_nhds hε)
  filter_upwards [hsmall1, hsmall2, hgN.eventually hT, eventually_ge_atTop N₀,
    eventually_gt_atTop 0] with n hn1 hn2 hTn hnN hpos
  intro Cc P X hall hP hXall i k hk hXi a
  set h := stepH δ.H (2 * n) with hhdef
  have hh : 0 < h := Real.rpow_pos_of_pos (by positivity) _
  set A := accelA d s δ.D (2 * n)
  have hA0 : 0 ≤ A := Impl.LaneG.Perturb.accelA_nonneg _
  obtain ⟨x, hx, huniq, hbound⟩ := (hN n (by omega)).1 Cc P
    (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) hall
    (fun i' => by
      obtain ⟨k', hk', w', hw', hw0'⟩ := hXall i'
      refine ⟨k', hk', ?_⟩
      rw [← hw0', groupOrbitOf_eq_of_isGroupOrbit hw'.1]
      exact hw')
  have hmI : -h ∈ Icc (-h) h := ⟨le_rfl, by linarith⟩
  have hpI : h ∈ Icc (-h) h := ⟨by linarith, le_rfl⟩
  rw [exactFlowAt_eq_of_unique hx huniq hmI, exactFlowAt_eq_of_unique hx huniq hpI]
  have hwk : IsPairOrbit s lam (2 * n) k (groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) := by
    obtain ⟨w', hw', hw0'⟩ := hXi
    rw [← hw0', groupOrbitOf_eq_of_isGroupOrbit hw'.1]
    exact hw'
  set w := groupOrbitOf s (lam / (2 * n : ℕ)) (X i) with hwdef
  have hkd := hKdom k hk
  have hkP : k.1 ≤ Pm' := (hPm k hk).trans (le_max_left _ _)
  have hk1 : 0 < k.1 := hkd.1
  obtain ⟨hTp, hTm, hTpp, hTmp⟩ := hTn k hk w hwk
  have hcast : ((2 * n : ℕ) : ℝ) ^ (-δ.H) = h := rfl
  rw [hcast] at hTp hTm hTpp hTmp
  have hnm : ‖pairNMinus s k‖ = 1 := norm_pairNMinus hkd
  have hnp : ‖pairNPlus s k‖ = 1 := norm_pairNPlus hkd
  have hym : ‖(w (-h) 0).1‖ ≤ h * (k.1 + ε₁) := by
    have := norm_le_of_scaled hh (q := -(k.1 • pairNMinus s k)) (ε := ε₁)
      (by rw [sub_neg_eq_add]; exact hTmp)
    rwa [norm_neg, norm_smul, hnm, Real.norm_eq_abs, abs_of_pos hk1, mul_one] at this
  have hyp : ‖(w h 0).1‖ ≤ h * (k.1 + ε₁) := by
    have := norm_le_of_scaled hh (ε := ε₁) hTpp
    rwa [norm_smul, hnp, Real.norm_eq_abs, abs_of_pos hk1, mul_one] at this
  have hgc : ∀ t, grpConfig Cc P (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) t
      (finProdFinEquiv (a, i)) = (Cc i + t • P i + (w t a).1, P i + (w t a).2) := by
    intro t; simp [grpConfig, hwdef]
  have hep : ∀ t ∈ Icc (-h) h, ‖(x t (finProdFinEquiv (a, i))).1 - (Cc i + t • P i + (w t a).1)‖ ≤
      h * ε₁ ∧ ‖(x t (finProdFinEquiv (a, i))).2 - (P i + (w t a).2)‖ ≤ ε₁ := by
    intro t ht
    obtain ⟨b1, b2⟩ := hbound t ht (finProdFinEquiv (a, i))
    rw [hgc t] at b1 b2
    have hA : Cst * (A * h) ≤ ε₁ := hn1
    have habs : |t| ≤ h := abs_le.2 ⟨ht.1, ht.2⟩
    constructor
    · refine b1.trans ?_
      have : t ^ 2 ≤ h * h := by
        rw [← sq_abs]; nlinarith [abs_nonneg t]
      calc Cst * t ^ 2 * A ≤ Cst * (h * h) * A := by gcongr
        _ = h * (Cst * (A * h)) := by ring
        _ ≤ h * ε₁ := mul_le_mul_of_nonneg_left hA hh.le
    · refine b2.trans ?_
      calc Cst * |t| * A ≤ Cst * h * A := by gcongr
        _ = Cst * (A * h) := by ring
        _ ≤ ε₁ := hA
  have hPi : ‖P i‖ ≤ RP' := (hP i).trans (le_max_left _ _)
  have hσ := abs_pairSgn a
  have hfin : ∀ Y : ℝ, Y ≤ h * (k.1 + ε₁) → h * ε₁ + h * RP' + Y ≤ ε := by
    intro Y hY
    have : h * (k.1 + ε₁) ≤ h * (Pm' + ε₁) := mul_le_mul_of_nonneg_left (by linarith) hh.le
    nlinarith
  have hεε : ε₁ + ε₁ = ε := by rw [hε₁def]; ring
  have hmem := pair_member_eq hwk
  have hny : ∀ t, ‖(w t a).1‖ = ‖(w t 0).1‖ := fun t => by
    rw [(hmem t a).1, norm_smul, Real.norm_eq_abs, hσ, one_mul]
  have hnu : ∀ t (u₀ : Pos d), ‖(w t a).2 - pairSgn a • u₀‖ = ‖(w t 0).2 - u₀‖ := fun t u₀ => by
    rw [(hmem t a).2, ← smul_sub, norm_smul, Real.norm_eq_abs, hσ, one_mul]
  refine ⟨?_, ?_⟩
  · obtain ⟨e1, e2⟩ := hep (-h) hmI
    obtain ⟨b1, b2⟩ := close_of_motion (u₀ := pairSgn a • (k.1 • pairNMinus s k))
      (by rw [abs_neg, abs_of_pos hh]) e1 e2 hPi (le_of_eq (hny (-h))) (by rw [hnu]; exact hTm)
    exact ⟨b1.trans (hfin _ hym), hεε ▸ b2⟩
  · obtain ⟨e1, e2⟩ := hep h hpI
    obtain ⟨b1, b2⟩ := close_of_motion (u₀ := pairSgn a • (k.1 • pairNPlus s k))
      (by rw [abs_of_pos hh]) e1 e2 hPi (le_of_eq (hny h)) (by rw [hnu]; exact hTp)
    exact ⟨b1.trans (hfin _ hyp), hεε ▸ b2⟩

end KineticRiesz.Impl.LaneC.FailIII
