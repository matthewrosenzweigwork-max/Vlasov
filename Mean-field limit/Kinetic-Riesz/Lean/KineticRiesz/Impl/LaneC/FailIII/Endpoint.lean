module

public import KineticRiesz.LaneG.FailureWithinPair

/-!
# th:failure (iii), node Fiii4 (part 4b): endpoint phases at a fixed restriction level (pairs)

Source l.6372-6378 ("All endpoint phases lie in a fixed compact subset of `{f° > 0}` at each stage
for large `N` ... the restricted displacements stay strictly inside this ball"), with eq:tails and
eq:motion (l.6290-6299, SEALED `lem_perturb`).

`endpoint_pair` (deterministic, carrier `2 * n`): fix the level `j` (centres and boosts in the closed
balls of radii `radIn j ρC`, `radIn j ρP`), a compact parameter set `K` and a set `U` of velocities
closed under negation. Eventually in `n`, for every allowed configuration whose isolated pair orbits
have parameters `k ∈ K` with `p n₋ ∈ U` and `p S n₊ ∈ U`, every member of the exact motion at `-h`,
and the `S`-image of every member at `+h`, has position in the ball of radius `radOut j ρC` and
velocity within `radOut j ρP` of a point of `U`. The collision-free solution on `[-h,h]` comes from
`lem_perturb` (B's O1 for Fiii4-pos: the fallback branch of `exactFlowAt` is never used here).

Author C (sub-chain (iii)), reviewer B. Unconditional. Consumer: Fiii4 part 4c.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d : ℕ}

/-- Radius of the level-`j` restriction ball (`cpLaw δ j`). -/
@[expose] def radIn (j : ℕ) (ρ : ℝ) : ℝ := (1 - 1 / ((j : ℝ) + 2)) * ρ

/-- Radius of the level-`j` positivity ball (half-way between `radIn j ρ` and `ρ`). -/
@[expose] def radOut (j : ℕ) (ρ : ℝ) : ℝ := (1 - 1 / (2 * ((j : ℝ) + 2))) * ρ

theorem radOut_eq (j : ℕ) (ρ : ℝ) : radOut j ρ = radIn j ρ + ρ / (2 * ((j : ℝ) + 2)) := by
  unfold radOut radIn
  have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  field_simp
  ring

theorem radOut_lt {j : ℕ} {ρ : ℝ} (hρ : 0 < ρ) : radOut j ρ < ρ := by
  unfold radOut
  have hj : (0 : ℝ) < 1 / (2 * ((j : ℝ) + 2)) := by positivity
  nlinarith

theorem norm_le_of_scaled {y q : Pos d} {h ε : ℝ} (hh : 0 < h) (hy : ‖h⁻¹ • y - q‖ ≤ ε) :
    ‖y‖ ≤ h * (‖q‖ + ε) := by
  have h1 : ‖h⁻¹ • y‖ ≤ ‖q‖ + ε := by
    calc ‖h⁻¹ • y‖ = ‖(h⁻¹ • y - q) + q‖ := by rw [sub_add_cancel]
      _ ≤ ‖h⁻¹ • y - q‖ + ‖q‖ := norm_add_le _ _
      _ ≤ ‖q‖ + ε := by linarith
  have h2 : ‖h⁻¹ • y‖ = h⁻¹ * ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hh)]
  rw [h2] at h1
  have := mul_le_mul_of_nonneg_left h1 hh.le
  rwa [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at this

/-- One member: position and velocity bounds from the decoupled phase and the eq:motion errors. -/
theorem member_bound {x v c p y u u₀ : Pos d} {t h ep ev RC RP Y ε : ℝ} (ht : |t| = h)
    (hx : ‖x - (c + t • p + y)‖ ≤ ep) (hv : ‖v - (p + u)‖ ≤ ev) (hc : ‖c‖ ≤ RC) (hp : ‖p‖ ≤ RP)
    (hy : ‖y‖ ≤ Y) (hu : ‖u - u₀‖ ≤ ε) :
    ‖x‖ ≤ RC + h * RP + Y + ep ∧ ‖v - u₀‖ ≤ RP + ε + ev := by
  have hh : 0 ≤ h := ht ▸ abs_nonneg t
  constructor
  · have htp : ‖t • p‖ ≤ h * RP := by
      rw [norm_smul, Real.norm_eq_abs, ht]; exact mul_le_mul_of_nonneg_left hp hh
    calc ‖x‖ = ‖(x - (c + t • p + y)) + c + t • p + y‖ := by congr 1; abel
      _ ≤ ‖x - (c + t • p + y)‖ + ‖c‖ + ‖t • p‖ + ‖y‖ := norm_add₄_le
      _ ≤ RC + h * RP + Y + ep := by linarith
  · calc ‖v - u₀‖ = ‖(v - (p + u)) + p + (u - u₀)‖ := by congr 1; abel
      _ ≤ ‖v - (p + u)‖ + ‖p‖ + ‖u - u₀‖ := norm_add₃_le
      _ ≤ RP + ε + ev := by linarith

/-- Fiii4 part 4b: endpoint phases of the exact motion at a fixed level `j` (pairs). -/
theorem endpoint_pair (hd : 2 ≤ d) {s : ℝ} (hsr : (0 < s ∧ s < d) ∨ s = 0) {δ : FailData d}
    (hδ : IsFailData d s δ) {lam : ℝ} (hlam : 0 < lam) {K : Set (PairParam d)} (hK : IsCompact K)
    (hKdom : ∀ k ∈ K, IsPairParamDomain s k) (j : ℕ) (U : Set (Pos d)) (hU : ∀ u ∈ U, -u ∈ U) :
    ∀ᶠ n : ℕ in atTop, ∀ (Cc P : Fin n → Pos d) (X : Fin n → Config d 2),
      IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ 2 n Cc P →
      (∀ i, ‖Cc i‖ ≤ radIn j δ.ρC ∧ ‖P i‖ ≤ radIn j δ.ρP) →
      (∀ i, ∃ k ∈ K, k.1 • pairNMinus s k ∈ U ∧ k.1 • srcS d (pairNPlus s k) ∈ U ∧
        ∃ w, IsPairOrbit s lam (2 * n) k w ∧ w 0 = X i) →
      ∀ jj : Fin (2 * n),
        (‖(exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)) (-stepH δ.H (2 * n))
            (grpConfig Cc P (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) 0) jj).1‖ ≤
              radOut j δ.ρC ∧
          ∃ u ∈ U, ‖(exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n))
            (-stepH δ.H (2 * n))
            (grpConfig Cc P (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) 0) jj).2 - u‖ ≤
              radOut j δ.ρP) ∧
        (‖srcS d (exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n))
            (stepH δ.H (2 * n))
            (grpConfig Cc P (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) 0) jj).1‖ ≤
              radOut j δ.ρC ∧
          ∃ u ∈ U, ‖srcS d (exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n))
            (stepH δ.H (2 * n))
            (grpConfig Cc P (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) 0) jj).2 - u‖ ≤
              radOut j δ.ρP) := by
  have hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := hsr.imp id (fun h => ⟨h, hd⟩)
  obtain ⟨hρC, hρP, -, -, -, -, -, -, -, -, -, -, -, hC₀, hR₀, -, h4, hDH, hDH0⟩ := hδ
  have hj : (0 : ℝ) < 2 * ((j : ℝ) + 2) := by positivity
  set ε : ℝ := δ.ρP / (4 * ((j : ℝ) + 2)) with hεdef
  have hε : 0 < ε := by positivity
  have hd0 : (0 : ℝ) < 1 / (d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  -- eq:tails at `±h` uniformly on `K`, and the eq:motion rate `A_N h_N → 0`
  obtain ⟨hH, hT, hrate⟩ : 0 < δ.H ∧
      (∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ w : ℝ → Config d 2, IsPairOrbit s lam N k w →
        ‖(w ((N : ℝ) ^ (-δ.H)) 0).2 - k.1 • pairNPlus s k‖ ≤ ε ∧
        ‖(w (-(N : ℝ) ^ (-δ.H)) 0).2 - k.1 • pairNMinus s k‖ ≤ ε ∧
        ‖((N : ℝ) ^ (-δ.H))⁻¹ • (w ((N : ℝ) ^ (-δ.H)) 0).1 - k.1 • pairNPlus s k‖ ≤ ε ∧
        ‖((N : ℝ) ^ (-δ.H))⁻¹ • (w (-(N : ℝ) ^ (-δ.H)) 0).1 + k.1 • pairNMinus s k‖ ≤ ε) ∧
      Tendsto (fun N : ℕ => accelA d s δ.D N * stepH δ.H N) atTop (𝓝 0) := by
    rcases hsr with ⟨hs, hsd⟩ | rfl
    · obtain ⟨hD1, hDH', hH1⟩ := hDH hs
      have hD : 0 < δ.D := lt_trans hd0 hD1
      have hH : 0 < δ.H := lt_trans hD hDH'
      have hDs : δ.D * s < 1 := by
        have := lt_trans hDH' hH1
        rwa [lt_div_iff₀ hs] at this
      exact ⟨hH, (pairOrbit_tails_pos hs hlam hH hH1 hK hKdom).2.1 ε hε,
        Impl.LaneG.Perturb.tendsto_accelA_mul_stepH hs hsd hD hDH' hDs⟩
    · obtain ⟨hD3, hH⟩ := hDH0 rfl
      refine ⟨by rw [hH]; norm_num,
        (pairOrbit_tails_log (H := δ.H) hlam (by rw [hH]; norm_num) hK hKdom).2 ε hε, ?_⟩
      rw [hD3, hH]
      exact tendsto_accelA_mul_stepH_zero
  obtain ⟨hex, Cst, hCst, N₀, hN⟩ := (Impl.LaneG.lem_perturb d s hs').1 hd lam hlam δ.D δ.H
    ⟨hDH, hDH0⟩ δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ hρC hρP hC₀ hR₀
    (fun h0 => by obtain ⟨a, b, c, e, -⟩ := h4 h0; exact ⟨a, b, by linarith, e⟩) K hK hKdom
  obtain ⟨Pm, hPm⟩ := compact_upper hK (f := fun k : PairParam d => k.1) continuous_fst
  set Pm' : ℝ := max Pm 0
  have hgN : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by norm_num)) tendsto_id
  have hstep : Tendsto (fun N : ℕ => stepH δ.H N) atTop (𝓝 0) := by
    unfold stepH
    exact (tendsto_rpow_neg_atTop hH).comp tendsto_natCast_atTop_atTop
  have hsmall1 : ∀ᶠ n : ℕ in atTop, Cst * (accelA d s δ.D (2 * n) * stepH δ.H (2 * n)) ≤ ε := by
    have h0 : Tendsto (fun n : ℕ => Cst * (accelA d s δ.D (2 * n) * stepH δ.H (2 * n)))
        atTop (𝓝 0) := by
      simpa using (hrate.comp hgN).const_mul Cst
    exact h0.eventually (ge_mem_nhds hε)
  have hsmall2 : ∀ᶠ n : ℕ in atTop,
      stepH δ.H (2 * n) * (δ.ρP + Pm' + 2 * ε) ≤ δ.ρC / (2 * ((j : ℝ) + 2)) := by
    have h0 : Tendsto (fun n : ℕ => stepH δ.H (2 * n) * (δ.ρP + Pm' + 2 * ε)) atTop (𝓝 0) := by
      simpa using (hstep.comp hgN).mul_const (δ.ρP + Pm' + 2 * ε)
    exact h0.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hsmall1, hsmall2, hgN.eventually hT, eventually_ge_atTop N₀,
    eventually_gt_atTop 0] with n hn1 hn2 hTn hnN hpos
  intro Cc P X hall hCP hX jj
  set h := stepH δ.H (2 * n) with hhdef
  have hh : 0 < h := Real.rpow_pos_of_pos (by positivity) _
  set A := accelA d s δ.D (2 * n)
  have hA0 : 0 ≤ A := Impl.LaneG.Perturb.accelA_nonneg _
  -- the chosen group orbits are the pair orbits with parameters in `K`
  have hw : ∀ i, ∃ k ∈ K, k.1 • pairNMinus s k ∈ U ∧ k.1 • srcS d (pairNPlus s k) ∈ U ∧
      IsPairOrbit s lam (2 * n) k (groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) := by
    intro i
    obtain ⟨k, hk, hm, hp, w, hw, hw0⟩ := hX i
    refine ⟨k, hk, hm, hp, ?_⟩
    rw [← hw0, groupOrbitOf_eq_of_isGroupOrbit hw.1]
    exact hw
  obtain ⟨x, hx, huniq, hbound⟩ := (hN n (by omega)).1 Cc P
    (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) hall
    (fun i => by obtain ⟨k, hk, -, -, hwk⟩ := hw i; exact ⟨k, hk, hwk⟩)
  have hmI : -h ∈ Icc (-h) h := ⟨le_rfl, by linarith⟩
  have hpI : h ∈ Icc (-h) h := ⟨by linarith, le_rfl⟩
  rw [exactFlowAt_eq_of_unique hx huniq hmI, exactFlowAt_eq_of_unique hx huniq hpI]
  -- decompose the label into member `a` of group `i`
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective jj
  obtain ⟨k, hk, hUm, hUp, hwk⟩ := hw i
  set w := groupOrbitOf s (lam / (2 * n : ℕ)) (X i) with hwdef
  have hkd := hKdom k hk
  have hkP : k.1 ≤ Pm' := (hPm k hk).trans (le_max_left _ _)
  have hk1 : 0 < k.1 := hkd.1
  obtain ⟨hTp, hTm, hTpp, hTmp⟩ := hTn k hk w hwk
  have hcast : ((2 * n : ℕ) : ℝ) ^ (-δ.H) = h := rfl
  rw [hcast] at hTp hTm hTpp hTmp
  have hnm : ‖pairNMinus s k‖ = 1 := norm_pairNMinus hkd
  have hnp : ‖pairNPlus s k‖ = 1 := norm_pairNPlus hkd
  -- member positions: `‖y(±h)‖ ≤ h (p + ε)`
  have hym : ‖(w (-h) 0).1‖ ≤ h * (k.1 + ε) := by
    have := norm_le_of_scaled hh (q := -(k.1 • pairNMinus s k)) (ε := ε) (by rw [sub_neg_eq_add]; exact hTmp)
    rwa [norm_neg, norm_smul, hnm, Real.norm_eq_abs, abs_of_pos hk1, mul_one] at this
  have hyp : ‖(w h 0).1‖ ≤ h * (k.1 + ε) := by
    have := norm_le_of_scaled hh (ε := ε) hTpp
    rwa [norm_smul, hnp, Real.norm_eq_abs, abs_of_pos hk1, mul_one] at this
  -- member `a` of the pair: `±` member `0`
  have hmem : ∀ t, ((w t a).1 = (w t 0).1 ∧ (w t a).2 = (w t 0).2) ∨
      ((w t a).1 = -(w t 0).1 ∧ (w t a).2 = -(w t 0).2) := by
    intro t
    fin_cases a
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (pair_antisymm hwk t)
  have hgc : ∀ t, grpConfig Cc P (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) t
      (finProdFinEquiv (a, i)) = (Cc i + t • P i + (w t a).1, P i + (w t a).2) := by
    intro t; simp [grpConfig, hwdef]
  have hep : ∀ t ∈ Icc (-h) h, ‖(x t (finProdFinEquiv (a, i))).1 - (Cc i + t • P i + (w t a).1)‖ ≤
      h * ε ∧ ‖(x t (finProdFinEquiv (a, i))).2 - (P i + (w t a).2)‖ ≤ ε := by
    intro t ht
    have habs : |t| ≤ h := abs_le.2 ⟨ht.1, ht.2⟩
    obtain ⟨b1, b2⟩ := hbound t ht (finProdFinEquiv (a, i))
    rw [hgc t] at b1 b2
    have hA : Cst * (A * h) ≤ ε := hn1
    constructor
    · refine b1.trans ?_
      have : t ^ 2 ≤ h * h := by
        rw [← sq_abs]; nlinarith [abs_nonneg t]
      calc Cst * t ^ 2 * A ≤ Cst * (h * h) * A := by gcongr
        _ = h * (Cst * (A * h)) := by ring
        _ ≤ h * ε := mul_le_mul_of_nonneg_left hA hh.le
    · refine b2.trans ?_
      calc Cst * |t| * A ≤ Cst * h * A := by gcongr
        _ = Cst * (A * h) := by ring
        _ ≤ ε := hA
  obtain ⟨hCi, hPi⟩ := hCP i
  have hεP : radIn j δ.ρP + ε + ε ≤ radOut j δ.ρP := by
    rw [radOut_eq, hεdef]
    have : δ.ρP / (4 * ((j : ℝ) + 2)) + δ.ρP / (4 * ((j : ℝ) + 2)) =
        δ.ρP / (2 * ((j : ℝ) + 2)) := by field_simp; ring
    linarith
  have hposC : ∀ Y : ℝ, Y ≤ h * (Pm' + ε) →
      radIn j δ.ρC + h * radIn j δ.ρP + Y + h * ε ≤ radOut j δ.ρC := by
    intro Y hY
    rw [radOut_eq]
    have hrP : radIn j δ.ρP ≤ δ.ρP := by
      unfold radIn
      have : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
      nlinarith
    have : h * radIn j δ.ρP + Y + h * ε ≤ h * (δ.ρP + Pm' + 2 * ε) := by nlinarith
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- position at `-h`
    obtain ⟨e1, e2⟩ := hep (-h) hmI
    have hy : ‖(w (-h) a).1‖ ≤ h * (k.1 + ε) := by
      rcases hmem (-h) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> (try rw [norm_neg]) <;> exact hym
    obtain ⟨b, -⟩ := member_bound (u₀ := 0) (ε := ‖(w (-h) a).2‖) (abs_neg h ▸ abs_of_pos hh) e1 e2 hCi hPi hy
      (by rw [sub_zero])
    refine b.trans (hposC _ ?_)
    have : h * (k.1 + ε) ≤ h * (Pm' + ε) := mul_le_mul_of_nonneg_left (by linarith) hh.le
    linarith
  · -- velocity at `-h`
    obtain ⟨e1, e2⟩ := hep (-h) hmI
    rcases hmem (-h) with ⟨-, h2⟩ | ⟨-, h2⟩
    · refine ⟨k.1 • pairNMinus s k, hUm, ?_⟩
      obtain ⟨-, b⟩ := member_bound (u₀ := k.1 • pairNMinus s k) (ε := ε)
        (abs_neg h ▸ abs_of_pos hh) e1 e2 hCi hPi le_rfl (by rw [h2]; exact hTm)
      linarith
    · refine ⟨-(k.1 • pairNMinus s k), hU _ hUm, ?_⟩
      obtain ⟨-, b⟩ := member_bound (u₀ := -(k.1 • pairNMinus s k)) (ε := ε)
        (abs_neg h ▸ abs_of_pos hh) e1 e2 hCi hPi le_rfl
        (by rw [h2, neg_sub_neg, norm_sub_rev]; exact hTm)
      linarith
  · -- position at `+h`, after `S`
    obtain ⟨e1, e2⟩ := hep h hpI
    have hy : ‖(w h a).1‖ ≤ h * (k.1 + ε) := by
      rcases hmem h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> (try rw [norm_neg]) <;> exact hyp
    obtain ⟨b, -⟩ := member_bound (u₀ := 0) (ε := ‖(w h a).2‖) (abs_of_pos hh) e1 e2 hCi hPi hy
      (by rw [sub_zero])
    rw [LinearIsometryEquiv.norm_map]
    refine b.trans (hposC _ ?_)
    have : h * (k.1 + ε) ≤ h * (Pm' + ε) := mul_le_mul_of_nonneg_left (by linarith) hh.le
    linarith
  · -- velocity at `+h`, after `S`
    obtain ⟨e1, e2⟩ := hep h hpI
    have hSn : srcS d (k.1 • pairNPlus s k) = k.1 • srcS d (pairNPlus s k) := map_smul _ _ _
    rcases hmem h with ⟨-, h2⟩ | ⟨-, h2⟩
    · refine ⟨k.1 • srcS d (pairNPlus s k), hUp, ?_⟩
      obtain ⟨-, b⟩ := member_bound (u₀ := k.1 • pairNPlus s k) (ε := ε)
        (abs_of_pos hh) e1 e2 hCi hPi le_rfl (by rw [h2]; exact hTp)
      rw [← hSn, ← map_sub, LinearIsometryEquiv.norm_map]
      linarith
    · refine ⟨-(k.1 • srcS d (pairNPlus s k)), hU _ hUp, ?_⟩
      obtain ⟨-, b⟩ := member_bound (u₀ := -(k.1 • pairNPlus s k)) (ε := ε)
        (abs_of_pos hh) e1 e2 hCi hPi le_rfl
        (by rw [h2, neg_sub_neg, norm_sub_rev]; exact hTp)
      rw [← hSn, ← map_neg, ← map_sub, LinearIsometryEquiv.norm_map]
      linarith

end KineticRiesz.Impl.LaneC.FailIII
