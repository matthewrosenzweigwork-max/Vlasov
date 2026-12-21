module

public import KineticRiesz.LaneG.FailureWithinTriple
public import KineticRiesz.LaneG.TailsPos
public import KineticRiesz.LaneG.TailsLog
public import KineticRiesz.Impl.LaneG.LemPerturb
public import KineticRiesz.Impl.LaneD.PairUnique

/-!
# th:failure, sub-chain (v), node Fv1 (pairs, `d ≥ 2`): within-group endpoint distances `≍ h`

Source l.6382-6387 (eq:tails at `t = ±h`, eq:motion from lem:perturb). PRD-56 (accepted, B): the pairs
half is stated deterministically, for every allowed centre configuration and every family of central
phases whose pair orbits have parameters in a fixed compact `K` of the parameter domain; Fv5e
integrates it on parameter space with `K` from D's staged `pairCentral_compact` (I1-K).

This file is the carrier-`2` core (the `lem_perturb` pairs form, `m = 2` literally).

* `norm_pairNPlus`, `norm_pairNMinus`: `|n±| = 1` on the parameter domain;
* `pair_endpoint_pos`, `pair_endpoint_log`: isolated pair orbit, `c h ≤ |y(±h)| ≤ C h`, uniformly on `K`;
* `groupOrbitOf_eq_of_isGroupOrbit`: the chosen group orbit through `w 0` is `w` (D's staged
  `PairUnique.isGroupOrbit_eq`, R173, reused with provenance);
* `pair_within_endpoint2`: the exact motion keeps the two members of each pair at distance `≍ h` at
  `t = ±h`, eventually in `n`, for all allowed centres.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology KineticRiesz.LaneG

/-- `|n₊| = 1` on the parameter domain. -/
theorem norm_pairNPlus {d : ℕ} {s : ℝ} {k : PairParam d} (hk : IsPairParamDomain s k) :
    ‖pairNPlus s k‖ = 1 := by
  obtain ⟨-, -, -, hA, hB, hAB⟩ := hk
  have h2 : ‖pairNPlus s k‖ ^ 2 = 1 := by
    unfold pairNPlus
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hAB,
      hA, hB]
    simp only [Real.norm_eq_abs, mul_one, mul_zero, sq_abs]
    linarith [Real.cos_sq_add_sin_sq (pairTheta s k.2.1)]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- `|n₋| = 1` on the parameter domain. -/
theorem norm_pairNMinus {d : ℕ} {s : ℝ} {k : PairParam d} (hk : IsPairParamDomain s k) :
    ‖pairNMinus s k‖ = 1 := by
  obtain ⟨-, -, -, hA, hB, hAB⟩ := hk
  have h2 : ‖pairNMinus s k‖ ^ 2 = 1 := by
    unfold pairNMinus
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hAB,
      hA, hB]
    simp only [Real.norm_eq_abs, mul_one, mul_zero, sq_abs, neg_sq]
    linarith [Real.cos_sq_add_sin_sq (pairTheta s k.2.1)]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- From `|h⁻¹ y - v| ≤ p₁/2` with `|v| = p ∈ [p₁, P]`: `(p₁/2) h ≤ |y| ≤ (P + p₁/2) h`. -/
theorem norm_le_of_scaled_near {d : ℕ} {y v : Pos d} {h p p₁ P : ℝ} (hh : 0 < h)
    (hv : ‖v‖ = p) (hp₁ : p₁ ≤ p) (hP : p ≤ P) (e : ‖h⁻¹ • y - v‖ ≤ p₁ / 2) :
    p₁ / 2 * h ≤ ‖y‖ ∧ ‖y‖ ≤ (P + p₁ / 2) * h := by
  have hn : ‖h⁻¹ • y‖ = h⁻¹ * ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh]
  have a1 := norm_sub_norm_le (h⁻¹ • y) v
  have a2 := norm_sub_norm_le v (h⁻¹ • y)
  rw [norm_sub_rev] at a2
  rw [hn, hv] at a1 a2
  set u := h⁻¹ * ‖y‖ with hu
  have hy : ‖y‖ = h * u := by rw [hu]; field_simp
  rw [hy]
  constructor <;> nlinarith

/-- eq:tails at `t = ±h` (`s > 0`): `c h ≤ |y(±h)| ≤ C h`, uniformly for parameters in `K`. -/
theorem pair_endpoint_pos {d : ℕ} {s lam H : ℝ} (hs : 0 < s) (hlam : 0 < lam) (hH : 0 < H)
    (hHs : H < 1 / s) {K : Set (PairParam d)} (hK : IsCompact K)
    (hKdom : ∀ k ∈ K, IsPairParamDomain s k) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ w : ℝ → Config d 2,
      IsPairOrbit s lam N k w → ∀ t : ℝ, |t| = (N : ℝ) ^ (-H) →
        c * (N : ℝ) ^ (-H) ≤ ‖(w t 0).1‖ ∧ ‖(w t 0).1‖ ≤ C * (N : ℝ) ^ (-H) := by
  obtain ⟨-, -, c, C, hc, hev⟩ := pairOrbit_tails_pos hs hlam hH hHs hK hKdom
  refine ⟨c, 2 * max C 0, hc, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
  intro k hk w hw t ht
  obtain ⟨h1, h2⟩ := hN k hk w hw t
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hexp : -1 / s ≤ -H := by
    rw [neg_div, neg_le_neg_iff]
    exact hHs.le
  have hle : (N : ℝ) ^ (-1 / s) ≤ (N : ℝ) ^ (-H) := Real.rpow_le_rpow_of_exponent_le hN1' hexp
  have hx0 : 0 ≤ (N : ℝ) ^ (-1 / s) := Real.rpow_nonneg (by positivity) _
  have hM : C ≤ max C 0 := le_max_left _ _
  have hM0 : 0 ≤ max C 0 := le_max_right _ _
  rw [ht] at h1 h2
  constructor
  · nlinarith
  · have : C * ((N : ℝ) ^ (-1 / s) + (N : ℝ) ^ (-H)) ≤
        max C 0 * ((N : ℝ) ^ (-1 / s) + (N : ℝ) ^ (-H)) :=
      mul_le_mul_of_nonneg_right hM (by positivity)
    nlinarith

/-- eq:tails at `t = ±h` (`s = 0`): `c h ≤ |y(±h)| ≤ C h`, uniformly for parameters in `K`. -/
theorem pair_endpoint_log {d : ℕ} {lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H)
    {K : Set (PairParam d)} (hK : IsCompact K) (hKdom : ∀ k ∈ K, IsPairParamDomain 0 k) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ w : ℝ → Config d 2,
      IsPairOrbit 0 lam N k w → ∀ t : ℝ, |t| = (N : ℝ) ^ (-H) →
        c * (N : ℝ) ^ (-H) ≤ ‖(w t 0).1‖ ∧ ‖(w t 0).1‖ ≤ C * (N : ℝ) ^ (-H) := by
  obtain ⟨p₁, hp₁, hp₁K⟩ := compact_pos_lower hK (f := fun k : PairParam d => k.1) continuous_fst
    (fun k hk => (hKdom k hk).1)
  obtain ⟨P, hPK⟩ := compact_upper hK (f := fun k : PairParam d => k.1) continuous_fst
  obtain ⟨-, h2⟩ := pairOrbit_tails_log hlam hH hK hKdom
  refine ⟨p₁ / 2, P + p₁ / 2, by positivity, ?_⟩
  filter_upwards [h2 (p₁ / 2) (by positivity), eventually_gt_atTop 0] with N hN hN0
  intro k hk w hw t ht
  have hh : 0 < (N : ℝ) ^ (-H) := Real.rpow_pos_of_pos (by exact_mod_cast hN0) _
  obtain ⟨-, -, e1, e2⟩ := hN k hk w hw
  have hp := hp₁K k hk
  have hPk := hPK k hk
  have hkp : 0 < k.1 := (hKdom k hk).1
  rcases abs_eq hh.le |>.1 ht with rfl | rfl
  · refine norm_le_of_scaled_near hh ?_ hp hPk e1
    rw [norm_smul, norm_pairNPlus (hKdom k hk), Real.norm_eq_abs, abs_of_pos hkp, mul_one]
  · rw [← sub_neg_eq_add] at e2
    refine norm_le_of_scaled_near hh ?_ hp hPk e2
    rw [norm_neg, norm_smul, norm_pairNMinus (hKdom k hk), Real.norm_eq_abs, abs_of_pos hkp,
      mul_one]

/-- The chosen group orbit through the phase of a group orbit at time `0` is that orbit
(uniqueness: D's staged `PairUnique.isGroupOrbit_eq`, R173). -/
theorem groupOrbitOf_eq_of_isGroupOrbit {d m : ℕ} {s c : ℝ} {w : ℝ → Config d m}
    (hw : IsGroupOrbit s c w) : groupOrbitOf s c (w 0) = w := by
  have h := groupOrbitOf_spec_of_exists (s := s) (c := c) ⟨w, hw, rfl⟩
  exact KineticRiesz.Impl.LaneD.PairUnique.isGroupOrbit_eq h.1 hw (t₀ := 0) h.2

/-- **Fv1 pairs, carrier-`2` core** (deterministic; `d ≥ 2`, `0 < s < d` or `s = 0`): for every compact
`K` of the parameter domain there are `0 < c` and `C` such that, eventually in `n`, for all allowed
centres and all central phases `X i` whose isolated pair orbits have parameters in `K`, the exact motion
keeps the two members of every pair at distance between `c h` and `C h` at both endpoints `t = ±h`. -/
theorem pair_within_endpoint2 {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hsr : (0 < s ∧ s < d) ∨ s = 0)
    {δ : FailData d} (hδ : IsFailData d s δ) {lam : ℝ} (hlam : 0 < lam) {K : Set (PairParam d)}
    (hK : IsCompact K) (hKdom : ∀ k ∈ K, IsPairParamDomain s k) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ (Cc P : Fin n → Pos d) (X : Fin n → Config d 2),
      IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ 2 n Cc P →
      (∀ i, ∃ k ∈ K, ∃ w, IsPairOrbit s lam (2 * n) k w ∧ w 0 = X i) →
      ∀ t : ℝ, (t = -stepH δ.H (2 * n) ∨ t = stepH δ.H (2 * n)) →
      ∀ (i : Fin n) (a b : Fin 2), a ≠ b →
        c * stepH δ.H (2 * n) ≤
          ‖(exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)) t
              (grpConfig Cc P (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) 0)
              (finProdFinEquiv (a, i))).1 -
            (exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)) t
              (grpConfig Cc P (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) 0)
              (finProdFinEquiv (b, i))).1‖ ∧
        ‖(exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)) t
              (grpConfig Cc P (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) 0)
              (finProdFinEquiv (a, i))).1 -
            (exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)) t
              (grpConfig Cc P (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) 0)
              (finProdFinEquiv (b, i))).1‖ ≤ C * stepH δ.H (2 * n) := by
  have hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := hsr.imp id (fun h => ⟨h, hd⟩)
  obtain ⟨hρC, hρP, -, -, -, -, -, -, -, -, -, -, -, hC₀, hR₀, -, h4, hDH, hDH0⟩ := hδ
  have hd0 : (0 : ℝ) < 1 / (d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  -- isolated orbits at the endpoints, and the eq:motion rate `A_N h_N → 0`
  obtain ⟨c₀, C₁, hc₀, hend, hrate⟩ : ∃ c₀ C₁ : ℝ, 0 < c₀ ∧
      (∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ w : ℝ → Config d 2,
        IsPairOrbit s lam N k w → ∀ t : ℝ, |t| = (N : ℝ) ^ (-δ.H) →
          c₀ * (N : ℝ) ^ (-δ.H) ≤ ‖(w t 0).1‖ ∧ ‖(w t 0).1‖ ≤ C₁ * (N : ℝ) ^ (-δ.H)) ∧
      Tendsto (fun N : ℕ => accelA d s δ.D N * stepH δ.H N) atTop (𝓝 0) := by
    rcases hsr with ⟨hs, hsd⟩ | rfl
    · obtain ⟨hD1, hDH', hH1⟩ := hDH hs
      have hD : 0 < δ.D := lt_trans hd0 hD1
      have hDs : δ.D * s < 1 := by
        have := lt_trans hDH' hH1
        rwa [lt_div_iff₀ hs] at this
      obtain ⟨c, C, hc, h⟩ := pair_endpoint_pos hs hlam (lt_trans hD hDH') hH1 hK hKdom
      exact ⟨c, C, hc, h, Impl.LaneG.Perturb.tendsto_accelA_mul_stepH hs hsd hD hDH' hDs⟩
    · obtain ⟨hD3, hH⟩ := hDH0 rfl
      obtain ⟨c, C, hc, h⟩ := pair_endpoint_log (H := δ.H) hlam (by rw [hH]; norm_num) hK hKdom
      refine ⟨c, C, hc, h, ?_⟩
      rw [hD3, hH]
      exact tendsto_accelA_mul_stepH_zero
  obtain ⟨hex, Cst, hCst, N₀, hN⟩ := (lem_perturb d s hs').1 hd lam hlam δ.D δ.H ⟨hDH, hDH0⟩
    δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ hρC hρP hC₀ hR₀
    (fun h0 => by obtain ⟨a, b, c, e, -⟩ := h4 h0; exact ⟨a, b, by linarith, e⟩) K hK hKdom
  have hgN : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by norm_num)) tendsto_id
  have hsmall : ∀ᶠ n : ℕ in atTop,
      accelA d s δ.D (2 * n) * stepH δ.H (2 * n) < c₀ / (4 * Cst) :=
    (hrate.comp hgN).eventually (gt_mem_nhds (by positivity))
  refine ⟨c₀, 2 * C₁ + c₀, hc₀, ?_⟩
  filter_upwards [hsmall, hgN.eventually hend, eventually_ge_atTop N₀, eventually_gt_atTop 0]
    with n hn hendn hnN hpos
  intro Cc P X hall hX t ht i a b hab
  have hh : 0 < stepH δ.H (2 * n) := Real.rpow_pos_of_pos (by positivity) _
  -- the chosen group orbits are the pair orbits with parameters in `K`
  have hw : ∀ i, ∃ k ∈ K, IsPairOrbit s lam (2 * n) k
      (groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) := by
    intro i
    obtain ⟨k, hk, w, hw, hw0⟩ := hX i
    refine ⟨k, hk, ?_⟩
    rw [← hw0, groupOrbitOf_eq_of_isGroupOrbit hw.1]
    exact hw
  obtain ⟨x, hx, huniq, hbound⟩ := (hN n (by omega)).1 Cc P
    (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) hall hw
  have htI : t ∈ Icc (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)) := by
    rcases ht with rfl | rfl
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, le_rfl⟩
  have habs : |t| = stepH δ.H (2 * n) := by
    rcases ht with rfl | rfl
    · rw [abs_neg, abs_of_pos hh]
    · exact abs_of_pos hh
  rw [exactFlowAt_eq_of_unique hx huniq htI]
  obtain ⟨k, hk, hwk⟩ := hw i
  obtain ⟨hlo, hup⟩ := hendn k hk _ hwk t habs
  have hdist := Impl.LaneG.Perturb.pair_dist_eq hwk t a b hab
  have hA0 : 0 ≤ accelA d s δ.D (2 * n) := Impl.LaneG.Perturb.accelA_nonneg _
  have hsm : 4 * Cst * stepH δ.H (2 * n) * accelA d s δ.D (2 * n) < c₀ := by
    have := hn
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith
  have hE : Cst * t ^ 2 * accelA d s δ.D (2 * n) ≤ c₀ / 4 * stepH δ.H (2 * n) := by
    have ht2 : t ^ 2 = stepH δ.H (2 * n) * stepH δ.H (2 * n) := by rw [← sq_abs, habs, sq]
    rw [ht2]
    nlinarith
  constructor
  · have hlow : (2 * c₀) * |t| ≤ ‖(groupOrbitOf s (lam / (2 * n : ℕ)) (X i) t a).1 -
        (groupOrbitOf s (lam / (2 * n : ℕ)) (X i) t b).1‖ := by
      rw [hdist, habs]
      unfold stepH
      linarith
    have := grp_within_dist_endpoint (fun j => (hbound t htI j).1) i a b hlow
      (by rw [habs]; linarith)
    rw [habs] at this
    linarith
  · have := grp_within_dist_le (fun j => (hbound t htI j).1) i a b
    rw [hdist] at this
    have hch : 0 < c₀ * stepH δ.H (2 * n) := mul_pos hc₀ hh
    unfold stepH at hE hch ⊢
    linarith

end KineticRiesz.Impl.LaneG.Failure
