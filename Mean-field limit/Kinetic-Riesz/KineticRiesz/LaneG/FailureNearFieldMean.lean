module

public import KineticRiesz.LaneG.FailureNearField
public import KineticRiesz.LaneG.FailureCount
public import KineticRiesz.LaneG.FailureWithinPairA
public import KineticRiesz.LaneG.FailureGoodSet
public import KineticRiesz.LaneG.FailurePairI1MDisch
public import KineticRiesz.LaneG.FailureDeletionZero
public import KineticRiesz.LaneG.FailureWithinTriple
public import KineticRiesz.LaneG.FailureE1
public import KineticRiesz.Impl.LaneG.FailEntPairDens
public import KineticRiesz.Impl.LaneG.FailEntInternal
public import KineticRiesz.LaneG.FailureKineticE5a
public import KineticRiesz.LaneG.FailureAssemblyEnergy
public import KineticRiesz.Impl.LaneC.FailIII.PosOne
public import KineticRiesz.Impl.LaneG.FailEntTripleDens
public import KineticRiesz.Impl.LaneH.GavgEnergyG
public import KineticRiesz.LaneG.FailureDataReg
public import KineticRiesz.LaneG.FailureDataDisp

/-!
# th:failure, sub-chain (v), node Fv5e, steps E5c/E5d in mean: the near field under the failure law

Source l.6383-6404. For the truncation `G_{r,L} = potTr s r L`, the near-field mean
`∫⁻ ofReal (N⁻² Σ_{i<l} |g_s - G_{r,L}|(Z_i, Z_l)) d(failLaw δ s j lam n)` is bounded, eventually in `n`,
by a quantity that is small for `r` small, uniformly in `j`:
* pairs, `0 < s < d` (`nearField_lintegral_pair_pos`) and triples, `d = 1` (`nearField_lintegral_triple`):
  deterministic on the allowed set (eq:count summed, `sum_rpow_neg_le_of_count`), within groups by Fv1;
* pairs, `s = 0` (`nearField_lintegral_pair_zero`): two-centre deletion under the conditioned centre law,
  with a constant uniform in the restriction index `j` (`centre_log_deletion_zero_unif`).
The failure-law expectations are moved to parameter space by E1 (`fv5e_lintegral_failLaw_le`, pairs;
`lintegral_failLawGen_map`, triples) and the good set by E2 (`fv5e_ae_goodSet` with the I1-K set of
`pairCentral_compact`), as PRD-56 C2/C6 require; no premise beyond the source data is added.
Triples use the dispersion burden `IsFailData1Disp` (the d = 1 guard of the v2 interfaces).

* (a) `pair_offset_endpoint_m`, `pair_offset_endpoint_grp`: member-to-centre at the group size `grpSize d`.
* (b) `gRad_half_eq`, `cross_sum_le_of_allowed`, `tendsto_inv_mul_log_mul_sepB_rpow`.
* pairs `s > 0`: `nearField_endpoint_pair_pos`, `nearField_lintegral_pair_pos`;
  `two_mul_sum_filter_lt`, `sum_filter_lt_comp_perm`, `nearField_functional_props` (E1 hypotheses).
* (c) pairs `s = 0`: `cpLaw_fst_lintegral_le_unif`, `centre_log_deletion_zero_unif`, `nearLog_nonneg`,
  `ite_gRad_zero_le_nearLog`, `nearField_endpoint_pair_zero`, `nearField_lintegral_pair_zero`.
* (d) triples: `nearField_endpoint_triple`, `nearField_lintegral_triple`.
* `tendsto_pow_mul_one_add_abs_log`, `nearField_small_pair`: the pairs near field is `≤ θ` for a small
  truncation radius, for every `j`, eventually in `n`.
* (e) E5f, pairs: `exists_rate_le`, `fv5e_pairs_of_I4K` (I5-E for `d ≥ 2` over the full range,
  CONDITIONAL on I4-K; texts byte-copied by tools/mk_fv5e.py from FailureAssemblyCond_stmt 8eae8a17).
* (e) E5f, triples and full range: `failF_one_facts` (continuity and box support of `f°` at `d = 1` under
  `IsFailData1Reg`), `nearField_small_triple`, `fv5e_triple_of_I4K`, and `fv5e_of_I4K` (I5-E over the
  full range; premise prefix = the Fiii4-pos v2 / I3 v2 prefix; CONDITIONAL on I4-K; tools/mk_fv5e_one.py).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Perturb KineticRiesz.Impl.LaneC
open scoped ENNReal

/-- Member-to-centre at the endpoints, at a group size `m` with `2 = m` (proved by `subst`). -/
theorem pair_offset_endpoint_m {d m : ℕ} (hm : 2 = m) (hd : 2 ≤ d) {s : ℝ}
    (hsr : (0 < s ∧ s < d) ∨ s = 0) {δ : FailData d} (hδ : IsFailData d s δ) {lam : ℝ}
    (hlam : 0 < lam) {K : Set (PairParam d)} (hK : IsCompact K)
    (hKdom : ∀ k ∈ K, IsPairParamDomain s k) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (Cc P : Fin n → Pos d) (q : Fin n → ℝ × Pos d × Pos d × ℝ),
        IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ m n Cc P →
        (∀ i, ∃ k ∈ K, ∃ w, IsPairOrbit s lam (m * n) k w ∧
          w 0 = pairCentral s lam (m * n) (q i)) →
        ∀ t : ℝ, (t = -stepH δ.H (m * n) ∨ t = stepH δ.H (m * n)) →
        ∀ (a : Fin m) (i : Fin n),
          ‖(exactFlowAt (odeField s lam) (-stepH δ.H (m * n)) (stepH δ.H (m * n)) t
              (grpConfig Cc P (fun i => groupOrbitOf s (lam / (m * n : ℕ))
                (castCfg hm (pairCentral s lam (m * n) (q i)))) 0)
              (finProdFinEquiv (a, i))).1 - Cc i‖ ≤ 2 * sepB δ.D (m * n) := by
  subst hm
  filter_upwards [pair_offset_endpoint2 hd hsr hδ hlam hK hKdom] with n hn
  intro Cc P q hall hq t ht a i
  exact hn Cc P (fun i => pairCentral s lam (2 * n) (q i)) hall hq t ht a i

/-- Member-to-centre at the endpoints at the th:failure group size `grpSize d` (`d ≥ 2`). -/
theorem pair_offset_endpoint_grp {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hsr : (0 < s ∧ s < d) ∨ s = 0) {δ : FailData d} (hδ : IsFailData d s δ) {lam : ℝ}
    (hlam : 0 < lam) {K : Set (PairParam d)} (hK : IsCompact K)
    (hKdom : ∀ k ∈ K, IsPairParamDomain s k) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (Cc P : Fin n → Pos d) (q : Fin n → ℝ × Pos d × Pos d × ℝ),
        IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n Cc P →
        (∀ i, ∃ k ∈ K, ∃ w, IsPairOrbit s lam (grpSize d * n) k w ∧
          w 0 = pairCentral s lam (grpSize d * n) (q i)) →
        ∀ t : ℝ, (t = -stepH δ.H (grpSize d * n) ∨ t = stepH δ.H (grpSize d * n)) →
        ∀ (a : Fin (grpSize d)) (i : Fin n),
          ‖(exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n)) t
              (grpConfig Cc P (fun i => groupOrbitOf s (lam / (grpSize d * n : ℕ))
                (castCfg (by simp [grpSize, hd]) (pairCentral s lam (grpSize d * n) (q i)))) 0)
              (finProdFinEquiv (a, i))).1 - Cc i‖ ≤ 2 * sepB δ.D (grpSize d * n) :=
  pair_offset_endpoint_m (m := grpSize d) (by simp [grpSize, hd]) hd hsr hδ hlam hK hKdom

/-- `g_s(x / 2) = 2^s / s · x^{-s}` for `s > 0`, `x > 0`. -/
theorem gRad_half_eq {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    gRad s (x / 2) = 2 ^ s / s * x ^ (-s) := by
  simp only [gRad, hs.ne', ite_false]
  rw [Real.div_rpow hx.le (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp

/-- **eq:count, cross sum of one group (E5d, `s > 0`).** On the allowed set, for `B ≤ 2r ≤ R₀`,
`Σ_{l ≠ i} 1_{|C_i - C_l| < 2r} g_s(|C_i - C_l| / 2) ≤
  2^s/s · (d/(d-s) · C₀ N · (2r)^{d-s} + C₀ log N · B^{-s})`, `N = m n`, `B = sepB D N`. -/
theorem cross_sum_le_of_allowed {d m n : ℕ} {s D ρC ρP C₀ R₀ r' ρ₄ c r : ℝ}
    (hs : 0 < s) (hsd : s < d) (hC₀ : 0 ≤ C₀) (hBpos : 0 < sepB D (m * n))
    (hB : sepB D (m * n) ≤ 2 * r) (hrR : 2 * r ≤ R₀) {C P : Fin n → Pos d}
    (hall : IsAllowedCenters d s D ρC ρP C₀ R₀ r' ρ₄ c m n C P) (i : Fin n) :
    ∑ l ∈ Finset.univ.filter (· ≠ i),
        (if ‖C i - C l‖ < 2 * r then gRad s (‖C i - C l‖ / 2) else 0) ≤
      2 ^ s / s * ((d : ℝ) / (d - s) * (C₀ * ((m * n : ℕ) : ℝ)) * (2 * r) ^ ((d : ℝ) - s) +
        C₀ * Real.log (m * n : ℕ) * sepB D (m * n) ^ (-s)) := by
  obtain ⟨-, hsep, hcnt, -⟩ := hall
  set T := (Finset.univ.filter (· ≠ i)).filter (fun l => ‖C i - C l‖ < 2 * r) with hT
  have hmem : ∀ l ∈ T, l ≠ i ∧ ‖C i - C l‖ < 2 * r := by
    intro l hl
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact hl
  have hpos : ∀ l ∈ T, sepB D (m * n) ≤ ‖C i - C l‖ := by
    intro l hl
    have := hsep i l (hmem l hl).1.symm
    linarith
  rw [← Finset.sum_filter, ← hT]
  have e : ∑ l ∈ T, gRad s (‖C i - C l‖ / 2) = 2 ^ s / s * ∑ l ∈ T, ‖C i - C l‖ ^ (-s) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l hl => gRad_half_eq hs (lt_of_lt_of_le hBpos (hpos l hl))
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine sum_rpow_neg_le_of_count T (fun l => ‖C i - C l‖) hs hsd hBpos hB
    (mul_nonneg hC₀ (Nat.cast_nonneg _)) (fun l hl => ⟨hpos l hl, (hmem l hl).2.le⟩) ?_
  intro R hR
  have hR' : R ∈ Icc (sepB D (m * n)) R₀ := ⟨hR.1, hR.2.trans hrR⟩
  refine le_trans ?_ ((hcnt hs i R hR').trans (le_of_eq (by ring)))
  exact_mod_cast Finset.card_le_card (fun l hl => by
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    exact ⟨hl.1.1, by rw [norm_sub_rev]; exact hl.2⟩)

/-- eq:count remainder rate (E5d, `s > 0`): `N⁻¹ log N · B^{-s} = log N · N^{Ds - 1} → 0` when `D s < 1`. -/
theorem tendsto_inv_mul_log_mul_sepB_rpow {s D : ℝ} (hDs : D * s < 1) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * Real.log N * sepB D N ^ (-s)) atTop (𝓝 0) := by
  have hε : 0 < 1 - D * s := by linarith
  have h1 := (tendsto_log_mul_rpow hε).comp tendsto_natCast_atTop_atTop
  have h2 := tendsto_nat_rpow_neg (e := -(1 - D * s)) (by linarith)
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [Function.comp_apply, sepB]
  rw [← Real.rpow_mul hN0.le, Real.rpow_neg hN0.le (1 - D * s), Real.rpow_sub hN0, Real.rpow_one,
    show -D * -s = D * s by ring]
  field_simp
  ring

/-- **Near field at the endpoints, pairs (`d ≥ 2`, `0 < s < d`), E5c + E5d deterministic.**
Eventually in `n`, for allowed centres and pair parameters in the compact good set, the exact motion
`Z` at `t = ±h` satisfies `Σ_{i<l} |g_s - G_{r,L}|(Z_i, Z_l) ≤ m² (n |g_s(c h)| + n · eq:count bound)`. -/
theorem nearField_endpoint_pair_pos {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    {δ : FailData d} (hδ : IsFailData d s δ) {lam : ℝ} (hlam : 0 < lam) {K : Set (PairParam d)}
    (hK : IsCompact K) (hKdom : ∀ k ∈ K, IsPairParamDomain s k) :
    ∃ c : ℝ, 0 < c ∧ ∀ r L : ℝ, 0 < r → r ≤ 1 → 2 * r ≤ δ.R₀ → 2 * δ.ρC + 4 ≤ L →
    ∀ᶠ n : ℕ in atTop,
      ∀ (Cc P : Fin n → Pos d) (q : Fin n → ℝ × Pos d × Pos d × ℝ),
        IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n Cc P →
        (∀ i, ∃ k ∈ K, ∃ w, IsPairOrbit s lam (grpSize d * n) k w ∧
          w 0 = pairCentral s lam (grpSize d * n) (q i)) →
        ∀ t : ℝ, (t = -stepH δ.H (grpSize d * n) ∨ t = stepH δ.H (grpSize d * n)) →
        ∀ Z : Config d (grpSize d * n),
          Z = exactFlowAt (odeField s lam) (-stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n)) t
              (grpConfig Cc P (fun i => groupOrbitOf s (lam / (grpSize d * n : ℕ))
                (castCfg (by simp [grpSize, hd]) (pairCentral s lam (grpSize d * n) (q i)))) 0) →
          ∑ p ∈ (Finset.univ : Finset (Fin (grpSize d * n) × Fin (grpSize d * n))).filter
              (fun p => p.1 < p.2),
            |rieszPotential s ((Z p.1).1 - (Z p.2).1) - potTr s r L (Z p.1, Z p.2)| ≤
          ((grpSize d : ℕ) : ℝ) ^ 2 * (n * |gRad s (c * stepH δ.H (grpSize d * n))| +
            n * (2 ^ s / s * ((d : ℝ) / (d - s) * (δ.C₀ * ((grpSize d * n : ℕ) : ℝ)) *
              (2 * r) ^ ((d : ℝ) - s) +
              δ.C₀ * Real.log (grpSize d * n : ℕ) * sepB δ.D (grpSize d * n) ^ (-s)))) := by
  obtain ⟨c, C, hc, hev⟩ := fv1_pairs_within_endpoint d s δ hd (Or.inl ⟨hs, hsd⟩) hδ lam hlam K hK hKdom
  refine ⟨c, hc, fun r L hr hr1 hrR hL => ?_⟩
  obtain ⟨hρC, -, -, -, -, -, -, -, -, -, -, -, -, hC₀, -, -, -, hDH, -⟩ := id hδ
  have hD : 0 < δ.D := by
    have : (0 : ℝ) < 1 / (d : ℝ) := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      positivity
    linarith [(hDH hs).1]
  have hg1 : 1 ≤ grpSize d := by simp [grpSize, hd]
  have hgN : Tendsto (fun n : ℕ => grpSize d * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hg1) tendsto_id
  have hB0 : Tendsto (fun n : ℕ => sepB δ.D (grpSize d * n)) atTop (𝓝 0) := by
    have := (tendsto_nat_rpow_neg (e := -δ.D) (by linarith)).comp hgN
    simpa [Function.comp_def, sepB] using this
  have hr' : 0 < min (2 * r) 1 := lt_min (by linarith) one_pos
  filter_upwards [hev, pair_offset_endpoint_grp hd (Or.inl ⟨hs, hsd⟩) hδ hlam hK hKdom,
    hB0.eventually (ge_mem_nhds hr'), eventually_ge_atTop 1] with n hn1 hn2 hn3 hn4
  intro Cc P q hall hq t ht Z hZ
  have hNpos : 0 < grpSize d * n := Nat.mul_pos hg1 hn4
  have hBpos := sepB_pos (D := δ.D) hNpos
  have hB2r : sepB δ.D (grpSize d * n) ≤ 2 * r := hn3.trans (min_le_left _ _)
  have hB1 : sepB δ.D (grpSize d * n) ≤ 1 := hn3.trans (min_le_right _ _)
  have hoff : ∀ a i, ‖(Z (finProdFinEquiv (a, i))).1 - Cc i‖ ≤ 2 * sepB δ.D (grpSize d * n) := by
    intro a i
    rw [hZ]
    exact hn2 Cc P q hall hq t ht a i
  obtain ⟨hCpos, hcross, hLd⟩ := cross_dist_of_offsets (m := grpSize d) (L := L) Z Cc hBpos.le hoff hall.2.1
    (fun i => (hall.1 i).1) (by linarith)
  have hwithin : ∀ i (a b : Fin (grpSize d)), a ≠ b →
      c * stepH δ.H (grpSize d * n) ≤
        ‖(Z (finProdFinEquiv (a, i))).1 - (Z (finProdFinEquiv (b, i))).1‖ := by
    intro i a b hab
    rw [hZ]
    exact (hn1 Cc P q hall hq t ht i a b hab).1
  refine (nearField_sum_le Z Cc hs.le hr hr1 (by linarith) (mul_pos hc (stepH_pos hNpos)) hwithin
    hCpos hcross hLd).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  calc ∑ i, ∑ l ∈ Finset.univ.filter (· ≠ i),
        (if ‖Cc i - Cc l‖ < 2 * r then gRad s (‖Cc i - Cc l‖ / 2) else 0)
      ≤ ∑ _i : Fin n, 2 ^ s / s * ((d : ℝ) / (d - s) * (δ.C₀ * ((grpSize d * n : ℕ) : ℝ)) *
          (2 * r) ^ ((d : ℝ) - s) +
          δ.C₀ * Real.log (grpSize d * n : ℕ) * sepB δ.D (grpSize d * n) ^ (-s)) :=
        Finset.sum_le_sum fun i _ =>
          cross_sum_le_of_allowed hs hsd hC₀.le hBpos hB2r hrR hall i
    _ = _ := by simp

/-- A pair sum of a symmetric two-body function over `i < l` is twice-counted by the off-diagonal sum. -/
theorem two_mul_sum_filter_lt {N : ℕ} (ψ : Fin N → Fin N → ℝ) (hψ : ∀ a b, ψ a b = ψ b a) :
    2 * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2), ψ p.1 p.2 =
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2), ψ p.1 p.2 := by
  classical
  set S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)
  set S' := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1)
  have hswap : ∑ p ∈ S, ψ p.1 p.2 = ∑ p ∈ S', ψ p.1 p.2 :=
    Finset.sum_equiv (Equiv.prodComm _ _) (by intro p; simp [S, S']) (by intro p _; exact hψ _ _)
  have hdisj : Disjoint S S' := Finset.disjoint_filter.2 fun p _ h1 h2 => lt_asymm h1 h2
  have hunion : S ∪ S' = (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2) := by
    ext p
    simp only [S, S', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (ne_iff_lt_or_gt).symm
  rw [← hunion, Finset.sum_union hdisj, ← hswap]
  ring

/-- Relabelling invariance of a symmetric pair sum over `i < l`. -/
theorem sum_filter_lt_comp_perm {N : ℕ} (ψ : Fin N → Fin N → ℝ) (hψ : ∀ a b, ψ a b = ψ b a)
    (σ : Equiv.Perm (Fin N)) :
    ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2), ψ (σ p.1) (σ p.2) =
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2), ψ p.1 p.2 := by
  have h1 := two_mul_sum_filter_lt (fun a b => ψ (σ a) (σ b)) (fun a b => hψ _ _)
  have h2 := two_mul_sum_filter_lt ψ hψ
  have h3 : ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2),
      ψ (σ p.1) (σ p.2) =
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2), ψ p.1 p.2 :=
    Finset.sum_equiv (σ.prodCongr σ) (by intro p; simp)
      (by intro p _; rfl)
  linarith

/-- The near-field functional of E5c/E5d, `ofReal (N⁻² Σ_{i<l} |g_s - G_{r,L}|(Z_i, Z_l))`, is
measurable, relabelling invariant and `S`-invariant (the hypotheses of E1). -/
theorem nearField_functional_props {d N : ℕ} (s r L : ℝ) :
    Measurable (fun Z : Config d N => ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹ *
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
        |rieszPotential s ((Z p.1).1 - (Z p.2).1) - potTr s r L (Z p.1, Z p.2)|)) ∧
    (∀ (σ : Equiv.Perm (Fin N)) (Z : Config d N),
      ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹ *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
          |rieszPotential s (((Z ∘ σ) p.1).1 - ((Z ∘ σ) p.2).1) -
            potTr s r L ((Z ∘ σ) p.1, (Z ∘ σ) p.2)|) =
      ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹ *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
          |rieszPotential s ((Z p.1).1 - (Z p.2).1) - potTr s r L (Z p.1, Z p.2)|)) ∧
    (∀ Z : Config d N,
      ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹ *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
          |rieszPotential s (srcS d (Z p.1).1 - srcS d (Z p.2).1) -
            potTr s r L ((srcS d (Z p.1).1, srcS d (Z p.1).2), (srcS d (Z p.2).1, srcS d (Z p.2).2))|) =
      ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹ *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
          |rieszPotential s ((Z p.1).1 - (Z p.2).1) - potTr s r L (Z p.1, Z p.2)|)) := by
  refine ⟨?_, fun σ Z => ?_, fun Z => ?_⟩
  · refine ENNReal.measurable_ofReal.comp (measurable_const.mul (Finset.measurable_sum _ fun p _ => ?_))
    have hp : Measurable fun Z : Config d N => (Z p.1, Z p.2) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    exact (((measurable_rieszPotential_diff (d := d) s).comp hp).sub
      ((measurable_potTr (d := d) s r L).comp hp)).abs
  · congr 2
    exact sum_filter_lt_comp_perm
      (fun a b => |rieszPotential s ((Z a).1 - (Z b).1) - potTr s r L (Z a, Z b)|)
      (fun a b => by
        simp only [rieszPotential, potTr]
        rw [norm_sub_rev (Z a).1 (Z b).1]) σ
  · congr 2
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [rieszPotential, potTr, ← map_sub, LinearIsometryEquiv.norm_map]

/-- **Near field in mean, pairs (`d ≥ 2`, `0 < s < d`), E5c + E5d under the failure law.**
Through E1 (`fv5e_lintegral_failLaw_le`, unconditional) and E2 (`fv5e_ae_goodSet` with the I1-K set of
`pairCentral_compact`), the deterministic endpoint bound integrates: eventually in `n`,
`∫⁻ ofReal(N⁻² Σ_{i<l} |g_s - G_{r,L}|) d(failLaw) ≤ ofReal(N⁻² · m² (n |g_s(c h)| + n · eq:count))`. -/
theorem nearField_lintegral_pair_pos {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    {δ : FailData d} (hδ : IsFailData d s δ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧ ∀ r L : ℝ, 0 < r → r ≤ 1 → 2 * r ≤ δ.R₀ → 2 * δ.ρC + 4 ≤ L → ∀ j : ℕ,
    ∀ᶠ n : ℕ in atTop,
      ∫⁻ Z, ENNReal.ofReal ((((grpSize d * n : ℕ) : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ (Finset.univ : Finset (Fin (grpSize d * n) × Fin (grpSize d * n))).filter
              (fun p => p.1 < p.2),
            |rieszPotential s ((Z p.1).1 - (Z p.2).1) - potTr s r L (Z p.1, Z p.2)|)
          ∂(failLaw δ s j lam n) ≤
        ENNReal.ofReal ((((grpSize d * n : ℕ) : ℝ) ^ 2)⁻¹ *
          (((grpSize d : ℕ) : ℝ) ^ 2 * (n * |gRad s (c * stepH δ.H (grpSize d * n))| +
            n * (2 ^ s / s * ((d : ℝ) / (d - s) * (δ.C₀ * ((grpSize d * n : ℕ) : ℝ)) *
              (2 * r) ^ ((d : ℝ) - s) +
              δ.C₀ * Real.log (grpSize d * n : ℕ) * sepB δ.D (grpSize d * n) ^ (-s)))))) := by
  have hsr : (0 < s ∧ s < d) ∨ s = 0 := Or.inl ⟨hs, hsd⟩
  obtain ⟨K, hK, hKdom, hKae⟩ := KineticRiesz.Impl.LaneD.PairCompact.pairCentral_compact d s δ hd hsr hδ
  obtain ⟨c, hc, hdet⟩ := nearField_endpoint_pair_pos hd hs hsd hδ hlam hK hKdom
  refine ⟨c, hc, fun r L hr hr1 hrR hL j => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := id hδ
  obtain ⟨-, hπ0, hπ1, -, -, -, hϑ0, hϑ1, -, ε, hcap⟩ := hpair hd
  obtain ⟨-, -, -, -, hg0, -, hg1, -⟩ := hcap
  have := isProbabilityMeasure_pairParamLaw δ.π δ.ϑ δ.g hπ0 hπ1 hϑ0 hϑ1 hg0 hg1
  filter_upwards [hdet r L hr hr1 hrR hL, eventually_allowed_ne_zero (Or.inl ⟨hs, hsd⟩) hδ j,
    eventually_ge_atTop 1] with n hn hA hn1
  obtain ⟨hGm, hGσ, hGS⟩ := nearField_functional_props (d := d) (N := grpSize d * n) s r L
  have hA0 := hA (pairParamLaw δ.π δ.ϑ δ.g)
  set b : ℝ≥0∞ := ENNReal.ofReal ((((grpSize d * n : ℕ) : ℝ) ^ 2)⁻¹ *
          (((grpSize d : ℕ) : ℝ) ^ 2 * (n * |gRad s (c * stepH δ.H (grpSize d * n))| +
            n * (2 ^ s / s * ((d : ℝ) / (d - s) * (δ.C₀ * ((grpSize d * n : ℕ) : ℝ)) *
              (2 * r) ^ ((d : ℝ) - s) +
              δ.C₀ * Real.log (grpSize d * n : ℕ) * sepB δ.D (grpSize d * n) ^ (-s)))))) with hb
  set μ := Measure.pi (fun _ : Fin n => (cpLaw δ j).prod (pairParamLaw δ.π δ.ϑ δ.g)) with hμ
  have : IsProbabilityMeasure (cpLaw δ j) := isProbabilityMeasure_cpLaw hδ j
  have hAm := measurableSet_allowed_fst (Θ := ℝ × Pos d × Pos d × ℝ) hsr δ.D δ.ρC δ.ρP δ.C₀ δ.R₀
    δ.r δ.ρ₄ δ.c₄ (grpSize d) n
  have hgood := fv5e_ae_goodSet d s δ hd hsr hδ K hKae j lam hlam n hn1
  refine (fv5e_lintegral_failLaw_le d s δ hd hsr hδ j lam hlam n _ hGm hGσ hGS hA0).trans
    (le_trans (mul_le_mul' le_rfl (lintegral_mono_ae (g := fun _ => b) ?_)) (le_of_eq ?_))
  · filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem hAm] with ω hωg hωA
    calc _ ≤ (2 : ℝ≥0∞)⁻¹ * (b + b) := by
          gcongr
          · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (hn _ _ (fun i => (ω i).2) hωA hωg _ (Or.inl rfl) _ rfl) (by positivity))
          · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (hn _ _ (fun i => (ω i).2) hωA hωg _ (Or.inr rfl) _ rfl) (by positivity))
      _ = b := by
          rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  · rw [setLIntegral_const, mul_comm b, ← mul_assoc, ENNReal.inv_mul_cancel hA0 (measure_ne_top _ _),
      one_mul]

section Unif

variable {d : ℕ}

/-- `cpLaw_fst_lintegral_le` with the density constant uniform in the restriction index `j`
(the restricted centre density is `≤ sup rC / ∫_{B(ρC/2)} rC` for every `j`, since the restriction
radius is `≥ ρC/2`). -/
theorem cpLaw_fst_lintegral_le_unif {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ, ∀ {Θ : Type} [MeasurableSpace Θ] (θ : Measure Θ) [IsProbabilityMeasure θ]
      (h : Pos d → ℝ≥0∞), Measurable h →
        ∫⁻ y, h y.1.1 ∂((cpLaw δ j).prod θ) ≤ ENNReal.ofReal M * ∫⁻ x, h x := by
  have hδ' := hδ
  obtain ⟨hρC, hρP, hCs, hPs, hCpos, hC0, hPpos, hP0, hC1, hP1, -⟩ := hδ'
  have hnn : ∀ x : Pos d, 0 ≤ δ.rC ‖x‖ := fun x => by
    rcases lt_or_ge ‖x‖ δ.ρC with h | h
    · exact (hCpos x h).le
    · exact (hC0 x h).ge
  have hnnP : ∀ x : Pos d, 0 ≤ δ.rP ‖x‖ := fun x => by
    rcases lt_or_ge ‖x‖ δ.ρP with h | h
    · exact (hPpos x h).le
    · exact (hP0 x h).ge
  have hcs : HasCompactSupport fun x : Pos d => δ.rC ‖x‖ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) δ.ρC) fun x hx => by
      apply hC0
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact hx.le
  obtain ⟨Mc, hMc⟩ := hCs.continuous.bddAbove_range_of_hasCompactSupport hcs
  have hMcx : ∀ x : Pos d, δ.rC ‖x‖ ≤ Mc := fun x => hMc ⟨x, rfl⟩
  have hMc0 : 0 ≤ Mc := (hnn 0).trans (hMcx 0)
  have hZ₀ := FailEnt.integral_ball_pos (d := d) δ.rC (r := δ.ρC / 2) (by positivity)
    (by linarith) hCs.continuous hnn hCpos
  set Z₀ : ℝ := ∫ x in Metric.closedBall (0 : Pos d) (δ.ρC / 2), δ.rC ‖x‖
  have hint : Integrable fun x : Pos d => δ.rC ‖x‖ :=
    hCs.continuous.integrable_of_hasCompactSupport hcs
  refine ⟨Mc / Z₀, div_nonneg hMc0 hZ₀.le, ?_⟩
  intro j Θ _ θ _ h hh
  obtain ⟨hj1, hj2⟩ := FailEnt.restr_factor j
  set r : ℝ := (1 - 1 / ((j : ℝ) + 2)) * δ.ρC
  have hr2 : δ.ρC / 2 ≤ r := by
    have := mul_le_mul_of_nonneg_right hj1 hρC.le
    linarith
  have hZle : Z₀ ≤ ∫ x in Metric.closedBall (0 : Pos d) r, δ.rC ‖x‖ :=
    setIntegral_mono_set hint.integrableOn (ae_of_all _ fun x => hnn x)
      (Metric.closedBall_subset_closedBall hr2).eventuallyLE
  have hZP := FailEnt.integral_ball_pos (d := d) δ.rP (r := (1 - 1 / ((j : ℝ) + 2)) * δ.ρP)
    (mul_pos (by linarith) hρP) (by nlinarith) hPs.continuous hnnP hPpos
  have hcp := FailEnt.cpLaw_eq_densLaw hδ j
  have := Impl.Deletion.isProbabilityMeasure_densLaw (FailEnt.isProbDens_restrDens δ.rP hPs.continuous hnnP hZP)
  have hle : ∀ x : Pos d, FailEnt.restrDens δ.rC r x ≤ Mc / Z₀ := fun x =>
    FailEnt.restrDens_le δ.rC hMcx hMc0 hZ₀ hZle x
  have hdens : densLaw (FailEnt.restrDens δ.rC r) ≤ ENNReal.ofReal (Mc / Z₀) • volume :=
    Measure.le_iff'.2 fun A => by
      simpa [Measure.smul_apply, smul_eq_mul] using Impl.Deletion.densLaw_le _ hle A
  calc ∫⁻ y, h y.1.1 ∂((cpLaw δ j).prod θ)
      = ∫⁻ x, ∫⁻ _t, h x.1 ∂θ ∂(cpLaw δ j) :=
        lintegral_prod _ (hh.comp (measurable_fst.comp measurable_fst)).aemeasurable
    _ = ∫⁻ x, h x.1 ∂(cpLaw δ j) := by
        congr 1; funext x; rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ x, ∫⁻ _v, h x ∂densLaw (FailEnt.restrDens δ.rP ((1 - 1 / ((j : ℝ) + 2)) * δ.ρP))
          ∂densLaw (FailEnt.restrDens δ.rC r) := by
        rw [hcp]; exact lintegral_prod _ (hh.comp measurable_fst).aemeasurable
    _ = ∫⁻ x, h x ∂densLaw (FailEnt.restrDens δ.rC r) := by
        congr 1; funext x; rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ x, h x ∂(ENNReal.ofReal (Mc / Z₀) • volume) := lintegral_mono' hdens le_rfl
    _ = ENNReal.ofReal (Mc / Z₀) * ∫⁻ x, h x := lintegral_smul_measure _ _

/-- `centre_log_deletion_zero` (Fv2, `s = 0`) with the constant `K` uniform in the restriction
index `j` (same proof, with `cpLaw_fst_lintegral_le_unif`). -/
theorem centre_log_deletion_zero_unif (hd : 2 ≤ d) {δ : FailData d} (hδ : IsFailData d 0 δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j : ℕ, ∀ᶠ n : ℕ in atTop, ∀ {Θ : Type} [MeasurableSpace Θ] (θ : Measure Θ)
      [IsProbabilityMeasure θ], ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ∫⁻ ω, ∑ i, ∑ l ∈ Finset.univ.filter (· ≠ i),
            ENNReal.ofReal (nearLog (2 * ε) ((ω i).1.1 - (ω l).1.1))
          ∂(Measure.pi fun _ : Fin n => (cpLaw δ j).prod θ)[|{ω |
            IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
              (fun i => (ω i).1.1) (fun i => (ω i).1.2)}] ≤
          ENNReal.ofReal (K * n ^ 2 * (ε ^ d * (1 + |Real.log ε|))) := by
  obtain ⟨M, hM0, hMj⟩ := cpLaw_fst_lintegral_le_unif hδ
  set V := (volume : Measure (Pos d)).real (Metric.ball 0 1)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨4 * M * V * 2 ^ d, by positivity, fun j => ?_⟩
  have := isProbabilityMeasure_cpLaw hδ j
  have hlt : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.2 ENNReal.one_lt_two
  filter_upwards [(FailEnt.allowed_zero_tendsto hd hδ j).eventually (lt_mem_nhds hlt)] with n hn
  intro Θ _ θ _ ε hε hε2
  have hA := FailEnt.allowed_zero_prod_eq δ j n θ
  have hR : 0 < 2 * ε := by linarith
  have hR1 : 2 * ε ≤ 1 := by linarith
  set b : ℝ := M * (V * (2 * ε) ^ d * (2 - Real.log (2 * ε))) with hbdef
  have hF : Measurable (Function.uncurry fun (x y : (Pos d × Pos d) × Θ) =>
      ENNReal.ofReal (nearLog (2 * ε) (x.1.1 - y.1.1))) :=
    ENNReal.measurable_ofReal.comp ((measurable_nearLog _).comp
      ((measurable_fst.comp (measurable_fst.comp measurable_fst)).sub
        (measurable_fst.comp (measurable_fst.comp measurable_snd))))
  have hb : ∀ x : (Pos d × Pos d) × Θ,
      ∫⁻ y, ENNReal.ofReal (nearLog (2 * ε) (x.1.1 - y.1.1)) ∂((cpLaw δ j).prod θ) ≤
        ENNReal.ofReal b := by
    intro x
    refine (hMj j θ (fun c' => ENNReal.ofReal (nearLog (2 * ε) (x.1.1 - c')))
      (ENNReal.measurable_ofReal.comp ((measurable_nearLog _).comp
        (measurable_const.sub measurable_id)))).trans ?_
    rw [ENNReal.ofReal_mul hM0]
    gcongr
    exact lintegral_nearLog_sub_le (by omega) x.1.1 hR hR1
  clear_value b
  have hmain := lintegral_cond_sum_pairs_le ((cpLaw δ j).prod θ)
    {ω : Fin n → (Pos d × Pos d) × Θ | IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄
      (grpSize d) n (fun i => (ω i).1.1) (fun i => (ω i).1.2)}
    (by rw [hA]; exact hn.le) hF hb
  refine hmain.trans (le_of_eq_of_le (b := ENNReal.ofReal (2 * ((n : ℝ) ^ 2 * b))) ?_
    (ENNReal.ofReal_le_ofReal ?_))
  · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  · have hlog : Real.log (2 * ε) = Real.log 2 + Real.log ε := Real.log_mul two_ne_zero hε.ne'
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hle : 2 - Real.log (2 * ε) ≤ 2 * (1 + |Real.log ε|) := by
      rw [hlog]; linarith [neg_abs_le (Real.log ε), abs_nonneg (Real.log ε)]
    have hpow : (2 * ε) ^ d = 2 ^ d * ε ^ d := mul_pow _ _ _
    have hεd : 0 ≤ ε ^ d := by positivity
    calc 2 * ((n : ℝ) ^ 2 * b)
        = 2 * (n : ℝ) ^ 2 * M * V * (2 ^ d * ε ^ d) * (2 - Real.log (2 * ε)) := by
          rw [hbdef, ← hpow]; ring
      _ ≤ 2 * (n : ℝ) ^ 2 * M * V * (2 ^ d * ε ^ d) * (2 * (1 + |Real.log ε|)) := by gcongr
      _ = 4 * M * V * 2 ^ d * n ^ 2 * (ε ^ d * (1 + |Real.log ε|)) := by ring

end Unif

theorem nearLog_nonneg {d : ℕ} {R : ℝ} (hR1 : R ≤ 1) (z : Pos d) : 0 ≤ nearLog R z := by
  unfold nearLog
  by_cases hz : z ∈ Metric.ball (0 : Pos d) R
  · rw [indicator_of_mem hz]
    have h1 : ‖z‖ ≤ 1 := ((mem_ball_zero_iff.1 hz).le).trans hR1
    linarith [Real.log_nonpos (norm_nonneg z) h1]
  · rw [indicator_of_notMem hz]

/-- `1_{x < 2r} g_0(x / 2) ≤ nearLog (2r)` (`log 2 < 1`). -/
theorem ite_gRad_zero_le_nearLog {d : ℕ} {r : ℝ} (hr1 : 2 * r ≤ 1) (z : Pos d) (hz : 0 < ‖z‖) :
    (if ‖z‖ < 2 * r then gRad 0 (‖z‖ / 2) else 0) ≤ nearLog (2 * r) z := by
  split_ifs with h
  · rw [nearLog, indicator_of_mem (mem_ball_zero_iff.2 h)]
    simp only [gRad, ite_true]
    rw [Real.log_div hz.ne' two_ne_zero]
    linarith [Real.log_two_lt_d9]
  · exact nearLog_nonneg hr1 z

/-- **Near field at the endpoints, pairs, `s = 0` (`d ≥ 2`), E5c + E5d deterministic.** Eventually in
`n`, for allowed centres and parameters in the good set, at `t = ±h`:
`Σ_{i<l} |g_0 - G_{r,L}|(Z_i, Z_l) ≤ m² (n |g_0(c h)| + Σ_i Σ_{l ≠ i} nearLog (2r) (C_i - C_l))`. -/
theorem nearField_endpoint_pair_zero {d : ℕ} (hd : 2 ≤ d)
    {δ : FailData d} (hδ : IsFailData d 0 δ) {lam : ℝ} (hlam : 0 < lam) {K : Set (PairParam d)}
    (hK : IsCompact K) (hKdom : ∀ k ∈ K, IsPairParamDomain 0 k) :
    ∃ c : ℝ, 0 < c ∧ ∀ r L : ℝ, 0 < r → r ≤ 1 / 2 → 2 * δ.ρC + 4 ≤ L →
    ∀ᶠ n : ℕ in atTop,
      ∀ (Cc P : Fin n → Pos d) (q : Fin n → ℝ × Pos d × Pos d × ℝ),
        IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n Cc P →
        (∀ i, ∃ k ∈ K, ∃ w, IsPairOrbit 0 lam (grpSize d * n) k w ∧
          w 0 = pairCentral 0 lam (grpSize d * n) (q i)) →
        ∀ t : ℝ, (t = -stepH δ.H (grpSize d * n) ∨ t = stepH δ.H (grpSize d * n)) →
        ∀ Z : Config d (grpSize d * n),
          Z = exactFlowAt (odeField 0 lam) (-stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n)) t
              (grpConfig Cc P (fun i => groupOrbitOf 0 (lam / (grpSize d * n : ℕ))
                (castCfg (by simp [grpSize, hd]) (pairCentral 0 lam (grpSize d * n) (q i)))) 0) →
          ∑ p ∈ (Finset.univ : Finset (Fin (grpSize d * n) × Fin (grpSize d * n))).filter
              (fun p => p.1 < p.2),
            |rieszPotential 0 ((Z p.1).1 - (Z p.2).1) - potTr 0 r L (Z p.1, Z p.2)| ≤
          ((grpSize d : ℕ) : ℝ) ^ 2 * (n * |gRad 0 (c * stepH δ.H (grpSize d * n))| +
            ∑ i, ∑ l ∈ Finset.univ.filter (· ≠ i), nearLog (2 * r) (Cc i - Cc l)) := by
  obtain ⟨c, C, hc, hev⟩ := fv1_pairs_within_endpoint d 0 δ hd (Or.inr rfl) hδ lam hlam K hK hKdom
  refine ⟨c, hc, fun r L hr hr2 hL => ?_⟩
  obtain ⟨hρC, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hDH0⟩ := id hδ
  have hD : 0 < δ.D := by rw [(hDH0 rfl).1]; norm_num
  have hg1 : 1 ≤ grpSize d := by simp [grpSize, hd]
  have hgN : Tendsto (fun n : ℕ => grpSize d * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hg1) tendsto_id
  have hB0 : Tendsto (fun n : ℕ => sepB δ.D (grpSize d * n)) atTop (𝓝 0) := by
    have := (tendsto_nat_rpow_neg (e := -δ.D) (by linarith)).comp hgN
    simpa [Function.comp_def, sepB] using this
  filter_upwards [hev, pair_offset_endpoint_grp hd (Or.inr rfl) hδ hlam hK hKdom,
    hB0.eventually (ge_mem_nhds one_pos), eventually_ge_atTop 1] with n hn1 hn2 hn3 hn4
  intro Cc P q hall hq t ht Z hZ
  have hNpos : 0 < grpSize d * n := Nat.mul_pos hg1 hn4
  have hBpos := sepB_pos (D := δ.D) hNpos
  have hoff : ∀ a i, ‖(Z (finProdFinEquiv (a, i))).1 - Cc i‖ ≤ 2 * sepB δ.D (grpSize d * n) := by
    intro a i
    rw [hZ]
    exact hn2 Cc P q hall hq t ht a i
  obtain ⟨hCpos, hcross, hLd⟩ := cross_dist_of_offsets (m := grpSize d) (L := L) Z Cc hBpos.le hoff
    hall.2.1 (fun i => (hall.1 i).1) (by linarith)
  have hwithin : ∀ i (a b : Fin (grpSize d)), a ≠ b →
      c * stepH δ.H (grpSize d * n) ≤
        ‖(Z (finProdFinEquiv (a, i))).1 - (Z (finProdFinEquiv (b, i))).1‖ := by
    intro i a b hab
    rw [hZ]
    exact (hn1 Cc P q hall hq t ht i a b hab).1
  refine (nearField_sum_le Z Cc le_rfl hr (by linarith) (by linarith) (mul_pos hc (stepH_pos hNpos))
    hwithin hCpos hcross hLd).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l hl => ?_
  have hil : l ≠ i := (Finset.mem_filter.1 hl).2
  exact ite_gRad_zero_le_nearLog (by linarith) (Cc i - Cc l) (hCpos i l hil.symm)

/-- **Near field in mean, pairs, `s = 0` (`d ≥ 2`), E5c + E5d under the failure law.** Through E1, E2
(I1-K) and the two-centre deletion with a constant uniform in `j` (`centre_log_deletion_zero_unif`):
eventually in `n`, `∫⁻ ofReal(N⁻² Σ_{i<l} |g_0 - G_{r,L}|) d(failLaw) ≤
ofReal(N⁻² m² n |g_0(c h)|) + ofReal(N⁻² m²) · ofReal(K₀ n² r^d (1 + |log r|))`. -/
theorem nearField_lintegral_pair_zero {d : ℕ} (hd : 2 ≤ d)
    {δ : FailData d} (hδ : IsFailData d 0 δ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ r L : ℝ, 0 < r → r ≤ 1 / 2 → 2 * δ.ρC + 4 ≤ L →
    ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      ∫⁻ Z, ENNReal.ofReal ((((grpSize d * n : ℕ) : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ (Finset.univ : Finset (Fin (grpSize d * n) × Fin (grpSize d * n))).filter
              (fun p => p.1 < p.2),
            |rieszPotential 0 ((Z p.1).1 - (Z p.2).1) - potTr 0 r L (Z p.1, Z p.2)|)
          ∂(failLaw δ 0 j lam n) ≤
        ENNReal.ofReal ((((grpSize d * n : ℕ) : ℝ) ^ 2)⁻¹ * ((grpSize d : ℕ) : ℝ) ^ 2 *
            (n * |gRad 0 (c * stepH δ.H (grpSize d * n))|)) +
          ENNReal.ofReal ((((grpSize d * n : ℕ) : ℝ) ^ 2)⁻¹ * ((grpSize d : ℕ) : ℝ) ^ 2) *
            ENNReal.ofReal (K₀ * n ^ 2 * (r ^ d * (1 + |Real.log r|))) := by
  have hsr : (0 < (0 : ℝ) ∧ (0 : ℝ) < d) ∨ (0 : ℝ) = 0 := Or.inr rfl
  obtain ⟨K, hK, hKdom, hKae⟩ := KineticRiesz.Impl.LaneD.PairCompact.pairCentral_compact d 0 δ hd hsr hδ
  obtain ⟨c, hc, hdet⟩ := nearField_endpoint_pair_zero hd hδ hlam hK hKdom
  obtain ⟨K₀, hK₀, hdel⟩ := centre_log_deletion_zero_unif hd hδ
  refine ⟨c, hc, K₀, hK₀, fun r L hr hr2 hL j => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := id hδ
  obtain ⟨-, hπ0, hπ1, -, -, -, hϑ0, hϑ1, -, ε, hcap⟩ := hpair hd
  obtain ⟨-, -, -, -, hg0, -, hg1, -⟩ := hcap
  have := isProbabilityMeasure_pairParamLaw δ.π δ.ϑ δ.g hπ0 hπ1 hϑ0 hϑ1 hg0 hg1
  have : IsProbabilityMeasure (cpLaw δ j) := isProbabilityMeasure_cpLaw hδ j
  filter_upwards [hdet r L hr hr2 hL, eventually_allowed_ne_zero (Or.inr ⟨rfl, hd⟩) hδ j,
    eventually_ge_atTop 1, hdel j] with n hn hA hn1 hD
  obtain ⟨hGm, hGσ, hGS⟩ := nearField_functional_props (d := d) (N := grpSize d * n) 0 r L
  have hA0 := hA (pairParamLaw δ.π δ.ϑ δ.g)
  set μ := Measure.pi (fun _ : Fin n => (cpLaw δ j).prod (pairParamLaw δ.π δ.ϑ δ.g)) with hμ
  set A := {ω : Fin n → (Pos d × Pos d) × (ℝ × Pos d × Pos d × ℝ) |
    IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
      (fun i => (ω i).1.1) (fun i => (ω i).1.2)} with hAdef
  have hAm : MeasurableSet A := measurableSet_allowed_fst (Θ := ℝ × Pos d × Pos d × ℝ) hsr δ.D δ.ρC
    δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
  have hgood := fv5e_ae_goodSet d 0 δ hd hsr hδ K hKae j lam hlam n hn1
  set a : ℝ≥0∞ := ENNReal.ofReal ((((grpSize d * n : ℕ) : ℝ) ^ 2)⁻¹ * ((grpSize d : ℕ) : ℝ) ^ 2 *
            (n * |gRad 0 (c * stepH δ.H (grpSize d * n))|)) with ha
  set κ : ℝ≥0∞ := ENNReal.ofReal ((((grpSize d * n : ℕ) : ℝ) ^ 2)⁻¹ * ((grpSize d : ℕ) : ℝ) ^ 2)
    with hκ
  set F : (Fin n → (Pos d × Pos d) × (ℝ × Pos d × Pos d × ℝ)) → ℝ≥0∞ := fun ω =>
    a + κ * ∑ i, ∑ l ∈ Finset.univ.filter (· ≠ i),
      ENNReal.ofReal (nearLog (2 * r) ((ω i).1.1 - (ω l).1.1)) with hF
  have hNn : (0 : ℝ) ≤ (((grpSize d * n : ℕ) : ℝ) ^ 2)⁻¹ * ((grpSize d : ℕ) : ℝ) ^ 2 := by positivity
  have hpt : ∀ ω, ∀ x : ℝ, x ≤ ((grpSize d : ℕ) : ℝ) ^ 2 *
        (n * |gRad 0 (c * stepH δ.H (grpSize d * n))| +
          ∑ i, ∑ l ∈ Finset.univ.filter (· ≠ i), nearLog (2 * r) ((ω i).1.1 - (ω l).1.1)) →
      ENNReal.ofReal ((((grpSize d * n : ℕ) : ℝ) ^ 2)⁻¹ * x) ≤ F ω := by
    intro ω x hx
    have hS : 0 ≤ ∑ i, ∑ l ∈ Finset.univ.filter (· ≠ i), nearLog (2 * r) ((ω i).1.1 - (ω l).1.1) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => nearLog_nonneg (by linarith) _
    calc ENNReal.ofReal ((((grpSize d * n : ℕ) : ℝ) ^ 2)⁻¹ * x)
        ≤ ENNReal.ofReal ((((grpSize d * n : ℕ) : ℝ) ^ 2)⁻¹ * ((grpSize d : ℕ) : ℝ) ^ 2 *
            (n * |gRad 0 (c * stepH δ.H (grpSize d * n))|) +
            (((grpSize d * n : ℕ) : ℝ) ^ 2)⁻¹ * ((grpSize d : ℕ) : ℝ) ^ 2 *
            ∑ i, ∑ l ∈ Finset.univ.filter (· ≠ i), nearLog (2 * r) ((ω i).1.1 - (ω l).1.1)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_left hx
            (inv_nonneg.2 (sq_nonneg (((grpSize d * n : ℕ) : ℝ))))
          linarith
      _ = F ω := by
          rw [ENNReal.ofReal_add (mul_nonneg hNn (by positivity)) (mul_nonneg hNn hS)]
          refine congrArg₂ (· + ·) rfl ?_
          rw [ENNReal.ofReal_mul hNn, ENNReal.ofReal_sum_of_nonneg (fun i _ =>
            Finset.sum_nonneg fun l _ => nearLog_nonneg (by linarith) _)]
          refine congrArg (κ * ·) (Finset.sum_congr rfl fun i _ => ?_)
          exact ENNReal.ofReal_sum_of_nonneg fun l _ => nearLog_nonneg (by linarith) _
  have hcondP : IsProbabilityMeasure (μ[|A]) :=
    cond_isProbabilityMeasure_of_finite hA0 (measure_ne_top _ _)
  refine (fv5e_lintegral_failLaw_le d 0 δ hd hsr hδ j lam hlam n _ hGm hGσ hGS hA0).trans
    (le_trans (mul_le_mul' le_rfl (lintegral_mono_ae (g := F) ?_)) ?_)
  · filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem hAm] with ω hωg hωA
    calc _ ≤ (2 : ℝ≥0∞)⁻¹ * (F ω + F ω) := by
          gcongr
          · exact hpt ω _ (hn _ _ (fun i => (ω i).2) hωA hωg _ (Or.inl rfl) _ rfl)
          · exact hpt ω _ (hn _ _ (fun i => (ω i).2) hωA hωg _ (Or.inr rfl) _ rfl)
      _ = F ω := by
          rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  · calc (μ A)⁻¹ * ∫⁻ ω in A, F ω ∂μ = ∫⁻ ω, F ω ∂(μ[|A]) := by
          rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
      _ = a + κ * ∫⁻ ω, ∑ i, ∑ l ∈ Finset.univ.filter (· ≠ i),
            ENNReal.ofReal (nearLog (2 * r) ((ω i).1.1 - (ω l).1.1)) ∂(μ[|A]) := by
          rw [hF, lintegral_add_left (f := fun _ => a) measurable_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]
      _ ≤ a + κ * ENNReal.ofReal (K₀ * n ^ 2 * (r ^ d * (1 + |Real.log r|))) := by
          gcongr
          exact hD (pairParamLaw δ.π δ.ϑ δ.g) r hr hr2

/-- **Near field at the endpoints, triples (`d = 1`, `0 < s < 1`), E5c + E5d deterministic.** For
dispersing data, eventually in `n`, for allowed centres and central phases in the support of `χ`, at
`t = ±h`: `Σ_{i<l} |g_s - G_{r,L}|(Z_i, Z_l) ≤ m² (n |g_s(c h)| + n · eq:count bound)`. -/
theorem nearField_endpoint_triple {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {δ : FailData 1}
    (hδ : IsFailData 1 s δ) (hDisp : IsFailData1Disp s δ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧ ∀ r L : ℝ, 0 < r → r ≤ 1 → 2 * r ≤ δ.R₀ → 2 * δ.ρC + 4 ≤ L →
    ∀ᶠ n : ℕ in atTop,
      ∀ (Cc P : Fin n → Pos 1) (Y : Fin n → Config 1 2),
        IsAllowedCenters 1 s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize 1) n Cc P →
        (∀ i, Y i ∈ tsupport δ.χ) →
        ∀ t : ℝ, (t = -stepH δ.H (grpSize 1 * n) ∨ t = stepH δ.H (grpSize 1 * n)) →
        ∀ Z : Config 1 (grpSize 1 * n),
          Z = exactFlowAt (odeField s lam) (-stepH δ.H (grpSize 1 * n)) (stepH δ.H (grpSize 1 * n)) t
              (grpConfig Cc P (fun i => groupOrbitOf s (lam / (grpSize 1 * n : ℕ))
                (tripleInt s lam (grpSize 1 * n) (Y i))) 0) →
          ∑ p ∈ (Finset.univ : Finset (Fin (grpSize 1 * n) × Fin (grpSize 1 * n))).filter
              (fun p => p.1 < p.2),
            |rieszPotential s ((Z p.1).1 - (Z p.2).1) - potTr s r L (Z p.1, Z p.2)| ≤
          ((grpSize 1 : ℕ) : ℝ) ^ 2 * (n * |gRad s (c * stepH δ.H (grpSize 1 * n))| +
            n * (2 ^ s / s * (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) - s) *
              (δ.C₀ * ((grpSize 1 * n : ℕ) : ℝ)) * (2 * r) ^ (((1 : ℕ) : ℝ) - s) +
              δ.C₀ * Real.log (grpSize 1 * n : ℕ) * sepB δ.D (grpSize 1 * n) ^ (-s)))) := by
  obtain ⟨c, hc, hev⟩ := triple_within_endpoint hs hs1 hδ hDisp hlam
  refine ⟨c, hc, fun r L hr hr1 hrR hL => ?_⟩
  obtain ⟨hρC, -, -, -, -, -, -, -, -, -, -, -, -, hC₀, -, -, -, hDH, -⟩ := id hδ
  have hsd : s < ((1 : ℕ) : ℝ) := by exact_mod_cast hs1
  have hD : 0 < δ.D := by linarith [(hDH hs).1, show (0 : ℝ) < 1 / ((1 : ℕ) : ℝ) by norm_num]
  have hg1 : 1 ≤ grpSize 1 := by simp [grpSize]
  have hgN : Tendsto (fun n : ℕ => grpSize 1 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hg1) tendsto_id
  have hB0 : Tendsto (fun n : ℕ => sepB δ.D (grpSize 1 * n)) atTop (𝓝 0) := by
    have := (tendsto_nat_rpow_neg (e := -δ.D) (by linarith)).comp hgN
    simpa [Function.comp_def, sepB] using this
  have hr' : 0 < min (2 * r) 1 := lt_min (by linarith) one_pos
  filter_upwards [hev, triple_offset_endpoint hs hs1 hδ hlam,
    hB0.eventually (ge_mem_nhds hr'), eventually_ge_atTop 1] with n hn1 hn2 hn3 hn4
  intro Cc P Y hall hY t ht Z hZ
  have hNpos : 0 < grpSize 1 * n := Nat.mul_pos hg1 hn4
  have hBpos := sepB_pos (D := δ.D) hNpos
  have hB2r : sepB δ.D (grpSize 1 * n) ≤ 2 * r := hn3.trans (min_le_left _ _)
  have hB1 : sepB δ.D (grpSize 1 * n) ≤ 1 := hn3.trans (min_le_right _ _)
  have hoff : ∀ a i, ‖(Z (finProdFinEquiv (a, i))).1 - Cc i‖ ≤ 2 * sepB δ.D (grpSize 1 * n) := by
    intro a i
    rw [hZ]
    exact hn2 Cc P Y hall hY t ht a i
  obtain ⟨hCpos, hcross, hLd⟩ := cross_dist_of_offsets (m := grpSize 1) (L := L) Z Cc hBpos.le hoff
    hall.2.1 (fun i => (hall.1 i).1) (by linarith)
  have hwithin : ∀ i (a b : Fin (grpSize 1)), a ≠ b →
      c * stepH δ.H (grpSize 1 * n) ≤
        ‖(Z (finProdFinEquiv (a, i))).1 - (Z (finProdFinEquiv (b, i))).1‖ := by
    intro i a b hab
    rw [hZ]
    exact hn1 Cc P Y hall hY t ht i a b hab
  refine (nearField_sum_le Z Cc hs.le hr hr1 (by linarith) (mul_pos hc (stepH_pos hNpos)) hwithin
    hCpos hcross hLd).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  calc ∑ i, ∑ l ∈ Finset.univ.filter (· ≠ i),
        (if ‖Cc i - Cc l‖ < 2 * r then gRad s (‖Cc i - Cc l‖ / 2) else 0)
      ≤ ∑ _i : Fin n, 2 ^ s / s * (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) - s) *
          (δ.C₀ * ((grpSize 1 * n : ℕ) : ℝ)) * (2 * r) ^ (((1 : ℕ) : ℝ) - s) +
          δ.C₀ * Real.log (grpSize 1 * n : ℕ) * sepB δ.D (grpSize 1 * n) ^ (-s)) :=
        Finset.sum_le_sum fun i _ =>
          cross_sum_le_of_allowed hs hsd hC₀.le hBpos hB2r hrR hall i
    _ = _ := by simp

/-- **Near field in mean, triples (`d = 1`, `0 < s < 1`), E5c + E5d under the failure law.** Through
the generic E1 identity `lintegral_failLawGen_map` (`internalLaw_one`: the internal law is the
`tripleInt`-image of `χ`) and `χ`-a.e. membership in `tsupport χ`. -/
theorem nearField_lintegral_triple {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {δ : FailData 1}
    (hδ : IsFailData 1 s δ) (hDisp : IsFailData1Disp s δ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧ ∀ r L : ℝ, 0 < r → r ≤ 1 → 2 * r ≤ δ.R₀ → 2 * δ.ρC + 4 ≤ L → ∀ j : ℕ,
    ∀ᶠ n : ℕ in atTop,
      ∫⁻ Z, ENNReal.ofReal ((((grpSize 1 * n : ℕ) : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ (Finset.univ : Finset (Fin (grpSize 1 * n) × Fin (grpSize 1 * n))).filter
              (fun p => p.1 < p.2),
            |rieszPotential s ((Z p.1).1 - (Z p.2).1) - potTr s r L (Z p.1, Z p.2)|)
          ∂(failLaw δ s j lam n) ≤
        ENNReal.ofReal ((((grpSize 1 * n : ℕ) : ℝ) ^ 2)⁻¹ *
          (((grpSize 1 : ℕ) : ℝ) ^ 2 * (n * |gRad s (c * stepH δ.H (grpSize 1 * n))| +
            n * (2 ^ s / s * (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) - s) *
              (δ.C₀ * ((grpSize 1 * n : ℕ) : ℝ)) * (2 * r) ^ (((1 : ℕ) : ℝ) - s) +
              δ.C₀ * Real.log (grpSize 1 * n : ℕ) * sepB δ.D (grpSize 1 * n) ^ (-s)))))) := by
  have hsd : s < ((1 : ℕ) : ℝ) := by exact_mod_cast hs1
  have hsr : (0 < s ∧ s < ((1 : ℕ) : ℝ)) ∨ s = 0 := Or.inl ⟨hs, hsd⟩
  have hs' : (0 < s ∧ s < ((1 : ℕ) : ℝ)) ∨ (s = 0 ∧ 2 ≤ 1) := Or.inl ⟨hs, hsd⟩
  obtain ⟨c, hc, hdet⟩ := nearField_endpoint_triple hs hs1 hδ hDisp hlam
  refine ⟨c, hc, fun r L hr hr1 hrR hL j => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, htri, -⟩ := id hδ
  obtain ⟨hχs, hχ0, hχ1, -, -, -, -⟩ := htri rfl
  set ν : Measure (Config 1 2) := (volume : Measure (Config 1 2)).withDensity
    fun Y => ENNReal.ofReal (δ.χ Y) with hν
  have : IsProbabilityMeasure ν := FailEnt.isProbabilityMeasure_withDensity_ofReal _ hχ0 hχ1
  have : IsProbabilityMeasure (cpLaw δ j) := isProbabilityMeasure_cpLaw hδ j
  have hνsupp : ∀ᵐ Y ∂ν, Y ∈ tsupport δ.χ := by
    rw [hν, ae_withDensity_iff hχs.continuous.measurable.ennreal_ofReal]
    refine ae_of_all _ fun Y hY => subset_tsupport _ ?_
    rw [Function.mem_support]
    intro h0
    exact hY (by simp [h0])
  filter_upwards [hdet r L hr hr1 hrR hL, eventually_allowed_ne_zero hs' hδ j] with n hn hA
  obtain ⟨hGm, hGσ, hGS⟩ := nearField_functional_props (d := 1) (N := grpSize 1 * n) s r L
  have hA0 := hA ν
  set μ := Measure.pi (fun _ : Fin n => (cpLaw δ j).prod ν) with hμ
  have hAm := measurableSet_allowed_fst (Θ := Config 1 2) hsr δ.D δ.ρC δ.ρP δ.C₀ δ.R₀
    δ.r δ.ρ₄ δ.c₄ (grpSize 1) n
  have hAt := measurableSet_allowed_fst (Θ := Config 1 (grpSize 1)) hsr δ.D δ.ρC δ.ρP δ.C₀ δ.R₀
    δ.r δ.ρ₄ δ.c₄ (grpSize 1) n
  have hgood : ∀ᵐ ω ∂μ, ∀ i, (ω i).2 ∈ tsupport δ.χ := by
    have h2 : ∀ᵐ x ∂((cpLaw δ j).prod ν), x.2 ∈ tsupport δ.χ :=
      Measure.quasiMeasurePreserving_snd.ae hνsupp
    rw [ae_all_iff]
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => (cpLaw δ j).prod ν) (i := i)).eventually h2
  have hfl : failLaw δ s j lam n = failLawGen s lam δ.H (cpLaw δ j)
      (ν.map (tripleInt s lam (grpSize 1 * n)))
      (fun C P => IsAllowedCenters 1 s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize 1) n C P)
      (fun X => groupOrbitOf s (lam / (grpSize 1 * n : ℕ)) X) := by
    rw [failLaw, internalLaw_one]
    rfl
  rw [hfl, lintegral_failLawGen_map hs' hlam (by unfold stepH; exact Real.rpow_nonneg (Nat.cast_nonneg _) _) (cpLaw δ j) ν
    (tripleInt s lam (grpSize 1 * n)) (tripleInt s lam (grpSize 1 * n))
    (continuous_tripleInt s lam _).measurable rfl (ae_of_all _ fun _ _ => rfl) _ hAt _
    (fun X => FailEnt.groupOrbitOf_zero _ _ X) hGm hGσ hGS]
  set b : ℝ≥0∞ := ENNReal.ofReal ((((grpSize 1 * n : ℕ) : ℝ) ^ 2)⁻¹ *
          (((grpSize 1 : ℕ) : ℝ) ^ 2 * (n * |gRad s (c * stepH δ.H (grpSize 1 * n))| +
            n * (2 ^ s / s * (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) - s) *
              (δ.C₀ * ((grpSize 1 * n : ℕ) : ℝ)) * (2 * r) ^ (((1 : ℕ) : ℝ) - s) +
              δ.C₀ * Real.log (grpSize 1 * n : ℕ) * sepB δ.D (grpSize 1 * n) ^ (-s)))))) with hb
  refine le_trans (mul_le_mul' le_rfl (lintegral_mono_ae (g := fun _ => b) ?_)) (le_of_eq ?_)
  · filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem hAm] with ω hωg hωA
    calc _ ≤ (2 : ℝ≥0∞)⁻¹ * (b + b) := by
          gcongr
          · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (hn _ _ (fun i => (ω i).2) hωA hωg _ (Or.inl rfl) _ rfl) (by positivity))
          · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (hn _ _ (fun i => (ω i).2) hωA hωg _ (Or.inr rfl) _ rfl) (by positivity))
      _ = b := by
          rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  · rw [setLIntegral_const, mul_comm b, ← mul_assoc, ENNReal.inv_mul_cancel hA0 (measure_ne_top _ _),
      one_mul]

/-- `x^d (1 + |log x|) → 0` as `x → 0⁺`. -/
theorem tendsto_pow_mul_one_add_abs_log {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun x : ℝ => x ^ d * (1 + |Real.log x|)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ d) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => x ^ d) (𝓝 0) (𝓝 0) := by
      have := ((continuous_pow d).tendsto (0 : ℝ))
      rwa [zero_pow (by omega)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := (_root_.tendsto_log_mul_rpow_nhdsGT_zero (r := (d : ℝ)) (by exact_mod_cast hd)).abs
  rw [abs_zero] at h2
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : (0 : ℝ) < x := hx
  rw [Real.rpow_natCast, abs_mul, abs_of_pos (pow_pos hx0 d)]
  ring

/-- **Near field small, pairs (`d ≥ 2`, full pairs range).** For every `θ > 0` and `r₀ > 0` there is a
truncation radius `r ∈ (0, r₀]` such that, for every `L ≥ 2ρC + 4` and every `j`, eventually in `n`,
`∫⁻ ofReal(N⁻² Σ_{i<l} |g_s - G_{r,L}|) d(failLaw) ≤ θ`. -/
theorem nearField_small_pair {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hsr : (0 < s ∧ s < d) ∨ s = 0)
    {δ : FailData d} (hδ : IsFailData d s δ) {lam : ℝ} (hlam : 0 < lam) {θ : ℝ} (hθ : 0 < θ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ ∀ L : ℝ, 2 * δ.ρC + 4 ≤ L → ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      ∫⁻ Z, ENNReal.ofReal ((((grpSize d * n : ℕ) : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ (Finset.univ : Finset (Fin (grpSize d * n) × Fin (grpSize d * n))).filter
              (fun p => p.1 < p.2),
            |rieszPotential s ((Z p.1).1 - (Z p.2).1) - potTr s r L (Z p.1, Z p.2)|)
          ∂(failLaw δ s j lam n) ≤ ENNReal.ofReal θ := by
  have hg1 : 1 ≤ grpSize d := by simp [grpSize, hd]
  have hm : grpSize d = 2 := by simp [grpSize, hd]
  have hgN : Tendsto (fun n : ℕ => grpSize d * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hg1) tendsto_id
  set m : ℝ := ((grpSize d : ℕ) : ℝ) with hmdef
  have hm0 : 0 < m := by rw [hmdef]; exact_mod_cast hg1
  have hθ4 : 0 < θ / 4 := by positivity
  obtain ⟨hρC, -, -, -, -, -, -, -, -, -, -, -, -, hC₀, hR₀, -, -, hDH, hDH0⟩ := id hδ
  have hR₀pos : 0 < δ.R₀ := by linarith
  -- the within-group rate: `N⁻¹ |g_s(c h)| → 0`
  have hsH : ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ =>
      m * ((((grpSize d * n : ℕ) : ℝ))⁻¹ * |gRad s (c * stepH δ.H (grpSize d * n))|)) atTop (𝓝 0) := by
    intro c hc
    have hHs : s * δ.H < 1 := by
      rcases hsr with ⟨hs, -⟩ | rfl
      · have := (hDH hs).2.2
        rwa [lt_div_iff₀ hs, mul_comm] at this
      · simp
    have hs0 : 0 ≤ s := by
      rcases hsr with h | h
      · exact h.1.le
      · exact h.ge
    have := ((tendsto_inv_mul_gRad_stepH hs0 hc hHs).comp hgN).const_mul m
    simpa [Function.comp_def] using this
  rcases hsr with ⟨hs, hsd⟩ | rfl
  · -- `0 < s < d`: eq:count
    obtain ⟨c, hc, hmain⟩ := nearField_lintegral_pair_pos hd hs hsd hδ hlam
    have hDs : δ.D * s < 1 := by
      have h := lt_trans (hDH hs).2.1 (hDH hs).2.2
      rwa [lt_div_iff₀ hs] at h
    have hds : 0 < (d : ℝ) - s := by linarith
    set A : ℝ := 2 ^ s / s * ((d : ℝ) / (d - s) * δ.C₀ * m) with hA
    have hA0 : 0 ≤ A := by rw [hA]; have := hC₀.le; positivity
    have hcont : Tendsto (fun r : ℝ => A * (2 * r) ^ ((d : ℝ) - s)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun r : ℝ => A * (2 * r) ^ ((d : ℝ) - s)) (𝓝 0) (𝓝 (A * (2 * 0) ^ ((d : ℝ) - s))) :=
        ((continuous_const.mul continuous_id).rpow_const (fun _ => Or.inr hds.le)).const_mul A
          |>.tendsto 0
      rw [mul_zero, Real.zero_rpow hds.ne', mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), A * (2 * r) ^ ((d : ℝ) - s) ∈ Set.Iic (θ / 2) ∧
        (r ≤ r₀ ∧ r ≤ 1 ∧ r ≤ δ.R₀ / 2) :=
      (hcont.eventually (Iic_mem_nhds (half_pos hθ))).and (nhdsWithin_le_nhds
        ((eventually_le_nhds hr₀).and ((eventually_le_nhds one_pos).and
          (eventually_le_nhds (half_pos hR₀pos)))))
    obtain ⟨r, ⟨hrA, hrr₀, hr1, hrR⟩, hr⟩ := (hev.and self_mem_nhdsWithin).exists
    have hr : (0 : ℝ) < r := hr
    simp only [Set.mem_Iic] at hrA
    refine ⟨r, hr, hrr₀, fun L hL j => ?_⟩
    have hlogB : Tendsto (fun n : ℕ => 2 ^ s / s * δ.C₀ * m *
        ((((grpSize d * n : ℕ) : ℝ))⁻¹ * Real.log (grpSize d * n : ℕ) *
          sepB δ.D (grpSize d * n) ^ (-s))) atTop (𝓝 0) := by
      have := ((tendsto_inv_mul_log_mul_sepB_rpow (s := s) hDs).comp hgN).const_mul
        (2 ^ s / s * δ.C₀ * m)
      simpa [Function.comp_def] using this
    filter_upwards [hmain r L hr hr1 (by linarith) hL j, (hsH c hc).eventually (Iic_mem_nhds hθ4),
      hlogB.eventually (Iic_mem_nhds hθ4), eventually_ge_atTop 1] with n hn h1 h2 hn1
    refine hn.trans (ENNReal.ofReal_le_ofReal ?_)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hN : (((grpSize d * n : ℕ) : ℝ)) = m * n := by rw [hmdef]; push_cast; ring
    have hA' : (2 * r) ^ ((d : ℝ) - s) * A ≤ θ / 2 := by rw [mul_comm]; exact hrA
    replace h1 : _ ≤ θ / 4 := h1
    replace h2 : _ ≤ θ / 4 := h2
    have e : (((grpSize d * n : ℕ) : ℝ) ^ 2)⁻¹ *
        (m ^ 2 * (n * |gRad s (c * stepH δ.H (grpSize d * n))| +
          n * (2 ^ s / s * ((d : ℝ) / (d - s) * (δ.C₀ * ((grpSize d * n : ℕ) : ℝ)) *
            (2 * r) ^ ((d : ℝ) - s) +
            δ.C₀ * Real.log (grpSize d * n : ℕ) * sepB δ.D (grpSize d * n) ^ (-s))))) =
        m * ((((grpSize d * n : ℕ) : ℝ))⁻¹ * |gRad s (c * stepH δ.H (grpSize d * n))|) +
        (2 * r) ^ ((d : ℝ) - s) * A +
        2 ^ s / s * δ.C₀ * m * ((((grpSize d * n : ℕ) : ℝ))⁻¹ * Real.log (grpSize d * n : ℕ) *
          sepB δ.D (grpSize d * n) ^ (-s)) := by
      rw [hA, hN]
      field_simp
      ring
    rw [e]
    linarith
  · -- `s = 0`: two-centre deletion
    obtain ⟨c, hc, K₀, hK₀, hmain⟩ := nearField_lintegral_pair_zero hd hδ hlam
    have hcont := (tendsto_pow_mul_one_add_abs_log (d := d) (by omega)).const_mul K₀
    rw [mul_zero] at hcont
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), K₀ * (r ^ d * (1 + |Real.log r|)) ∈ Set.Iic (θ / 2) ∧
        (r ≤ r₀ ∧ r ≤ 1 / 2) :=
      (hcont.eventually (Iic_mem_nhds (half_pos hθ))).and (nhdsWithin_le_nhds
        ((eventually_le_nhds hr₀).and (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))))
    obtain ⟨r, ⟨hrA, hrr₀, hr2⟩, hr⟩ := (hev.and self_mem_nhdsWithin).exists
    have hr : (0 : ℝ) < r := hr
    refine ⟨r, hr, hrr₀, fun L hL j => ?_⟩
    filter_upwards [hmain r L hr hr2 hL j, (hsH c hc).eventually (Iic_mem_nhds hθ4),
      eventually_ge_atTop 1] with n hn h1 hn1
    refine hn.trans ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hN : (((grpSize d * n : ℕ) : ℝ)) = m * n := by rw [hmdef]; push_cast; ring
    replace h1 : _ ≤ θ / 4 := h1
    replace hrA : _ ≤ θ / 2 := hrA
    have hNn : (0 : ℝ) ≤ (((grpSize d * n : ℕ) : ℝ) ^ 2)⁻¹ * m ^ 2 := by positivity
    rw [← ENNReal.ofReal_mul hNn, ← ENNReal.ofReal_add (by positivity) (mul_nonneg hNn
      (mul_nonneg (mul_nonneg hK₀ (by positivity)) (mul_nonneg (by positivity) (by positivity))))]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : (((grpSize d * n : ℕ) : ℝ) ^ 2)⁻¹ * m ^ 2 * (n * |gRad 0 (c * stepH δ.H (grpSize d * n))|) =
        m * ((((grpSize d * n : ℕ) : ℝ))⁻¹ * |gRad 0 (c * stepH δ.H (grpSize d * n))|) := by
      rw [hN]; field_simp
    have e2 : (((grpSize d * n : ℕ) : ℝ) ^ 2)⁻¹ * m ^ 2 * (K₀ * n ^ 2 * (r ^ d * (1 + |Real.log r|))) =
        K₀ * (r ^ d * (1 + |Real.log r|)) := by
      rw [hN]; field_simp
    rw [e1, e2]
    linarith

/-- Rate bookkeeping for E5a/E5b: for `a, b, c ≥ 0` the rate `√(a √(2x) + b x) + c x` is `≤ ε` for all
`0 ≤ x ≤ x₀`. -/
theorem exists_rate_le {a b c ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x : ℝ, 0 ≤ x → x ≤ x₀ →
      Real.sqrt (a * Real.sqrt (2 * x) + b * x) + c * x ≤ ε := by
  have hg : Continuous fun x : ℝ => Real.sqrt (a * Real.sqrt (2 * x) + b * x) + c * x := by
    fun_prop
  have ht : Tendsto (fun x : ℝ => Real.sqrt (a * Real.sqrt (2 * x) + b * x) + c * x) (𝓝 0) (𝓝 0) := by
    simpa using hg.tendsto 0
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (ht.eventually (Iic_mem_nhds hε))
  refine ⟨η / 2, half_pos hη, fun x hx0 hx => hball ?_⟩
  show dist x 0 < η
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx0]
  linarith

/-- **Fv5e = I5-E for pairs (`d ≥ 2`), CONDITIONAL on I4-K** (distinct name `*_of_I4K`; I4-K is the
accepted (iv) interface, owner F). The premise `hI4K` and the conclusion are the accepted texts of the
skeleton `FailureAssemblyCond_stmt` (8eae8a17), byte-copied by tools/mk_fv5e.py. Route: E5a
(`kinetic_mean_le_of_klDiv`, PRD-60; `hV` PROVED from the compact support of `f°`, C1), E5b
(`interaction_mean_le_of_klDiv`), E5e (`exists_potTr_close`; energy finiteness from
`vlasovEnergyFinite_of_cc`), E5c/E5d (`nearField_small_pair`). -/
theorem fv5e_pairs_of_I4K {d : ℕ} (hd : 2 ≤ d) (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {δ : FailData d} (hδ : IsFailData d s δ)
    -- I4-K, byte-copied from shared/FailureAssemblyCond_stmt.lean.txt (= FAILURE_SPLIT.md)
    (hI4K : (fun (d m : ℕ) (fc : Phase d → ℝ) (P : ℕ → ℝ → (n : ℕ) → Measure (Config d (m * n))) =>
  ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ hk : k ≤ m * n,
      InformationTheory.klDiv (margLE k hk (P j lam n)) (prodLaw fc k) ≤ ENNReal.ofReal ε)
      d (grpSize d) (failF δ s) (failLaw δ s)) :
    -- I5-E, byte-copied from shared/FailureAssemblyCond_stmt.lean.txt (= FAILURE_SPLIT.md)
    (fun (d m : ℕ) (s : ℝ) (fc : Phase d → ℝ) (P : ℕ → ℝ → (n : ℕ) → Measure (Config d (m * n))) =>
  ∀ lam : ℝ, 0 < lam → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∫⁻ Z, ENNReal.ofReal |(2 * ((m * n : ℕ) : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 - (kineticPart fc).toReal / 2|
        ∂(P j lam n) ≤ ENNReal.ofReal ε ∧
    ∫⁻ Z, ENNReal.ofReal |(((m * n : ℕ) : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ (Finset.univ : Finset (Fin (m * n) × Fin (m * n))).filter (fun p => p.1 < p.2),
            rieszPotential s ((Z p.1).1 - (Z p.2).1) -
          ((interactionPos s fc).toReal - (interactionNeg s fc).toReal) / 2|
        ∂(P j lam n) ≤ ENNReal.ofReal ε)
      d (grpSize d) s (failF δ s) (failLaw δ s) := by
  intro lam hlam ε hε
  have hsr : (0 < s ∧ s < d) ∨ s = 0 := hs.imp id (fun h => h.1)
  have hs0 : 0 ≤ s := by
    rcases hsr with h | h
    · exact h.1.le
    · exact h.ge
  have hg1 : 1 ≤ grpSize d := by simp [grpSize, hd]
  have hgN : Tendsto (fun n : ℕ => grpSize d * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hg1) tendsto_id
  obtain ⟨hfP, hfc, hfs⟩ := FailEnt.failF_pair_isProbDensity hd hδ
  have hfm : Measurable (failF δ s) := hfc.measurable
  have : IsProbabilityMeasure (densMeas (failF δ s)) := isProbabilityMeasure_densMeas hfP
  obtain ⟨R, hRsub⟩ := hfs.isCompact.isBounded.subset_closedBall (0 : Phase d)
  set R' : ℝ := max R 0 with hR'
  have hR'0 : 0 ≤ R' := le_max_right _ _
  have hzero : ∀ z : Phase d, R' < ‖z‖ → failF δ s z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have := hRsub h
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith [le_max_left R 0]
  have hV : ∀ z : Phase d, R' < ‖z.2‖ → failF δ s z = 0 := fun z hz =>
    hzero z (lt_of_lt_of_le hz (norm_snd_le z))
  have hRx : ∀ z : Phase d, R' < ‖z.1‖ → failF δ s z = 0 := fun z hz =>
    hzero z (lt_of_lt_of_le hz (norm_fst_le z))
  obtain ⟨-, hPos, hNeg⟩ := vlasovEnergyFinite_of_cc hs hfP hfc hfs
  have hρC : 0 < δ.ρC := hδ.1
  set L : ℝ := 2 * R' + 2 * δ.ρC + 4 with hL
  have hL0 : 0 < L := by rw [hL]; linarith
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨r₀, hr₀, hclose⟩ := exists_potTr_close (by omega : 1 ≤ d) (failF δ s) hfm hs0 hRx
    (by rw [hL]; linarith) hL0 hPos.ne hNeg.ne hε3
  obtain ⟨r, hr, hrr₀, hnear⟩ := nearField_small_pair hd hsr hδ hlam hε3 (lt_min hr₀ one_pos)
  have hr1 : r ≤ 1 := hrr₀.trans (min_le_right _ _)
  have hrL : r ≤ L := by rw [hL]; linarith
  have hcl := hclose r hr (hrr₀.trans (min_le_left _ _))
  obtain ⟨x₁, hx₁, hrate₁⟩ := exists_rate_le (a := 6 * (R' ^ 2) ^ 2) (b := 9 * (2 * R' ^ 2 + 1) ^ 2)
    (c := R' ^ 2 / 2) hε
  obtain ⟨x₂, hx₂, hrate₂⟩ := exists_rate_le (a := 6 * (|gRad s r| + |gRad s L|) ^ 2)
    (b := 9 * (2 * (|gRad s r| + |gRad s L|) + 1) ^ 2) (c := 0) hε3
  set η : ℝ := min x₁ x₂ with hηdef
  have hη : 0 < η := lt_min hx₁ hx₂
  have h2 := hI4K lam hlam 2 (by norm_num) η hη
  have h4 := hI4K lam hlam 4 (by norm_num) η hη
  filter_upwards [h2, h4] with j hj2 hj4
  have hNt : Tendsto (fun n : ℕ => ((grpSize d * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hgN
  filter_upwards [hj2, hj4, hnear L (by rw [hL]; linarith) j,
    eventually_isProbabilityMeasure_failLaw hs hδ j lam,
    hgN.eventually (eventually_ge_atTop 4), hNt.eventually (eventually_ge_atTop η⁻¹)]
    with n hk2 hk4 hnf hP hN4 hNη
  have hsym := isSymmetric_failLaw δ s j lam n
  have hNpos : (0 : ℝ) < ((grpSize d * n : ℕ) : ℝ) := by
    have : 0 < grpSize d * n := by omega
    exact_mod_cast this
  have hNinv : (((grpSize d * n : ℕ) : ℝ))⁻¹ ≤ η := by
    rw [inv_le_comm₀ hNpos hη]; exact hNη
  have hη2 : 0 ≤ Real.sqrt (2 * η) := Real.sqrt_nonneg _
  constructor
  · refine (kinetic_mean_le_of_klDiv hN4 hsym (failF δ s) hfm hV hη.le (hk2 _) (hk4 _)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hb := hrate₁ η hη.le (min_le_left _ _)
    have e1 : 9 * (2 * R' ^ 2 + 1) ^ 2 / ((grpSize d * n : ℕ) : ℝ) =
        9 * (2 * R' ^ 2 + 1) ^ 2 * (((grpSize d * n : ℕ) : ℝ))⁻¹ := by rw [div_eq_mul_inv]
    have e2 : R' ^ 2 / (2 * ((grpSize d * n : ℕ) : ℝ)) =
        R' ^ 2 / 2 * (((grpSize d * n : ℕ) : ℝ))⁻¹ := by field_simp
    rw [e1, e2]
    refine le_trans ?_ hb
    gcongr
  · refine (interaction_mean_le_of_klDiv hN4 hsym (failF δ s) hs0 hr hrL hη.le (hk2 _) (hk4 _)
      _).trans ?_
    have hA : Real.sqrt (6 * (|gRad s r| + |gRad s L|) ^ 2 * Real.sqrt (2 * η) +
        9 * (2 * (|gRad s r| + |gRad s L|) + 1) ^ 2 / ((grpSize d * n : ℕ) : ℝ)) ≤ ε / 3 := by
      have hb := hrate₂ η hη.le (min_le_right _ _)
      rw [zero_mul, add_zero] at hb
      refine le_trans ?_ hb
      rw [div_eq_mul_inv]
      gcongr
    have hB : |((interactionPos s (failF δ s)).toReal - (interactionNeg s (failF δ s)).toReal) -
        ∫ x, potTr s r L x ∂((densMeas (failF δ s)).prod (densMeas (failF δ s)))| / 2 ≤ ε / 3 := by
      linarith [abs_nonneg (((interactionPos s (failF δ s)).toReal -
        (interactionNeg s (failF δ s)).toReal) -
        ∫ x, potTr s r L x ∂((densMeas (failF δ s)).prod (densMeas (failF δ s))))]
    calc _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
          add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hA) (ENNReal.ofReal_le_ofReal hB)) hnf
      _ = ENNReal.ofReal ε := by
          conv_rhs => rw [show ε = ε / 3 + ε / 3 + ε / 3 by ring]
          rw [ENNReal.ofReal_add (by positivity) hε3.le, ENNReal.ofReal_add hε3.le hε3.le]

/-- `f°` at `d = 1` (given the regularity guard `IsFailData1Reg`): continuous, and vanishing off a box
`‖x‖, ‖v‖ ≤ R` (positions by `rC`, velocities by `ρP + sup |U₋|` over the compact `triUSet`). The
continuity argument follows C's `exists_failF_lower_one` (Impl/LaneC/FailIII/PosOne.lean). -/
theorem failF_one_facts {s : ℝ} {δ : FailData 1} (hδ : IsFailData 1 s δ)
    (hReg : IsFailData1Reg 1 s δ) :
    Continuous (failF δ s) ∧ ∃ R : ℝ, 0 ≤ R ∧
      ∀ z : Phase 1, failF δ s z ≠ 0 → ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R := by
  have hKU := FailIII.isCompact_triUSet hδ hReg
  have : IsFiniteMeasureOnCompacts (volume : Measure (Config 1 2)) := by
    rw [volume_pi]; exact Measure.pi.isFiniteMeasureOnCompacts _
  obtain ⟨hρC, hρP, hrCs, hrPs, hrCpos, hrC0, hrPpos, hrP0, -, -, -, htri, -⟩ := hδ
  obtain ⟨hχs, hχ0, -, hχc, -⟩ := htri rfl
  have hχ : Continuous δ.χ := hχs.continuous
  have hrC : Continuous fun x : Pos 1 => δ.rC ‖x‖ := hrCs.continuous
  have hrP : Continuous fun v : Pos 1 => δ.rP ‖v‖ := hrPs.continuous
  obtain ⟨M, hM⟩ : ∃ M, ∀ v : Pos 1, |δ.rP ‖v‖| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Pos 1) δ.ρP).exists_bound_of_continuousOn
      hrP.continuousOn
    refine ⟨M, fun v => ?_⟩
    rcases lt_or_ge ‖v‖ δ.ρP with h | h
    · exact hM v (by rw [Metric.mem_closedBall, dist_zero_right]; exact h.le)
    · rw [hrP0 v h, abs_zero]
      exact (abs_nonneg _).trans (hM 0 (by rw [Metric.mem_closedBall, dist_self]; exact hρP.le))
  set F : Fin 3 → Pos 1 × Config 1 2 → ℝ := fun a p =>
    δ.rP ‖p.1 - tripleU s (meanZeroLift p.2) a‖ * δ.χ p.2 with hFdef
  have hFc : ∀ a, Continuous (F a) := fun a =>
    FailIII.continuous_mul_of_continuousOn_tsupport hχ
      (g := fun p : Pos 1 × Config 1 2 => δ.rP ‖p.1 - tripleU s (meanZeroLift p.2) a‖)
      (hrP.comp_continuousOn (continuous_fst.continuousOn.sub
        ((hReg a).comp continuous_snd.continuousOn fun p hp => hp.2))) (fun p => hM _)
  have hΦa : ∀ a, Continuous fun v : Pos 1 => ∫ Y, F a (v, Y) := by
    intro a
    have h := continuous_parametric_integral_of_continuous (μ := (volume : Measure (Config 1 2)))
      (f := fun v Y => F a (v, Y)) (hFc a) (HasCompactSupport.isCompact hχc)
    refine h.congr fun v => setIntegral_eq_integral_of_forall_compl_eq_zero fun Y hY => ?_
    simp only [hFdef, image_eq_zero_of_notMem_tsupport hY, mul_zero]
  have hform : (fun z : Phase 1 => failF δ s z) = fun z => δ.rC ‖z.1‖ *
      ((3 : ℝ)⁻¹ * ∑ a : Fin 3, ∫ Y, F a (z.2, Y)) := by
    funext z; rw [FailIII.failF_one]
  refine ⟨?_, ?_⟩
  · change Continuous fun z : Phase 1 => failF δ s z
    rw [hform]
    exact (hrC.comp continuous_fst).mul (continuous_const.mul
      (continuous_finsetSum _ fun a _ => (hΦa a).comp continuous_snd))
  · obtain ⟨Ub, hUb⟩ := hKU.isBounded.subset_closedBall (0 : Pos 1)
    refine ⟨max δ.ρC (δ.ρP + max Ub 0), by positivity, fun z hz => ?_⟩
    by_contra hcon
    rw [not_and_or, not_le, not_le] at hcon
    apply hz
    rw [show failF δ s z = δ.rC ‖z.1‖ * ((3 : ℝ)⁻¹ * ∑ a : Fin 3, ∫ Y, F a (z.2, Y)) from
      congrFun hform z]
    rcases hcon with h1 | h2
    · rw [hrC0 z.1 ((le_max_left _ _).trans h1.le), zero_mul]
    · have hz0 : ∀ a Y, F a (z.2, Y) = 0 := by
        intro a Y
        by_cases hY : Y ∈ tsupport δ.χ
        · have hU : tripleU s (meanZeroLift Y) a ∈ FailIII.triUSet δ s :=
            Set.mem_iUnion.2 ⟨a, Y, hY, rfl⟩
          have hUn := hUb hU
          rw [Metric.mem_closedBall, dist_zero_right] at hUn
          have hge : δ.ρP ≤ ‖z.2 - tripleU s (meanZeroLift Y) a‖ := by
            have := norm_sub_norm_le z.2 (tripleU s (meanZeroLift Y) a)
            linarith [le_max_right δ.ρC (δ.ρP + max Ub 0), le_max_left Ub 0]
          simp only [hFdef, hrP0 _ hge, zero_mul]
        · simp only [hFdef, image_eq_zero_of_notMem_tsupport hY, mul_zero]
      simp only [hz0, integral_zero, Finset.sum_const_zero, mul_zero]

/-- **Near field small, triples (`d = 1`, `0 < s < 1`).** As `nearField_small_pair`. -/
theorem nearField_small_triple {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {δ : FailData 1}
    (hδ : IsFailData 1 s δ) (hDisp : IsFailData1Disp s δ) {lam : ℝ} (hlam : 0 < lam) {θ : ℝ}
    (hθ : 0 < θ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ ∀ L : ℝ, 2 * δ.ρC + 4 ≤ L → ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      ∫⁻ Z, ENNReal.ofReal ((((grpSize 1 * n : ℕ) : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ (Finset.univ : Finset (Fin (grpSize 1 * n) × Fin (grpSize 1 * n))).filter
              (fun p => p.1 < p.2),
            |rieszPotential s ((Z p.1).1 - (Z p.2).1) - potTr s r L (Z p.1, Z p.2)|)
          ∂(failLaw δ s j lam n) ≤ ENNReal.ofReal θ := by
  have hg1 : 1 ≤ grpSize 1 := by simp [grpSize]
  have hgN : Tendsto (fun n : ℕ => grpSize 1 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hg1) tendsto_id
  set m : ℝ := ((grpSize 1 : ℕ) : ℝ) with hmdef
  have hm0 : 0 < m := by rw [hmdef]; exact_mod_cast hg1
  have hθ4 : 0 < θ / 4 := by positivity
  obtain ⟨hρC, -, -, -, -, -, -, -, -, -, -, -, -, hC₀, hR₀, -, -, hDH, -⟩ := id hδ
  have hR₀pos : 0 < δ.R₀ := by linarith
  have hsd : s < ((1 : ℕ) : ℝ) := by exact_mod_cast hs1
  have hsH : ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ =>
      m * ((((grpSize 1 * n : ℕ) : ℝ))⁻¹ * |gRad s (c * stepH δ.H (grpSize 1 * n))|)) atTop (𝓝 0) := by
    intro c hc
    have hHs : s * δ.H < 1 := by
      have := (hDH hs).2.2
      rwa [lt_div_iff₀ hs, mul_comm] at this
    have := ((tendsto_inv_mul_gRad_stepH hs.le hc hHs).comp hgN).const_mul m
    simpa [Function.comp_def] using this
  obtain ⟨c, hc, hmain⟩ := nearField_lintegral_triple hs hs1 hδ hDisp hlam
  have hDs : δ.D * s < 1 := by
    have h := lt_trans (hDH hs).2.1 (hDH hs).2.2
    rwa [lt_div_iff₀ hs] at h
  have hds : 0 < ((1 : ℕ) : ℝ) - s := by linarith
  set A : ℝ := 2 ^ s / s * (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) - s) * δ.C₀ * m) with hA
  have hcont : Tendsto (fun r : ℝ => A * (2 * r) ^ (((1 : ℕ) : ℝ) - s)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => A * (2 * r) ^ (((1 : ℕ) : ℝ) - s)) (𝓝 0)
        (𝓝 (A * (2 * 0) ^ (((1 : ℕ) : ℝ) - s))) :=
      ((continuous_const.mul continuous_id).rpow_const (fun _ => Or.inr hds.le)).const_mul A
        |>.tendsto 0
    rw [mul_zero, Real.zero_rpow hds.ne', mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), A * (2 * r) ^ (((1 : ℕ) : ℝ) - s) ∈ Set.Iic (θ / 2) ∧
      (r ≤ r₀ ∧ r ≤ 1 ∧ r ≤ δ.R₀ / 2) :=
    (hcont.eventually (Iic_mem_nhds (half_pos hθ))).and (nhdsWithin_le_nhds
      ((eventually_le_nhds hr₀).and ((eventually_le_nhds one_pos).and
        (eventually_le_nhds (half_pos hR₀pos)))))
  obtain ⟨r, ⟨hrA, hrr₀, hr1, hrR⟩, hr⟩ := (hev.and self_mem_nhdsWithin).exists
  have hr : (0 : ℝ) < r := hr
  refine ⟨r, hr, hrr₀, fun L hL j => ?_⟩
  have hlogB : Tendsto (fun n : ℕ => 2 ^ s / s * δ.C₀ * m *
      ((((grpSize 1 * n : ℕ) : ℝ))⁻¹ * Real.log (grpSize 1 * n : ℕ) *
        sepB δ.D (grpSize 1 * n) ^ (-s))) atTop (𝓝 0) := by
    have := ((tendsto_inv_mul_log_mul_sepB_rpow (s := s) hDs).comp hgN).const_mul
      (2 ^ s / s * δ.C₀ * m)
    simpa [Function.comp_def] using this
  filter_upwards [hmain r L hr hr1 (by linarith) hL j, (hsH c hc).eventually (Iic_mem_nhds hθ4),
    hlogB.eventually (Iic_mem_nhds hθ4), eventually_ge_atTop 1] with n hn h1 h2 hn1
  refine hn.trans (ENNReal.ofReal_le_ofReal ?_)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hN : (((grpSize 1 * n : ℕ) : ℝ)) = m * n := by rw [hmdef]; push_cast; ring
  replace hrA : _ ≤ θ / 2 := hrA
  replace h1 : _ ≤ θ / 4 := h1
  replace h2 : _ ≤ θ / 4 := h2
  have e : (((grpSize 1 * n : ℕ) : ℝ) ^ 2)⁻¹ *
      (m ^ 2 * (n * |gRad s (c * stepH δ.H (grpSize 1 * n))| +
        n * (2 ^ s / s * (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) - s) *
          (δ.C₀ * ((grpSize 1 * n : ℕ) : ℝ)) * (2 * r) ^ (((1 : ℕ) : ℝ) - s) +
          δ.C₀ * Real.log (grpSize 1 * n : ℕ) * sepB δ.D (grpSize 1 * n) ^ (-s))))) =
      m * ((((grpSize 1 * n : ℕ) : ℝ))⁻¹ * |gRad s (c * stepH δ.H (grpSize 1 * n))|) +
      A * (2 * r) ^ (((1 : ℕ) : ℝ) - s) +
      2 ^ s / s * δ.C₀ * m * ((((grpSize 1 * n : ℕ) : ℝ))⁻¹ * Real.log (grpSize 1 * n : ℕ) *
        sepB δ.D (grpSize 1 * n) ^ (-s)) := by
    rw [hA, hN]
    field_simp
    ring
  rw [e]
  linarith

/-- **Fv5e = I5-E for triples (`d = 1`), CONDITIONAL on I4-K**, under the v2 `d = 1` guards (PRD-60 C2):
`IsFailData1Reg` (for `f°`: continuity, box support, probability) and the dispersion burden (Fv1 triples).
Texts byte-copied by tools/mk_fv5e_one.py. -/
theorem fv5e_triple_of_I4K {d : ℕ} (hd1 : d = 1) (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {δ : FailData d} (hδ : IsFailData d s δ) (hReg : IsFailData1Reg d s δ)
    (hDisp : ∃ c : ℝ, 0 < c ∧ ∀ Y ∈ tsupport δ.χ, ∀ u : ℝ → Config d 3, IsGroupOrbit s 1 u →
      u 0 = meanZeroLift Y → ∀ τ : ℝ, ∀ a b : Fin 3, a ≠ b →
        c * (1 + |τ|) ≤ ‖(u τ a).1 - (u τ b).1‖)
    -- I4-K, byte-copied from shared/FailureAssemblyCond_stmt.lean.txt (= FAILURE_SPLIT.md)
    (hI4K : (fun (d m : ℕ) (fc : Phase d → ℝ) (P : ℕ → ℝ → (n : ℕ) → Measure (Config d (m * n))) =>
  ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ hk : k ≤ m * n,
      InformationTheory.klDiv (margLE k hk (P j lam n)) (prodLaw fc k) ≤ ENNReal.ofReal ε)
      d (grpSize d) (failF δ s) (failLaw δ s)) :
    -- I5-E, byte-copied from shared/FailureAssemblyCond_stmt.lean.txt (= FAILURE_SPLIT.md)
    (fun (d m : ℕ) (s : ℝ) (fc : Phase d → ℝ) (P : ℕ → ℝ → (n : ℕ) → Measure (Config d (m * n))) =>
  ∀ lam : ℝ, 0 < lam → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∫⁻ Z, ENNReal.ofReal |(2 * ((m * n : ℕ) : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 - (kineticPart fc).toReal / 2|
        ∂(P j lam n) ≤ ENNReal.ofReal ε ∧
    ∫⁻ Z, ENNReal.ofReal |(((m * n : ℕ) : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ (Finset.univ : Finset (Fin (m * n) × Fin (m * n))).filter (fun p => p.1 < p.2),
            rieszPotential s ((Z p.1).1 - (Z p.2).1) -
          ((interactionPos s fc).toReal - (interactionNeg s fc).toReal) / 2|
        ∂(P j lam n) ≤ ENNReal.ofReal ε)
      d (grpSize d) s (failF δ s) (failLaw δ s) := by
  subst hd1
  intro lam hlam ε hε
  have hsP : 0 < s ∧ s < 1 := by
    rcases hs with h | h
    · exact ⟨h.1, by exact_mod_cast h.2⟩
    · exact absurd h.2 (by norm_num)
  have hs0 : 0 ≤ s := hsP.1.le
  have hg1 : 1 ≤ grpSize 1 := by simp [grpSize]
  have hgN : Tendsto (fun n : ℕ => grpSize 1 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hg1) tendsto_id
  obtain ⟨hfc, R, hR0, hbox⟩ := failF_one_facts hδ hReg
  have hfP := FailEnt.failF_triple_isProbDensity_of_reg rfl hδ hReg
  have hfm : Measurable (failF δ s) := hfc.measurable
  have : IsProbabilityMeasure (densMeas (failF δ s)) := isProbabilityMeasure_densMeas hfP
  set R' : ℝ := R with hR'
  have hR'0 : 0 ≤ R' := hR0
  have hV : ∀ z : Phase 1, R' < ‖z.2‖ → failF δ s z = 0 := fun z hz => by
    by_contra h
    exact absurd (hbox z h).2 (not_le.2 hz)
  have hRx : ∀ z : Phase 1, R' < ‖z.1‖ → failF δ s z = 0 := fun z hz => by
    by_contra h
    exact absurd (hbox z h).1 (not_le.2 hz)
  obtain ⟨Bf, hBf⟩ := FailEnt.exists_failF_le_triple rfl hδ
  obtain ⟨-, hPos, hNeg⟩ := LaneH.vlasovEnergyFinite_of_bdd_box le_rfl hsP.1
    (by exact_mod_cast hsP.2) hBf hbox
  have hρC : 0 < δ.ρC := hδ.1
  set L : ℝ := 2 * R' + 2 * δ.ρC + 4 with hL
  have hL0 : 0 < L := by rw [hL]; linarith
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨r₀, hr₀, hclose⟩ := exists_potTr_close (le_refl 1) (failF δ s) hfm hs0 hRx
    (by rw [hL]; linarith) hL0 hPos.ne hNeg.ne hε3
  obtain ⟨r, hr, hrr₀, hnear⟩ := nearField_small_triple hsP.1 hsP.2 hδ hDisp hlam hε3 (lt_min hr₀ one_pos)
  have hr1 : r ≤ 1 := hrr₀.trans (min_le_right _ _)
  have hrL : r ≤ L := by rw [hL]; linarith
  have hcl := hclose r hr (hrr₀.trans (min_le_left _ _))
  obtain ⟨x₁, hx₁, hrate₁⟩ := exists_rate_le (a := 6 * (R' ^ 2) ^ 2) (b := 9 * (2 * R' ^ 2 + 1) ^ 2)
    (c := R' ^ 2 / 2) hε
  obtain ⟨x₂, hx₂, hrate₂⟩ := exists_rate_le (a := 6 * (|gRad s r| + |gRad s L|) ^ 2)
    (b := 9 * (2 * (|gRad s r| + |gRad s L|) + 1) ^ 2) (c := 0) hε3
  set η : ℝ := min x₁ x₂ with hηdef
  have hη : 0 < η := lt_min hx₁ hx₂
  have h2 := hI4K lam hlam 2 (by norm_num) η hη
  have h4 := hI4K lam hlam 4 (by norm_num) η hη
  filter_upwards [h2, h4] with j hj2 hj4
  have hNt : Tendsto (fun n : ℕ => ((grpSize 1 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hgN
  filter_upwards [hj2, hj4, hnear L (by rw [hL]; linarith) j,
    eventually_isProbabilityMeasure_failLaw hs hδ j lam,
    hgN.eventually (eventually_ge_atTop 4), hNt.eventually (eventually_ge_atTop η⁻¹)]
    with n hk2 hk4 hnf hP hN4 hNη
  have hsym := isSymmetric_failLaw δ s j lam n
  have hNpos : (0 : ℝ) < ((grpSize 1 * n : ℕ) : ℝ) := by
    have : 0 < grpSize 1 * n := by omega
    exact_mod_cast this
  have hNinv : (((grpSize 1 * n : ℕ) : ℝ))⁻¹ ≤ η := by
    rw [inv_le_comm₀ hNpos hη]; exact hNη
  have hη2 : 0 ≤ Real.sqrt (2 * η) := Real.sqrt_nonneg _
  constructor
  · refine (kinetic_mean_le_of_klDiv hN4 hsym (failF δ s) hfm hV hη.le (hk2 _) (hk4 _)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hb := hrate₁ η hη.le (min_le_left _ _)
    have e1 : 9 * (2 * R' ^ 2 + 1) ^ 2 / ((grpSize 1 * n : ℕ) : ℝ) =
        9 * (2 * R' ^ 2 + 1) ^ 2 * (((grpSize 1 * n : ℕ) : ℝ))⁻¹ := by rw [div_eq_mul_inv]
    have e2 : R' ^ 2 / (2 * ((grpSize 1 * n : ℕ) : ℝ)) =
        R' ^ 2 / 2 * (((grpSize 1 * n : ℕ) : ℝ))⁻¹ := by field_simp
    rw [e1, e2]
    refine le_trans ?_ hb
    gcongr
  · refine (interaction_mean_le_of_klDiv hN4 hsym (failF δ s) hs0 hr hrL hη.le (hk2 _) (hk4 _)
      _).trans ?_
    have hA : Real.sqrt (6 * (|gRad s r| + |gRad s L|) ^ 2 * Real.sqrt (2 * η) +
        9 * (2 * (|gRad s r| + |gRad s L|) + 1) ^ 2 / ((grpSize 1 * n : ℕ) : ℝ)) ≤ ε / 3 := by
      have hb := hrate₂ η hη.le (min_le_right _ _)
      rw [zero_mul, add_zero] at hb
      refine le_trans ?_ hb
      rw [div_eq_mul_inv]
      gcongr
    have hB : |((interactionPos s (failF δ s)).toReal - (interactionNeg s (failF δ s)).toReal) -
        ∫ x, potTr s r L x ∂((densMeas (failF δ s)).prod (densMeas (failF δ s)))| / 2 ≤ ε / 3 := by
      linarith [abs_nonneg (((interactionPos s (failF δ s)).toReal -
        (interactionNeg s (failF δ s)).toReal) -
        ∫ x, potTr s r L x ∂((densMeas (failF δ s)).prod (densMeas (failF δ s))))]
    calc _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
          add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hA) (ENNReal.ofReal_le_ofReal hB)) hnf
      _ = ENNReal.ofReal ε := by
          conv_rhs => rw [show ε = ε / 3 + ε / 3 + ε / 3 by ring]
          rw [ENNReal.ofReal_add (by positivity) hε3.le, ENNReal.ofReal_add hε3.le hε3.le]

/-- **Fv5e: I5-E over the full th:failure range, CONDITIONAL on I4-K** (distinct name). Premise prefix
byte-identical to the Fiii4-pos v2 / I3 v2 prefix (range, `IsFailData`, the two `d = 1` guards; copied from
Workers/C/shared/I3S_v2.lean.txt); `hI4K` and the conclusion byte-copied from the accepted skeleton
(8eae8a17), by tools/mk_fv5e_one.py. -/
theorem fv5e_of_I4K (d : ℕ) (s : ℝ) (δ : FailData d) :
  (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) → IsFailData d s δ →
  (d = 1 → IsFailData1Reg d s δ) →
  (d = 1 → ∃ c : ℝ, 0 < c ∧ ∀ Y ∈ tsupport δ.χ, ∀ u : ℝ → Config d 3, IsGroupOrbit s 1 u →
    u 0 = meanZeroLift Y → ∀ τ : ℝ, ∀ a b : Fin 3, a ≠ b →
      c * (1 + |τ|) ≤ ‖(u τ a).1 - (u τ b).1‖) →
  (fun (d m : ℕ) (fc : Phase d → ℝ) (P : ℕ → ℝ → (n : ℕ) → Measure (Config d (m * n))) =>
  ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ hk : k ≤ m * n,
      InformationTheory.klDiv (margLE k hk (P j lam n)) (prodLaw fc k) ≤ ENNReal.ofReal ε)
      d (grpSize d) (failF δ s) (failLaw δ s) →
  (fun (d m : ℕ) (s : ℝ) (fc : Phase d → ℝ) (P : ℕ → ℝ → (n : ℕ) → Measure (Config d (m * n))) =>
  ∀ lam : ℝ, 0 < lam → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∫⁻ Z, ENNReal.ofReal |(2 * ((m * n : ℕ) : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 - (kineticPart fc).toReal / 2|
        ∂(P j lam n) ≤ ENNReal.ofReal ε ∧
    ∫⁻ Z, ENNReal.ofReal |(((m * n : ℕ) : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ (Finset.univ : Finset (Fin (m * n) × Fin (m * n))).filter (fun p => p.1 < p.2),
            rieszPotential s ((Z p.1).1 - (Z p.2).1) -
          ((interactionPos s fc).toReal - (interactionNeg s fc).toReal) / 2|
        ∂(P j lam n) ≤ ENNReal.ofReal ε)
      d (grpSize d) s (failF δ s) (failLaw δ s) := by
  intro hs hδ hReg hDisp hI4K
  by_cases hd : 2 ≤ d
  · exact fv5e_pairs_of_I4K hd s hs hδ hI4K
  · have hd1 : d = 1 := by
      rcases hs with ⟨h0, h1⟩ | ⟨-, h2⟩
      · have : (0 : ℝ) < d := lt_trans h0 h1
        have : 0 < d := by exact_mod_cast this
        omega
      · exact absurd h2 hd
    exact fv5e_triple_of_I4K hd1 s hs hδ (hReg hd1) (hDisp hd1) hI4K

end KineticRiesz.Impl.LaneG.Failure
