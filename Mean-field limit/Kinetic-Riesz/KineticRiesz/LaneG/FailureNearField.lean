module

public import KineticRiesz.LaneG.FailureInteractE5b
public import KineticRiesz.LaneG.FailureWithinGroup
public import KineticRiesz.LaneG.FailureWithinPair
public import KineticRiesz.LaneG.FailureSpeed

/-!
# th:failure, sub-chain (v), node Fv5e, steps E5c/E5d: deterministic near-field bounds

Source l.6383-6404. The near-field part of the truncated interaction,
`N⁻² Σ_{i<j} |g_s(x_i - x_j) - G_r(x_i, x_j)|` with `G_r = potTr s r L`, is bounded on every
configuration whose within-group distances are `≥ a₀` and whose cross-group distances are at least
half the centre distance (and all distances `≤ L`):
* within groups each term is `≤ |g_s(a₀)|` (E5c, with `a₀ = c h` from Fv1);
* across groups each term is `≤ 1_{|C_i - C_l| < 2r} g_s(|C_i - C_l| / 2)` (E5d, "comparability
  with centre distances"), summed later by eq:count (`s > 0`) or two-centre deletion (`s = 0`).

* `gRad_nonneg`, `abs_gRad_sub_clamp_le` (step 1, pointwise), `..._within`, `..._cross`.
* `sum_filter_lt_le_grp`: splitting a pair sum over `Fin (m * n)` into groups.
* `nearField_sum_le`: the configuration-level near-field bound.
* `member_offset_le`, `cross_dist_of_offsets`: member-to-centre geometry (E5d).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb

variable {d : ℕ}

theorem gRad_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (ht1 : t ≤ 1) : 0 ≤ gRad s t := by
  by_cases h0 : s = 0
  · simp only [gRad, h0, ite_true]
    exact neg_nonneg.2 (Real.log_nonpos ht.le ht1)
  · simp only [gRad, h0, ite_false]
    exact div_nonneg (Real.rpow_nonneg ht.le _) hs

/-- Step 1 (pointwise): `|g(ρ) - g(clamp ρ)| ≤ 1_{ρ<r} g(a)` for `0 < a ≤ ρ ≤ L`, `0 < r ≤ 1`,
`r ≤ L`. -/
theorem abs_gRad_sub_clamp_le {s r L ρ a : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hr1 : r ≤ 1)
    (hrL : r ≤ L) (ha : 0 < a) (haρ : a ≤ ρ) (hρL : ρ ≤ L) :
    |gRad s ρ - gRad s (min (max ρ r) L)| ≤ if ρ < r then gRad s a else 0 := by
  have hρ : 0 < ρ := ha.trans_le haρ
  split_ifs with h
  · rw [max_eq_right h.le, min_eq_left hrL]
    have h1 := gRad_anti hs hρ h.le
    have h2 := gRad_anti hs ha haρ
    have h3 := gRad_nonneg hs hr hr1
    rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left (not_lt.1 h), min_eq_left hρL, sub_self, abs_zero]

theorem abs_gRad_sub_clamp_le_within {s r L ρ a : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hr1 : r ≤ 1)
    (hrL : r ≤ L) (ha : 0 < a) (haρ : a ≤ ρ) (hρL : ρ ≤ L) :
    |gRad s ρ - gRad s (min (max ρ r) L)| ≤ |gRad s a| := by
  refine (abs_gRad_sub_clamp_le hs hr hr1 hrL ha haρ hρL).trans ?_
  split_ifs
  · exact le_abs_self _
  · exact abs_nonneg _

theorem abs_gRad_sub_clamp_le_cross {s r L ρ D : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hr1 : r ≤ 1)
    (hrL : r ≤ L) (hD : 0 < D) (hDρ : D / 2 ≤ ρ) (hρL : ρ ≤ L) :
    |gRad s ρ - gRad s (min (max ρ r) L)| ≤ if D < 2 * r then gRad s (D / 2) else 0 := by
  refine (abs_gRad_sub_clamp_le hs hr hr1 hrL (by positivity) hDρ hρL).trans ?_
  by_cases h : ρ < r
  · rw [ite_eq_left h, ite_eq_left (show D < 2 * r by linarith)]
  · rw [ite_eq_right h]
    split_ifs with h'
    · exact gRad_nonneg hs (by positivity) (by linarith)
    · exact le_rfl

/-- Splitting a pair sum over `Fin (m * n)` (labels `(a, i)`: member `a` of group `i`) into the
within-group and cross-group parts. -/
theorem sum_filter_lt_le_grp {m n : ℕ} (φ : Fin (m * n) → Fin (m * n) → ℝ)
    {W : ℝ} (hW : 0 ≤ W) (ψ : Fin n → Fin n → ℝ) (hψ : ∀ i l, i ≠ l → 0 ≤ ψ i l)
    (hw : ∀ i (a b : Fin m), a ≠ b → φ (finProdFinEquiv (a, i)) (finProdFinEquiv (b, i)) ≤ W)
    (hc : ∀ i l (a b : Fin m), i ≠ l →
      φ (finProdFinEquiv (a, i)) (finProdFinEquiv (b, l)) ≤ ψ i l) :
    ∑ p ∈ (Finset.univ : Finset (Fin (m * n) × Fin (m * n))).filter (fun p => p.1 < p.2),
        φ p.1 p.2 ≤
      (m : ℝ) ^ 2 * (n * W + ∑ i, ∑ l ∈ Finset.univ.filter (· ≠ i), ψ i l) := by
  set f : Fin n → Fin n → ℝ := fun i l => if i = l then W else ψ i l with hf
  have hf0 : ∀ i l, 0 ≤ f i l := fun i l => by
    simp only [hf]
    split_ifs with h
    · exact hW
    · exact hψ i l h
  set U : Fin (m * n) → Fin (m * n) → ℝ := fun j j' =>
    f (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j').2 with hU
  have hle : ∀ p ∈ (Finset.univ : Finset (Fin (m * n) × Fin (m * n))).filter (fun p => p.1 < p.2),
      φ p.1 p.2 ≤ U p.1 p.2 := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2.ne
    obtain ⟨⟨a, i⟩, ha⟩ : ∃ x, finProdFinEquiv x = p.1 := ⟨_, finProdFinEquiv.apply_symm_apply p.1⟩
    obtain ⟨⟨b, l⟩, hb⟩ : ∃ x, finProdFinEquiv x = p.2 := ⟨_, finProdFinEquiv.apply_symm_apply p.2⟩
    simp only [hU, hf, ← ha, ← hb, Equiv.symm_apply_apply]
    split_ifs with hil
    · subst hil
      refine hw i a b fun hab => hne ?_
      rw [← ha, ← hb, hab]
    · exact hc i l a b hil
  have hrow : ∀ i : Fin n, ∑ l, f i l = W + ∑ l ∈ Finset.univ.filter (· ≠ i), ψ i l := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.filter_ne']
    simp only [hf, ite_eq_left (rfl : i = i)]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hl))]
  calc _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin (m * n) × Fin (m * n))).filter (fun p => p.1 < p.2),
          U p.1 p.2 := Finset.sum_le_sum hle
    _ ≤ ∑ p : Fin (m * n) × Fin (m * n), U p.1 p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => hf0 _ _
    _ = ∑ x : Fin m × Fin n, ∑ y : Fin m × Fin n, f x.2 y.2 := by
        rw [Fintype.sum_prod_type, ← finProdFinEquiv.sum_comp]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← finProdFinEquiv.sum_comp]
        simp only [hU, Equiv.symm_apply_apply]
    _ = (m : ℝ) ^ 2 * ∑ i, ∑ l, f i l := by
        simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
    _ = _ := by
        simp only [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]

/-- E5c/E5d, configuration level: the near-field sum is at most the within-group part
`m² n |g(a₀)|` plus the cross-group centre sum. -/
theorem nearField_sum_le {m n : ℕ} (Z : Config d (m * n)) (C : Fin n → Pos d) {s r L a₀ : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r) (hr1 : r ≤ 1) (hrL : r ≤ L) (ha₀ : 0 < a₀)
    (hwithin : ∀ i (a b : Fin m), a ≠ b →
      a₀ ≤ ‖(Z (finProdFinEquiv (a, i))).1 - (Z (finProdFinEquiv (b, i))).1‖)
    (hCpos : ∀ i l, i ≠ l → 0 < ‖C i - C l‖)
    (hcross : ∀ i l (a b : Fin m), i ≠ l →
      ‖C i - C l‖ / 2 ≤ ‖(Z (finProdFinEquiv (a, i))).1 - (Z (finProdFinEquiv (b, l))).1‖)
    (hL : ∀ j j', ‖(Z j).1 - (Z j').1‖ ≤ L) :
    ∑ p ∈ (Finset.univ : Finset (Fin (m * n) × Fin (m * n))).filter (fun p => p.1 < p.2),
        |rieszPotential s ((Z p.1).1 - (Z p.2).1) - potTr s r L (Z p.1, Z p.2)| ≤
      (m : ℝ) ^ 2 * (n * |gRad s a₀| + ∑ i, ∑ l ∈ Finset.univ.filter (· ≠ i),
        if ‖C i - C l‖ < 2 * r then gRad s (‖C i - C l‖ / 2) else 0) := by
  refine sum_filter_lt_le_grp
    (fun j j' => |rieszPotential s ((Z j).1 - (Z j').1) - potTr s r L (Z j, Z j')|)
    (abs_nonneg _) _ (fun i l hil => ?_) (fun i a b hab => ?_) (fun i l a b hil => ?_)
  · split_ifs with h
    · exact gRad_nonneg hs (by linarith [hCpos i l hil]) (by linarith)
    · exact le_rfl
  · rw [rieszPotential_eq_gRad]
    exact abs_gRad_sub_clamp_le_within hs hr hr1 hrL ha₀ (hwithin i a b hab) (hL _ _)
  · rw [rieszPotential_eq_gRad]
    exact abs_gRad_sub_clamp_le_cross hs hr hr1 hrL (hCpos i l hil) (hcross i l a b hil) (hL _ _)

/-- Member-to-centre (E5d): `x_{a,i}(t) - C_i = (x - x̂) + t P_i + y_{i,a}(t)`. -/
theorem member_offset_le {m n : ℕ} {C P : Fin n → Pos d} {w : Fin n → ℝ → Config d m}
    {x : Config d (m * n)} {t E ρP W : ℝ}
    (hx : ∀ j, ‖(x j).1 - (grpConfig C P w t j).1‖ ≤ E) (hP : ∀ i, ‖P i‖ ≤ ρP)
    (hw : ∀ i a, ‖(w i t a).1‖ ≤ W) (a : Fin m) (i : Fin n) :
    ‖(x (finProdFinEquiv (a, i))).1 - C i‖ ≤ |t| * ρP + W + E := by
  have e : (x (finProdFinEquiv (a, i))).1 - C i =
      ((x (finProdFinEquiv (a, i))).1 - (grpConfig C P w t (finProdFinEquiv (a, i))).1) +
        (t • P i + (w i t a).1) := by
    rw [grpConfig_fst]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 := hx (finProdFinEquiv (a, i))
  have h2 : ‖t • P i + (w i t a).1‖ ≤ |t| * ρP + W := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_left (hP i) (abs_nonneg t)
    linarith [hw i a]
  linarith

/-- Comparability with centre distances (E5d): offsets `≤ 2B` and centre separation `> 8B` give
cross distances `≥ |C_i - C_l| / 2`; centres in the ball of radius `ρC` give distances `≤ L`. -/
theorem cross_dist_of_offsets {m n : ℕ} (Z : Config d (m * n)) (C : Fin n → Pos d) {B ρC L : ℝ}
    (hB : 0 ≤ B) (hoff : ∀ a i, ‖(Z (finProdFinEquiv (a, i))).1 - C i‖ ≤ 2 * B)
    (hsep : ∀ i l, i ≠ l → 8 * B < ‖C i - C l‖) (hC : ∀ i, ‖C i‖ ≤ ρC)
    (hBL : 2 * ρC + 4 * B ≤ L) :
    (∀ i l, i ≠ l → 0 < ‖C i - C l‖) ∧
    (∀ i l (a b : Fin m), i ≠ l →
      ‖C i - C l‖ / 2 ≤ ‖(Z (finProdFinEquiv (a, i))).1 - (Z (finProdFinEquiv (b, l))).1‖) ∧
    ∀ j j', ‖(Z j).1 - (Z j').1‖ ≤ L := by
  refine ⟨fun i l hil => by linarith [hsep i l hil], fun i l a b hil => ?_, fun j j' => ?_⟩
  · have e : C i - C l = ((C i - (Z (finProdFinEquiv (a, i))).1) +
        ((Z (finProdFinEquiv (a, i))).1 - (Z (finProdFinEquiv (b, l))).1)) +
        ((Z (finProdFinEquiv (b, l))).1 - C l) := by abel
    have h : ‖(C i - (Z (finProdFinEquiv (a, i))).1) +
        ((Z (finProdFinEquiv (a, i))).1 - (Z (finProdFinEquiv (b, l))).1) +
        ((Z (finProdFinEquiv (b, l))).1 - C l)‖ ≤ ‖C i - (Z (finProdFinEquiv (a, i))).1‖ +
        ‖(Z (finProdFinEquiv (a, i))).1 - (Z (finProdFinEquiv (b, l))).1‖ +
        ‖(Z (finProdFinEquiv (b, l))).1 - C l‖ := norm_add₃_le
    rw [← e, norm_sub_rev (C i) ((Z (finProdFinEquiv (a, i))).1)] at h
    linarith [hoff a i, hoff b l, hsep i l hil]
  · obtain ⟨⟨a, i⟩, rfl⟩ : ∃ x, finProdFinEquiv x = j := ⟨_, finProdFinEquiv.apply_symm_apply j⟩
    obtain ⟨⟨b, l⟩, rfl⟩ : ∃ x, finProdFinEquiv x = j' := ⟨_, finProdFinEquiv.apply_symm_apply j'⟩
    have e : (Z (finProdFinEquiv (a, i))).1 - (Z (finProdFinEquiv (b, l))).1 =
        (((Z (finProdFinEquiv (a, i))).1 - C i) + C i) - (((Z (finProdFinEquiv (b, l))).1 - C l) + C l) := by
      abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_add_le ((Z (finProdFinEquiv (a, i))).1 - C i) (C i),
      norm_add_le ((Z (finProdFinEquiv (b, l))).1 - C l) (C l), hoff a i, hoff b l, hC i, hC l]

/-- E5d, pairs, member-to-centre at the endpoints: eventually in `n`, for allowed centres and pair
orbits with parameters in the compact `K`, every member of the exact motion at `t = ±h` lies within
`2B` of its group centre (`h ρP + |y(±h)| + Cst h² A_N ≤ 2B` since `h / B → 0`). -/
theorem pair_offset_endpoint2 {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hsr : (0 < s ∧ s < d) ∨ s = 0)
    {δ : FailData d} (hδ : IsFailData d s δ) {lam : ℝ} (hlam : 0 < lam) {K : Set (PairParam d)}
    (hK : IsCompact K) (hKdom : ∀ k ∈ K, IsPairParamDomain s k) :
    ∀ᶠ n : ℕ in atTop, ∀ (Cc P : Fin n → Pos d) (X : Fin n → Config d 2),
      IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ 2 n Cc P →
      (∀ i, ∃ k ∈ K, ∃ w, IsPairOrbit s lam (2 * n) k w ∧ w 0 = X i) →
      ∀ t : ℝ, (t = -stepH δ.H (2 * n) ∨ t = stepH δ.H (2 * n)) →
      ∀ (a : Fin 2) (i : Fin n),
        ‖(exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)) t
              (grpConfig Cc P (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) 0)
              (finProdFinEquiv (a, i))).1 - Cc i‖ ≤ 2 * sepB δ.D (2 * n) := by
  have hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := hsr.imp id (fun h => ⟨h, hd⟩)
  obtain ⟨hρC, hρP, -, -, -, -, -, -, -, -, -, -, -, hC₀, hR₀, -, h4, hDH, hDH0⟩ := hδ
  have hd0 : (0 : ℝ) < 1 / (d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  obtain ⟨C₁, hend, hrate, hHB⟩ : ∃ C₁ : ℝ,
      (∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ w : ℝ → Config d 2,
        IsPairOrbit s lam N k w → ∀ t : ℝ, |t| = (N : ℝ) ^ (-δ.H) →
          ‖(w t 0).1‖ ≤ C₁ * (N : ℝ) ^ (-δ.H)) ∧
      Tendsto (fun N : ℕ => accelA d s δ.D N * stepH δ.H N) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => stepH δ.H N / sepB δ.D N) atTop (𝓝 0) := by
    rcases hsr with ⟨hs, hsd⟩ | rfl
    · obtain ⟨hD1, hDH', hH1⟩ := hDH hs
      have hD : 0 < δ.D := lt_trans hd0 hD1
      have hDs : δ.D * s < 1 := by
        have := lt_trans hDH' hH1
        rwa [lt_div_iff₀ hs] at this
      obtain ⟨c, C, hc, h⟩ := pair_endpoint_pos hs hlam (lt_trans hD hDH') hH1 hK hKdom
      refine ⟨C, ?_, Impl.LaneG.Perturb.tendsto_accelA_mul_stepH hs hsd hD hDH' hDs,
        tendsto_stepH_div_sepB hDH'⟩
      filter_upwards [h] with N hN k hk w hw t ht
      exact (hN k hk w hw t ht).2
    · obtain ⟨hD3, hH⟩ := hDH0 rfl
      obtain ⟨c, C, hc, h⟩ := pair_endpoint_log (H := δ.H) hlam (by rw [hH]; norm_num) hK hKdom
      refine ⟨C, ?_, ?_, tendsto_stepH_div_sepB (by rw [hD3, hH]; norm_num)⟩
      · filter_upwards [h] with N hN k hk w hw t ht
        exact (hN k hk w hw t ht).2
      · rw [hD3, hH]
        exact tendsto_accelA_mul_stepH_zero
  obtain ⟨hex, Cst, hCst, N₀, hN⟩ := (lem_perturb d s hs').1 hd lam hlam δ.D δ.H ⟨hDH, hDH0⟩
    δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ hρC hρP hC₀ hR₀
    (fun h0 => by obtain ⟨a, b, c, e, -⟩ := h4 h0; exact ⟨a, b, by linarith, e⟩) K hK hKdom
  have hgN : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by norm_num)) tendsto_id
  set κ : ℝ := δ.ρP + |C₁| + 1 with hκ
  have hκpos : 0 < κ := by positivity
  have hsmall : ∀ᶠ n : ℕ in atTop, accelA d s δ.D (2 * n) * stepH δ.H (2 * n) ≤ 1 / Cst :=
    (hrate.comp hgN).eventually (ge_mem_nhds (by positivity))
  have hsmallB : ∀ᶠ n : ℕ in atTop, stepH δ.H (2 * n) / sepB δ.D (2 * n) ≤ 2 / κ :=
    (hHB.comp hgN).eventually (ge_mem_nhds (by positivity))
  filter_upwards [hsmall, hsmallB, hgN.eventually hend, eventually_ge_atTop N₀,
    eventually_gt_atTop 0] with n hn hnB hendn hnN hpos
  intro Cc P X hall hX t ht a i
  have hh : 0 < stepH δ.H (2 * n) := Real.rpow_pos_of_pos (by positivity) _
  have hB : 0 < sepB δ.D (2 * n) := Real.rpow_pos_of_pos (by positivity) _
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
  have hW : ∀ i (b : Fin 2), ‖(groupOrbitOf s (lam / (2 * n : ℕ)) (X i) t b).1‖ ≤
      |C₁| * stepH δ.H (2 * n) := by
    intro i b
    obtain ⟨k, hk, hwk⟩ := hw i
    rw [Impl.LaneG.Perturb.pair_norm_eq hwk t b]
    refine (hendn k hk _ hwk t habs).trans ?_
    unfold stepH
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by positivity) _)
  have hoff := member_offset_le (fun j => (hbound t htI j).1) (fun i => (hall.1 i).2) hW a i
  refine hoff.trans ?_
  have hA0 : 0 ≤ accelA d s δ.D (2 * n) := Impl.LaneG.Perturb.accelA_nonneg _
  have hE : Cst * t ^ 2 * accelA d s δ.D (2 * n) ≤ stepH δ.H (2 * n) := by
    have ht2 : t ^ 2 = stepH δ.H (2 * n) * stepH δ.H (2 * n) := by rw [← sq_abs, habs, sq]
    rw [ht2]
    have h1 : Cst * (accelA d s δ.D (2 * n) * stepH δ.H (2 * n)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hn hCst.le
      rwa [mul_one_div_cancel hCst.ne'] at this
    nlinarith
  have hκB : κ * stepH δ.H (2 * n) ≤ 2 * sepB δ.D (2 * n) := by
    rw [div_le_div_iff₀ hB hκpos] at hnB
    linarith
  rw [habs]
  nlinarith [abs_nonneg C₁]

/-- Energy of a group configuration with velocities `≤ M` and distances `≥ ℓ m₀`, coupling
`c = ℓ^s` (`s > 0`): at most `m M²/2 + m² m₀^{-s}/(2s)`. -/
theorem groupEnergy_le_of_bounds {m : ℕ} {s c ℓ M m₀ : ℝ} (hs : 0 < s) (hc : 0 < c) (hℓ : 0 < ℓ)
    (hℓc : ℓ ^ s = c) (hm₀ : 0 < m₀) (Z : Config d m) (hv : ∀ a, ‖(Z a).2‖ ≤ M)
    (hx : ∀ a b, a ≠ b → ℓ * m₀ ≤ ‖(Z a).1 - (Z b).1‖) :
    groupEnergy s c Z ≤ m * M ^ 2 / 2 + (m : ℝ) ^ 2 * (m₀ ^ (-s) / s) / 2 := by
  set K : ℝ := ℓ ^ (-s) * (m₀ ^ (-s) / s) with hK
  have hK0 : 0 ≤ K := by positivity
  have hcK : c * K = m₀ ^ (-s) / s := by
    rw [hK, Real.rpow_neg hℓ.le, hℓc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have h1 : ∑ a, ‖(Z a).2‖ ^ 2 / 2 ≤ m * M ^ 2 / 2 := by
    calc ∑ a, ‖(Z a).2‖ ^ 2 / 2 ≤ ∑ _a : Fin m, M ^ 2 / 2 := Finset.sum_le_sum fun a _ => by
          have := pow_le_pow_left₀ (norm_nonneg _) (hv a) 2
          linarith
      _ = m * M ^ 2 / 2 := by simp [Finset.sum_const]; ring
  have h2 : ∀ a b, b ∈ Finset.univ.filter (· ≠ a) →
      KineticRiesz.rieszPotential s ((Z a).1 - (Z b).1) ≤ K := by
    intro a b hb
    have hab : a ≠ b := Ne.symm (Finset.mem_filter.1 hb).2
    rw [rieszPotential_eq_gRad]
    refine (gRad_anti hs.le (by positivity) (hx a b hab)).trans (le_of_eq ?_)
    simp only [gRad, hs.ne', ite_false, hK]
    rw [Real.mul_rpow hℓ.le hm₀.le]
    ring
  have h3 : ∑ a, ∑ b ∈ Finset.univ.filter (· ≠ a),
      KineticRiesz.rieszPotential s ((Z a).1 - (Z b).1) ≤ (m : ℝ) ^ 2 * K := by
    calc _ ≤ ∑ _a : Fin m, ∑ _b : Fin m, K := Finset.sum_le_sum fun a _ =>
          (Finset.sum_le_sum fun b hb => h2 a b hb).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hK0)
      _ = (m : ℝ) ^ 2 * K := by simp [Finset.sum_const]; ring
  unfold groupEnergy
  have h4 : c / 2 * ∑ a, ∑ b ∈ Finset.univ.filter (· ≠ a),
      KineticRiesz.rieszPotential s ((Z a).1 - (Z b).1) ≤ (m : ℝ) ^ 2 * (m₀ ^ (-s) / s) / 2 := by
    calc _ ≤ c / 2 * ((m : ℝ) ^ 2 * K) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (m : ℝ) ^ 2 * (c * K) / 2 := by ring
      _ = _ := by rw [hcK]
  linarith

/-- Positions along a group orbit (`s > 0`) grow at most linearly, with the speed bound
`√(2E)` from energy conservation. -/
theorem groupOrbit_fst_le_of_energy {m : ℕ} {s c V : ℝ} (hs : 0 < s) (hc : 0 < c)
    {w : ℝ → Config d m} (hw : IsGroupOrbit s c w) (hV : 0 ≤ V)
    (hE : groupEnergy s c (w 0) ≤ V ^ 2 / 2) (t : ℝ) (a : Fin m) :
    ‖(w t a).1‖ ≤ ‖(w 0 a).1‖ + V * |t| := by
  have hsol : ∀ a b : ℝ, ∀ u ∈ Icc a b, NoCollision (w u) ∧
      HasDerivWithinAt w (pairField c (rieszForce s) (w u)) (Icc a b) u :=
    fun a b u _ => ⟨hw.1 u, (hw.2 u).hasDerivWithinAt⟩
  have hcons : ∀ u, groupEnergy s c (w u) = groupEnergy s c (w 0) := by
    intro u
    rcases le_total 0 u with h | h
    · exact groupEnergy_eq s c (hsol 0 u) u ⟨h, le_rfl⟩
    · exact (groupEnergy_eq s c (hsol u 0) 0 ⟨h, le_rfl⟩).symm
  have hvel : ∀ u, ‖(w u a).2‖ ≤ V := by
    intro u
    have h1 := (energy_bounds hs hc (w u)).1 a
    rw [hcons u] at h1
    by_contra hlt
    rw [not_le] at hlt
    nlinarith [norm_nonneg (w u a).2]
  have hder : ∀ u ∈ (univ : Set ℝ), HasDerivWithinAt (fun τ => (w τ a).1) (w u a).2 univ u := by
    intro u _
    have h := ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Phase d) a)).hasFDerivAt.comp_hasDerivAt
      u (hw.2 u)
    exact h.hasDerivWithinAt
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder (fun u _ => hvel u) convex_univ
    (mem_univ 0) (mem_univ t)
  rw [sub_zero, Real.norm_eq_abs] at this
  have h2 := norm_le_insert' (w t a).1 (w 0 a).1
  linarith

/-- E5d, triples (`d = 1`), member-to-centre at the endpoints: eventually in `n`, for allowed
centres and central phases in the support of `χ`, every member of the exact motion at `t = ±h` lies
within `2B` of its group centre (`h ρP + ℓ M + V h + Cst h² A_N ≤ 2B`, `ℓ = (λ/N)^{1/s}`). -/
theorem triple_offset_endpoint {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {δ : FailData 1}
    (hδ : IsFailData 1 s δ) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ n : ℕ in atTop, ∀ (C P : Fin n → Pos 1) (Y : Fin n → Config 1 2),
      IsAllowedCenters 1 s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize 1) n C P →
      (∀ i, Y i ∈ tsupport δ.χ) →
      ∀ t : ℝ, (t = -stepH δ.H (grpSize 1 * n) ∨ t = stepH δ.H (grpSize 1 * n)) →
      ∀ (a : Fin (grpSize 1)) (i : Fin n),
        ‖(exactFlowAt (odeField s lam) (-stepH δ.H (grpSize 1 * n)) (stepH δ.H (grpSize 1 * n)) t
            (grpConfig C P (fun i => groupOrbitOf s (lam / (grpSize 1 * n : ℕ))
              (tripleInt s lam (grpSize 1 * n) (Y i))) 0) (finProdFinEquiv (a, i))).1 - C i‖ ≤
          2 * sepB δ.D (grpSize 1 * n) := by
  obtain ⟨m₀, hm₀, M, hM, hbd⟩ := triple_bounds hs hs1 hδ
  have hδ' := hδ
  obtain ⟨hρC, hρP, -, -, -, -, -, -, -, -, -, htri, -, hC₀, hR₀, -, -, hDH, -⟩ := hδ'
  obtain ⟨-, -, -, hχc, hsub, -, -⟩ := htri rfl
  obtain ⟨hD1, hDH', hH1⟩ := hDH hs
  have hD : 0 < δ.D := by
    have : (0 : ℝ) < 1 / ((1 : ℕ) : ℝ) := by norm_num
    linarith
  have hDs : δ.D * s < 1 := by
    have := lt_trans hDH' hH1
    rwa [lt_div_iff₀ hs] at this
  have hs' : (0 < s ∧ s < ((1 : ℕ) : ℝ)) ∨ (s = 0 ∧ 2 ≤ 1) := Or.inl ⟨hs, by simpa using hs1⟩
  have hU' : tripleNbhd 1 s = Classical.choose ((lem_perturb 1 s hs').2 rfl) := by
    unfold tripleNbhd
    split_ifs with h
    · rfl
    · exact absurd ⟨hs', rfl⟩ h
  obtain ⟨-, hall⟩ := Classical.choose_spec ((lem_perturb 1 s hs').2 rfl)
  set K : Set (Config 1 3) := meanZeroLift '' tsupport δ.χ with hKdef
  have hK : IsCompact K := (HasCompactSupport.isCompact hχc).image continuous_meanZeroLift
  have hKU : K ⊆ Classical.choose ((lem_perturb 1 s hs').2 rfl) := hU' ▸ hsub
  have hK0 : ∀ X ∈ K, IsMeanZero X := by
    rintro X ⟨Y, -, rfl⟩
    exact isMeanZero_meanZeroLift Y
  obtain ⟨hex, Cst, hCst, N₀, hN⟩ := hall lam hlam δ.D δ.H ⟨hDH, fun h => absurd h hs.ne'⟩ δ.ρC δ.ρP
    δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ hρC hρP hC₀ hR₀ (fun h => absurd h hs.ne') K hK hKU hK0
  have hgN : Tendsto (fun n : ℕ => grpSize 1 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by unfold grpSize; norm_num)) tendsto_id
  set E₀ : ℝ := ((grpSize 1 : ℕ) : ℝ) * M ^ 2 / 2 +
    ((grpSize 1 : ℕ) : ℝ) ^ 2 * (m₀ ^ (-s) / s) / 2 with hE₀
  have hE₀0 : 0 ≤ E₀ := by positivity
  set V : ℝ := Real.sqrt (2 * E₀) with hVdef
  have hV0 : 0 ≤ V := Real.sqrt_nonneg _
  have hV2 : V ^ 2 / 2 = E₀ := by rw [hVdef, Real.sq_sqrt (by positivity)]; ring
  set κ : ℝ := δ.ρP + V + 1 with hκ
  have hκpos : 0 < κ := by positivity
  have hrate := (Impl.LaneG.Perturb.tendsto_accelA_mul_stepH (d := 1) hs (by simpa using hs1) hD
    hDH' hDs).comp hgN
  have hsmall : ∀ᶠ n : ℕ in atTop,
      accelA 1 s δ.D (grpSize 1 * n) * stepH δ.H (grpSize 1 * n) ≤ 1 / Cst :=
    hrate.eventually (ge_mem_nhds (by positivity))
  have hsmallB : ∀ᶠ n : ℕ in atTop,
      stepH δ.H (grpSize 1 * n) / sepB δ.D (grpSize 1 * n) ≤ 1 / κ :=
    ((tendsto_stepH_div_sepB hDH').comp hgN).eventually (ge_mem_nhds (by positivity))
  have hsmallL : ∀ᶠ n : ℕ in atTop,
      (lam / ((grpSize 1 * n : ℕ) : ℝ)) ^ (1 / s) / sepB δ.D (grpSize 1 * n) ≤ 1 / (M + 1) :=
    ((tendsto_ell_lam_div_sepB hs hDs hlam.le).comp hgN).eventually (ge_mem_nhds (by positivity))
  filter_upwards [hsmall, hsmallB, hsmallL, eventually_ge_atTop N₀, hgN.eventually_gt_atTop 0]
    with n hn hnB hnL hnN hpos
  intro C P Y hall' hY t ht a i
  set N : ℕ := grpSize 1 * n with hNdef
  set h := stepH δ.H N with hhdef
  have hh : 0 < h := Real.rpow_pos_of_pos (by exact_mod_cast hpos) _
  have hNpos : 0 < N := hpos
  have hB : 0 < sepB δ.D N := Real.rpow_pos_of_pos (by exact_mod_cast hNpos) _
  have hc : 0 < lam / (N : ℝ) := div_pos hlam (by exact_mod_cast hNpos)
  set ℓ : ℝ := (lam / (N : ℝ)) ^ (1 / s) with hℓdef
  have hℓ : 0 < ℓ := Real.rpow_pos_of_pos hc _
  have hℓs : ℓ ^ s = lam / (N : ℝ) := Impl.LaneG.Perturb.rpow_inv_rpow_self hs hc
  have hw : ∀ i, IsGroupOrbit s (lam / (N : ℝ)) (groupOrbitOf s (lam / (N : ℕ)) (tripleInt s lam N (Y i))) ∧
      groupOrbitOf s (lam / (N : ℕ)) (tripleInt s lam N (Y i)) 0 = tripleInt s lam N (Y i) := by
    intro i
    obtain ⟨w', hw'⟩ := hex N hNpos (meanZeroLift (Y i)) ⟨Y i, hY i, rfl⟩
    exact groupOrbitOf_spec_of_exists ⟨w', hw'.1, hw'.2⟩
  obtain ⟨x, hx, huniq, hbound⟩ := (hN n (by omega)).1 C P
    (fun i => groupOrbitOf s (lam / (N : ℕ)) (tripleInt s lam N (Y i))) hall'
    (fun i => ⟨meanZeroLift (Y i), ⟨Y i, hY i, rfl⟩, (hw i).1, (hw i).2⟩)
  have htI : t ∈ Icc (-h) h := by
    rcases ht with rfl | rfl
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, le_rfl⟩
  have habs : |t| = h := by
    rcases ht with rfl | rfl
    · rw [abs_neg, abs_of_pos hh]
    · exact abs_of_pos hh
  have e : exactFlowAt (odeField s lam) (-h) h t (grpConfig C P
      (fun i => groupOrbitOf s (lam / (N : ℕ)) (tripleInt s lam N (Y i))) 0) = x t :=
    exactFlowAt_eq_of_unique hx huniq htI
  rw [e]
  -- the internal motion: positions `≤ ℓ M + V h`
  have hW : ∀ i (b : Fin (grpSize 1)),
      ‖(groupOrbitOf s (lam / (N : ℕ)) (tripleInt s lam N (Y i)) t b).1‖ ≤ ℓ * M + V * h := by
    intro i b
    have hZ0 : ∀ b : Fin (grpSize 1), tripleInt s lam N (Y i) b =
        (ℓ • (meanZeroLift (Y i) (Fin.cast (by simp [grpSize]) b)).1,
          (meanZeroLift (Y i) (Fin.cast (by simp [grpSize]) b)).2) := fun b => rfl
    have hE : groupEnergy s (lam / (N : ℝ))
        (groupOrbitOf s (lam / (N : ℕ)) (tripleInt s lam N (Y i)) 0) ≤ V ^ 2 / 2 := by
      rw [(hw i).2, hV2]
      refine groupEnergy_le_of_bounds hs hc hℓ hℓs hm₀ _ (fun b => ?_) (fun b b' hbb => ?_)
      · rw [hZ0 b]
        exact ((hbd (Y i) (hY i)).1 _).2
      · rw [hZ0 b, hZ0 b', ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hℓ]
        exact mul_le_mul_of_nonneg_left ((hbd (Y i) (hY i)).2 _ _
          ((Fin.cast_injective _).ne hbb)) hℓ.le
    have h1 := groupOrbit_fst_le_of_energy hs hc (hw i).1 hV0 hE t b
    rw [(hw i).2, hZ0 b, norm_smul, Real.norm_eq_abs, abs_of_pos hℓ, habs] at h1
    have h2 := mul_le_mul_of_nonneg_left ((hbd (Y i) (hY i)).1
      (Fin.cast (by simp [grpSize]) b)).1 hℓ.le
    linarith
  have hoff := member_offset_le (fun j => (hbound t htI j).1) (fun i => (hall'.1 i).2) hW a i
  refine hoff.trans ?_
  have hA0 : 0 ≤ accelA 1 s δ.D N := Impl.LaneG.Perturb.accelA_nonneg _
  have hEr : Cst * t ^ 2 * accelA 1 s δ.D N ≤ h := by
    have ht2 : t ^ 2 = h * h := by rw [← sq_abs, habs, sq]
    rw [ht2]
    have h1 : Cst * (accelA 1 s δ.D N * h) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hn hCst.le
      rwa [mul_one_div_cancel hCst.ne'] at this
    nlinarith
  have hκB : κ * h ≤ sepB δ.D N := by
    rw [div_le_div_iff₀ hB hκpos] at hnB
    linarith
  have hMB : (M + 1) * ℓ ≤ sepB δ.D N := by
    rw [div_le_div_iff₀ hB (by positivity)] at hnL
    linarith
  have hκB' : (δ.ρP + V + 1) * h ≤ sepB δ.D N := by rw [hκ] at hκB; exact hκB
  have hfin : |t| * δ.ρP + (ℓ * M + V * h) + Cst * t ^ 2 * accelA 1 s δ.D N ≤ 2 * sepB δ.D N := by
    rw [habs]
    nlinarith [hκB', hMB, hEr, hℓ, hM]
  exact hfin

end KineticRiesz.Impl.LaneG.Failure
