module

public import KineticRiesz.Impl.LaneC.FailIII.TailsOne
public import KineticRiesz.Impl.LaneC.FailIII.PosOne
public import KineticRiesz.Impl.LaneC.FailIII.Endpoint

/-!
# th:failure (iii), node Fiii4 (part 4d, D4): endpoint phases at a fixed restriction level (triples)

Source l.6372-6378 with eq:motion (SEALED `lem_perturb`, triple clause) and the triple tails (TailsOne).
`endpoint_triple` (deterministic, `d = 1`, `0 < s < 1`, carrier `3 * n`): for admissible
data with `IsFailData1Reg` and `IsFailData1Disp` (the two d = 1 guards of Fiii4-pos v2), eventually in
`n`, for every allowed configuration with centres and boosts in the level-`j` balls and central phases in
`tsupport χ`, every member of the exact motion at `-h`, and the `S`-image (`S = -id` for `d = 1`) of
every member at `+h`, lies in `closedBall 0 (radOut j ρC) ×ˢ cthickening (radOut j ρP) (triUSet δ s)`.
The `+h` side uses time reversal (`velRevL`) and the velocity-reversal invariance of `χ` (IsFailData).
The collision-free solution on `[-h,h]` comes from `lem_perturb` (as in G's `triple_within_endpoint`).

Author C (sub-chain (iii)), reviewer B. Unconditional. Consumer: Fiii4 part 4d (LiftOne).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneD.FailTriple

/-- Velocity reversal of a central phase. -/
@[expose] def phaseRev (Y : Config 1 2) : Config 1 2 := fun a => ((Y a).1, -(Y a).2)

theorem meanZeroLift_phaseRev (Y : Config 1 2) :
    meanZeroLift (phaseRev Y) = velRevL (meanZeroLift Y) := by
  funext a
  fin_cases a <;> simp [meanZeroLift, phaseRev, velRevL] <;> abel

theorem srcS_one (x : Pos 1) : srcS 1 x = -x := by
  unfold srcS
  simp

theorem phaseRev_mem_tsupport {δ : FailData 1}
    (hχrev : ∀ Y : Config 1 2, δ.χ (fun a => ((Y a).1, -(Y a).2)) = δ.χ Y) {Y : Config 1 2}
    (hY : Y ∈ tsupport δ.χ) : phaseRev Y ∈ tsupport δ.χ := by
  have hR : Continuous phaseRev := by
    unfold phaseRev
    fun_prop
  have hsupp : phaseRev '' Function.support δ.χ ⊆ Function.support δ.χ := by
    rintro _ ⟨Z, hZ, rfl⟩
    rw [Function.mem_support] at hZ ⊢
    unfold phaseRev
    rwa [hχrev]
  exact closure_mono hsupp (image_closure_subset_closure_image hR ⟨Y, hY, rfl⟩)

/-- `h / ℓ → ∞`: the step `h = N^{-H}` against the triple time scale `ℓ = (λ/N)^{1/s}` (`H < 1/s`). -/
theorem tendsto_step_div_scale {s H lam : ℝ} (hs : 0 < s) (hH1 : H < 1 / s) (hlam : 0 < lam) :
    Tendsto (fun N : ℕ => stepH H N / (lam / N) ^ (1 / s)) atTop atTop := by
  have hp : 0 < 1 / s - H := by linarith
  have h1 : Tendsto (fun N : ℕ => lam ^ (-(1 / s)) * (N : ℝ) ^ (1 / s - H)) atTop atTop :=
    Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hlam _)
      ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 := Real.rpow_pos_of_pos hlam (1 / s)
  have h3 := Real.rpow_pos_of_pos hN' (1 / s)
  have h4 := Real.rpow_pos_of_pos hN' (-H)
  unfold stepH
  rw [Real.div_rpow hlam.le hN'.le, Real.rpow_neg hlam.le, show 1 / s - H = -H + 1 / s by ring,
    Real.rpow_add hN']
  field_simp

/-- Fiii4 part 4d (D4): endpoint phases of the exact motion at a fixed level `j` (triples). -/
theorem endpoint_triple {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {δ : FailData 1}
    (hδ : IsFailData 1 s δ) (hReg : IsFailData1Reg 1 s δ) (hDisp : IsFailData1Disp s δ)
    {lam : ℝ} (hlam : 0 < lam) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (Cc P : Fin n → Pos 1) (Y : Fin n → Config 1 2),
      IsAllowedCenters 1 s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (3) n Cc P →
      (∀ i, ‖Cc i‖ ≤ radIn j δ.ρC ∧ ‖P i‖ ≤ radIn j δ.ρP) →
      (∀ i, Y i ∈ tsupport δ.χ) →
      ∀ jj : Fin (3 * n),
        exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n))
            (-stepH δ.H (3 * n))
            (grpConfig (m := 3) Cc P (fun i => groupOrbitOf s (lam / (3 * n : ℕ))
              (tripleInt s lam (3 * n) (Y i))) 0) jj ∈
          closedBall (0 : Pos 1) (radOut j δ.ρC) ×ˢ cthickening (radOut j δ.ρP) (triUSet δ s) ∧
        ((srcS 1 (exactFlowAt (odeField s lam) (-stepH δ.H (3 * n))
            (stepH δ.H (3 * n)) (stepH δ.H (3 * n))
            (grpConfig (m := 3) Cc P (fun i => groupOrbitOf s (lam / (3 * n : ℕ))
              (tripleInt s lam (3 * n) (Y i))) 0) jj).1,
          srcS 1 (exactFlowAt (odeField s lam) (-stepH δ.H (3 * n))
            (stepH δ.H (3 * n)) (stepH δ.H (3 * n))
            (grpConfig (m := 3) Cc P (fun i => groupOrbitOf s (lam / (3 * n : ℕ))
              (tripleInt s lam (3 * n) (Y i))) 0) jj).2) : Phase 1) ∈
          closedBall (0 : Pos 1) (radOut j δ.ρC) ×ˢ cthickening (radOut j δ.ρP) (triUSet δ s) := by
  have hKU := isCompact_triUSet hδ hReg
  obtain ⟨c₀, hc₀, hU⟩ := hDisp
  have hδ' := hδ
  obtain ⟨hρC, hρP, -, -, -, -, -, -, -, -, -, htri, -, hC₀, hR₀, -, -, hDH, -⟩ := hδ'
  obtain ⟨-, -, -, hχc, hsub, hχrev, -⟩ := htri rfl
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
  have hKU' : K ⊆ Classical.choose ((lem_perturb 1 s hs').2 rfl) := hU' ▸ hsub
  have hK0 : ∀ X ∈ K, IsMeanZero X := by
    rintro X ⟨Y, -, rfl⟩
    exact isMeanZero_meanZeroLift Y
  obtain ⟨hex, Cst, hCst, N₀, hN⟩ := hall lam hlam δ.D δ.H ⟨hDH, fun h => absurd h hs.ne'⟩ δ.ρC δ.ρP
    δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ hρC hρP hC₀ hR₀ (fun h => absurd h hs.ne') K hK hKU' hK0
  -- uniform bounds on the compact data
  obtain ⟨Mu, hMu⟩ := hKU.isBounded.exists_norm_le
  obtain ⟨Rb, hRb⟩ := hK.isBounded.exists_norm_le
  set Kc : ℝ := 3 * c₀ ^ (-(s + 1)) with hKcdef
  set V : ℝ := Mu + Kc / s with hVdef
  have hV : ∀ Y ∈ tsupport δ.χ, ∀ a, ‖tripleU s (meanZeroLift Y) a‖ + Kc / s ≤ V ∧
      ‖tripleU s (velRevL (meanZeroLift Y)) a‖ + Kc / s ≤ V := by
    intro Y hY a
    refine ⟨by linarith [hMu _ (mem_iUnion.2 ⟨a, Y, hY, rfl⟩)], ?_⟩
    rw [← meanZeroLift_phaseRev]
    linarith [hMu _ (mem_iUnion.2 ⟨a, phaseRev Y, phaseRev_mem_tsupport hχrev hY, rfl⟩)]
  have hRb' : ∀ Y ∈ tsupport δ.χ, ∀ a, ‖(meanZeroLift Y a).1‖ ≤ Rb := by
    intro Y hY a
    calc ‖(meanZeroLift Y a).1‖ ≤ ‖meanZeroLift Y a‖ := norm_fst_le _
      _ ≤ ‖meanZeroLift Y‖ := norm_le_pi_norm _ a
      _ ≤ Rb := hRb _ ⟨Y, hY, rfl⟩
  have hj : (0 : ℝ) < 2 * ((j : ℝ) + 2) := by positivity
  set ε : ℝ := δ.ρP / (4 * ((j : ℝ) + 2)) with hεdef
  have hε : 0 < ε := by positivity
  have hH : 0 < δ.H := lt_trans hD hDH'
  have hgN : Tendsto (fun n : ℕ => 3 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by norm_num)) tendsto_id
  have hrate := (Impl.LaneG.Perturb.tendsto_accelA_mul_stepH (d := 1) hs (by simpa using hs1) hD hDH'
    hDs).comp hgN
  have hstep : Tendsto (fun N : ℕ => stepH δ.H N) atTop (𝓝 0) := by
    unfold stepH
    exact (tendsto_rpow_neg_atTop hH).comp tendsto_natCast_atTop_atTop
  have hq := (tendsto_step_div_scale hs hH1 hlam).comp hgN
  have hsmall1 : ∀ᶠ n : ℕ in atTop,
      Cst * (accelA 1 s δ.D (3 * n) * stepH δ.H (3 * n)) ≤ ε := by
    have h0 : Tendsto (fun n : ℕ => Cst * (accelA 1 s δ.D (3 * n) *
        stepH δ.H (3 * n))) atTop (𝓝 0) := by
      simpa using hrate.const_mul Cst
    exact h0.eventually (ge_mem_nhds hε)
  have hsmall2 : ∀ᶠ n : ℕ in atTop,
      stepH δ.H (3 * n) * (δ.ρP + V + 2 * ε) ≤ δ.ρC / (2 * ((j : ℝ) + 2)) := by
    have h0 : Tendsto (fun n : ℕ => stepH δ.H (3 * n) * (δ.ρP + V + 2 * ε)) atTop
        (𝓝 0) := by
      simpa using (hstep.comp hgN).mul_const (δ.ρP + V + 2 * ε)
    exact h0.eventually (ge_mem_nhds (by positivity))
  have hsmall3 : ∀ᶠ n : ℕ in atTop, Rb ≤ ε * (stepH δ.H (3 * n) /
      (lam / ((3 * n : ℕ) : ℝ)) ^ (1 / s)) :=
    (hq.const_mul_atTop hε).eventually (eventually_ge_atTop Rb)
  have hsmall4 : ∀ᶠ n : ℕ in atTop, Kc * (1 + stepH δ.H (3 * n) /
      (lam / ((3 * n : ℕ) : ℝ)) ^ (1 / s)) ^ (-s) / s ≤ ε := by
    have h1 : Tendsto (fun x : ℝ => Kc * (1 + x) ^ (-s) / s) atTop (𝓝 0) := by
      have h2 : Tendsto (fun x : ℝ => (1 + x) ^ (-s)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hs).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
      simpa using (h2.const_mul Kc).div_const s
    exact (h1.comp hq).eventually (ge_mem_nhds hε)
  filter_upwards [hsmall1, hsmall2, hsmall3, hsmall4, eventually_ge_atTop N₀, hgN.eventually_gt_atTop 0]
    with n hn1 hn2 hn3 hn4 hnN hpos
  intro Cc P Y hall' hCP hY jj
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective jj
  set N : ℕ := 3 * n with hNdef
  set h := stepH δ.H N with hhdef
  have hh : 0 < h := Real.rpow_pos_of_pos (by exact_mod_cast hpos) _
  have hNpos : 0 < N := hpos
  have hcpl : 0 < lam / (N : ℝ) := div_pos hlam (by exact_mod_cast hNpos)
  set ℓ : ℝ := (lam / (N : ℝ)) ^ (1 / s) with hℓdef
  have hℓ : 0 < ℓ := Real.rpow_pos_of_pos hcpl _
  set A := accelA 1 s δ.D N
  have hA0 : 0 ≤ A := Impl.LaneG.Perturb.accelA_nonneg _
  -- the chosen group orbits are the triple orbits of `lem_perturb`
  have hw : ∀ i, IsGroupOrbit s (lam / (N : ℝ)) (groupOrbitOf s (lam / (N : ℕ)) (tripleInt s lam N (Y i))) ∧
      groupOrbitOf s (lam / (N : ℕ)) (tripleInt s lam N (Y i)) 0 = tripleInt s lam N (Y i) := by
    intro i
    obtain ⟨w', hw'⟩ := hex N hNpos (meanZeroLift (Y i)) ⟨Y i, hY i, rfl⟩
    exact groupOrbitOf_spec_of_exists ⟨w', hw'.1, hw'.2⟩
  obtain ⟨x, hx, huniq, hbound⟩ := (hN n (by omega)).1 Cc P
    (fun i => groupOrbitOf s (lam / (N : ℕ)) (tripleInt s lam N (Y i))) hall'
    (fun i => ⟨meanZeroLift (Y i), ⟨Y i, hY i, rfl⟩, (hw i).1, (hw i).2⟩)
  have hmI : -h ∈ Icc (-h) h := ⟨le_rfl, by linarith⟩
  have hpI : h ∈ Icc (-h) h := ⟨by linarith, le_rfl⟩
  have em : exactFlowAt (odeField s lam) (-h) h (-h) (grpConfig (m := 3) Cc P
      (fun i => groupOrbitOf s (lam / (N : ℕ)) (tripleInt s lam N (Y i))) 0) = x (-h) :=
    exactFlowAt_eq_of_unique hx huniq hmI
  have ep : exactFlowAt (odeField s lam) (-h) h h (grpConfig (m := 3) Cc P
      (fun i => groupOrbitOf s (lam / (N : ℕ)) (tripleInt s lam N (Y i))) 0) = x h :=
    exactFlowAt_eq_of_unique hx huniq hpI
  rw [em, ep]
  set w := groupOrbitOf s (lam / (N : ℕ)) (tripleInt s lam N (Y i)) with hwdef
  -- the triple tails at `∓h`
  obtain ⟨hv1, hv2, hp1, hp2⟩ := tails_scaled (V := V) hs hcpl hc₀ (X := meanZeroLift (Y i))
    (hU (Y i) (hY i)) (hV (Y i) (hY i)) (hw i).1 (hw i).2 hh.le a
  have hq' : h / ℓ = stepH δ.H (3 * n) / (lam / ((3 * n : ℕ) : ℝ)) ^ (1 / s) := rfl
  rw [← hℓdef, ← hKcdef] at hv1 hv2
  rw [← hℓdef] at hp1 hp2
  have hve : Kc * (1 + h / ℓ) ^ (-s) / s ≤ ε := hn4
  have hℓR : ℓ * ‖(meanZeroLift (Y i) a).1‖ ≤ h * ε := by
    have h3 : Rb ≤ ε * (h / ℓ) := hn3
    have h5 : ℓ * Rb ≤ h * ε := by
      have := mul_le_mul_of_nonneg_left h3 hℓ.le
      rwa [show ℓ * (ε * (h / ℓ)) = h * ε by field_simp] at this
    exact (mul_le_mul_of_nonneg_left (hRb' _ (hY i) a) hℓ.le).trans h5
  have hgc : ∀ t, grpConfig (m := 3) Cc P (fun i => groupOrbitOf s (lam / (N : ℕ)) (tripleInt s lam N (Y i))) t
      (finProdFinEquiv (a, i)) = (Cc i + t • P i + (w t a).1, P i + (w t a).2) := by
    intro t; simp [grpConfig, hwdef] <;> exact ⟨rfl, rfl⟩
  have hep : ∀ t ∈ Icc (-h) h, ‖(x t (finProdFinEquiv (a, i))).1 - (Cc i + t • P i + (w t a).1)‖ ≤
      h * ε ∧ ‖(x t (finProdFinEquiv (a, i))).2 - (P i + (w t a).2)‖ ≤ ε := by
    intro t ht
    obtain ⟨b1, b2⟩ := hbound t ht (finProdFinEquiv (a, i))
    rw [hgc t] at b1 b2
    have hA : Cst * (A * h) ≤ ε := hn1
    constructor
    · refine b1.trans ?_
      have : t ^ 2 ≤ h * h := by
        rw [← sq_abs]; nlinarith [abs_nonneg t, abs_le.2 ⟨ht.1, ht.2⟩]
      calc Cst * t ^ 2 * A ≤ Cst * (h * h) * A := by gcongr
        _ = h * (Cst * (A * h)) := by ring
        _ ≤ h * ε := mul_le_mul_of_nonneg_left hA hh.le
    · refine b2.trans ?_
      have habs : |t| ≤ h := abs_le.2 ⟨ht.1, ht.2⟩
      calc Cst * |t| * A ≤ Cst * h * A := by gcongr
        _ = Cst * (A * h) := by ring
        _ ≤ ε := hA
  obtain ⟨hCi, hPi⟩ := hCP i
  have hεP : radIn j δ.ρP + ε + ε ≤ radOut j δ.ρP := by
    rw [radOut_eq, hεdef]
    have : δ.ρP / (4 * ((j : ℝ) + 2)) + δ.ρP / (4 * ((j : ℝ) + 2)) =
        δ.ρP / (2 * ((j : ℝ) + 2)) := by field_simp; ring
    linarith
  have hposC : ∀ Yb : ℝ, Yb ≤ h * (V + ε) →
      radIn j δ.ρC + h * radIn j δ.ρP + Yb + h * ε ≤ radOut j δ.ρC := by
    intro Yb hYb
    rw [radOut_eq]
    have hrP : radIn j δ.ρP ≤ δ.ρP := by
      unfold radIn
      have h0 : (0 : ℝ) ≤ 1 / ((j : ℝ) + 2) * δ.ρP := by positivity
      have e : (1 - 1 / ((j : ℝ) + 2)) * δ.ρP = δ.ρP - 1 / ((j : ℝ) + 2) * δ.ρP := by ring
      rw [e]; linarith
    have e1 := mul_le_mul_of_nonneg_left hrP hh.le
    have : h * radIn j δ.ρP + Yb + h * ε ≤ h * (δ.ρP + V + 2 * ε) := by
      have e2 : h * (δ.ρP + V + 2 * ε) = h * δ.ρP + h * (V + ε) + h * ε := by ring
      rw [e2]; linarith
    linarith
  have hU1 : tripleU s (meanZeroLift (Y i)) a ∈ triUSet δ s := mem_iUnion.2 ⟨a, Y i, hY i, rfl⟩
  have hU2 : tripleU s (velRevL (meanZeroLift (Y i))) a ∈ triUSet δ s := by
    rw [← meanZeroLift_phaseRev]
    exact mem_iUnion.2 ⟨a, phaseRev (Y i), phaseRev_mem_tsupport hχrev (hY i), rfl⟩
  have hym : ‖(w (-h) a).1‖ ≤ h * (V + ε) := by rw [mul_add]; linarith
  have hyp : ‖(w h a).1‖ ≤ h * (V + ε) := by rw [mul_add]; linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- position at `-h`
    obtain ⟨e1, e2⟩ := hep (-h) hmI
    obtain ⟨b, -⟩ := member_bound (u₀ := 0) (ε := ‖(w (-h) a).2‖) (abs_neg h ▸ abs_of_pos hh)
      e1 e2 hCi hPi hym (by rw [sub_zero])
    rw [mem_closedBall, dist_zero_right]
    exact b.trans (hposC _ le_rfl)
  · -- velocity at `-h`
    obtain ⟨e1, e2⟩ := hep (-h) hmI
    obtain ⟨-, b⟩ := member_bound (u₀ := tripleU s (meanZeroLift (Y i)) a) (ε := ε)
      (abs_neg h ▸ abs_of_pos hh) e1 e2 hCi hPi le_rfl (hv1.trans hve)
    exact mem_cthickening_of_dist_le _ _ _ _ hU1 (by rw [dist_eq_norm]; linarith)
  · -- position at `+h`, after `S = -id`
    obtain ⟨e1, e2⟩ := hep h hpI
    obtain ⟨b, -⟩ := member_bound (u₀ := 0) (ε := ‖(w h a).2‖) (abs_of_pos hh) e1 e2 hCi hPi hyp
      (by rw [sub_zero])
    simp only [srcS_one]
    rw [mem_closedBall, dist_zero_right, norm_neg]
    exact b.trans (hposC _ le_rfl)
  · -- velocity at `+h`, after `S = -id`
    obtain ⟨e1, e2⟩ := hep h hpI
    have hv2' : ‖(w h a).2 - -tripleU s (velRevL (meanZeroLift (Y i))) a‖ ≤ ε := by
      rw [sub_neg_eq_add, ← norm_neg, neg_add, ← sub_eq_add_neg]
      exact hv2.trans hve
    obtain ⟨-, b⟩ := member_bound (u₀ := -tripleU s (velRevL (meanZeroLift (Y i))) a) (ε := ε)
      (abs_of_pos hh) e1 e2 hCi hPi le_rfl hv2'
    simp only [srcS_one]
    refine mem_cthickening_of_dist_le _ _ _ _ hU2 ?_
    rw [dist_eq_norm]
    have : ‖-(x h (finProdFinEquiv (a, i))).2 - tripleU s (velRevL (meanZeroLift (Y i))) a‖ =
        ‖(x h (finProdFinEquiv (a, i))).2 - -tripleU s (velRevL (meanZeroLift (Y i))) a‖ := by
      rw [← norm_neg]; congr 1; abel
    rw [this]
    linarith

end KineticRiesz.Impl.LaneC.FailIII
