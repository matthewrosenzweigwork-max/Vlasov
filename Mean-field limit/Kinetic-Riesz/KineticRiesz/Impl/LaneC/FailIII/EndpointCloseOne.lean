module

public import KineticRiesz.Impl.LaneC.FailIII.EndpointOne
public import KineticRiesz.Impl.LaneC.FailIII.EndpointClose

/-!
# th:failure (iii), node Fiii5 (part 5c (β), triples): closeness of the endpoint to `(C, P + U)`

Source l.6346-6352 for `d = 1` ("the endpoint phases are `(C_i + O(h), P_i + u_{a_i} + o(1))`
uniformly, by eq:tails and eq:motion"), with the SEALED `lem_perturb` triple clause and the triple tails
(`tails_scaled`); same proof as `endpoint_triple` (Fiii4 part 4d), with the level balls replaced by the
closeness conclusion of `close_of_motion` (as in `endpoint_close_pair`).

`endpoint_close_triple` (deterministic, `d = 1`, `0 < s < 1`, carrier `3 * n`, with the two d = 1
guards of the I3-Dk v2 prefix): for every `ε > 0` and bound `RP` on the boosts, eventually in `n`, for
every allowed configuration with `‖P i‖ ≤ RP` and central phases in `tsupport χ`, member `a` of group
`i` of the exact motion is at `-h` within `ε` of `(C i, P i + tripleU s (meanZeroLift (Y i)) a)` and at
`+h` within `ε` of `(C i, P i - tripleU s (velRevL (meanZeroLift (Y i))) a)`.

Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneD.FailTriple

/-- Fiii5 5c (β), triples: the endpoint phases are uniformly close to `(C i, P i ± U)`. -/
theorem endpoint_close_triple {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {δ : FailData 1}
    (hδ : IsFailData 1 s δ) (hReg : IsFailData1Reg 1 s δ) (hDisp : IsFailData1Disp s δ)
    {lam : ℝ} (hlam : 0 < lam) (RP : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (Cc P : Fin n → Pos 1) (Y : Fin n → Config 1 2),
      IsAllowedCenters 1 s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (3) n Cc P →
      (∀ i, ‖P i‖ ≤ RP) →
      (∀ i, Y i ∈ tsupport δ.χ) →
      ∀ (i : Fin n) (a : Fin 3),
        (‖(exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n))
            (-stepH δ.H (3 * n))
            (grpConfig (m := 3) Cc P (fun i => groupOrbitOf s (lam / (3 * n : ℕ))
              (tripleInt s lam (3 * n) (Y i))) 0) (finProdFinEquiv (a, i))).1 - Cc i‖ ≤ ε ∧
          ‖(exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n))
            (-stepH δ.H (3 * n))
            (grpConfig (m := 3) Cc P (fun i => groupOrbitOf s (lam / (3 * n : ℕ))
              (tripleInt s lam (3 * n) (Y i))) 0) (finProdFinEquiv (a, i))).2 -
              (P i + tripleU s (meanZeroLift (Y i)) a)‖ ≤ ε) ∧
        (‖(exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n))
            (stepH δ.H (3 * n))
            (grpConfig (m := 3) Cc P (fun i => groupOrbitOf s (lam / (3 * n : ℕ))
              (tripleInt s lam (3 * n) (Y i))) 0) (finProdFinEquiv (a, i))).1 - Cc i‖ ≤ ε ∧
          ‖(exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n))
            (stepH δ.H (3 * n))
            (grpConfig (m := 3) Cc P (fun i => groupOrbitOf s (lam / (3 * n : ℕ))
              (tripleInt s lam (3 * n) (Y i))) 0) (finProdFinEquiv (a, i))).2 -
              (P i - tripleU s (velRevL (meanZeroLift (Y i))) a)‖ ≤ ε) := by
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
  set ε₁ : ℝ := ε / 2 with hε₁def
  have hε₁ : 0 < ε₁ := by positivity
  set RP' : ℝ := max RP 0 with hRP'def
  have hRP' : 0 ≤ RP' := le_max_right _ _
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
      Cst * (accelA 1 s δ.D (3 * n) * stepH δ.H (3 * n)) ≤ ε₁ := by
    have h0 : Tendsto (fun n : ℕ => Cst * (accelA 1 s δ.D (3 * n) *
        stepH δ.H (3 * n))) atTop (𝓝 0) := by
      simpa using hrate.const_mul Cst
    exact h0.eventually (ge_mem_nhds hε₁)
  have hsmall2 : ∀ᶠ n : ℕ in atTop,
      stepH δ.H (3 * n) * (RP' + V + 2 * ε₁) ≤ ε := by
    have h0 : Tendsto (fun n : ℕ => stepH δ.H (3 * n) * (RP' + V + 2 * ε₁)) atTop
        (𝓝 0) := by
      simpa using (hstep.comp hgN).mul_const (RP' + V + 2 * ε₁)
    exact h0.eventually (ge_mem_nhds hε)
  have hsmall3 : ∀ᶠ n : ℕ in atTop, Rb ≤ ε₁ * (stepH δ.H (3 * n) /
      (lam / ((3 * n : ℕ) : ℝ)) ^ (1 / s)) :=
    (hq.const_mul_atTop hε₁).eventually (eventually_ge_atTop Rb)
  have hsmall4 : ∀ᶠ n : ℕ in atTop, Kc * (1 + stepH δ.H (3 * n) /
      (lam / ((3 * n : ℕ) : ℝ)) ^ (1 / s)) ^ (-s) / s ≤ ε₁ := by
    have h1 : Tendsto (fun x : ℝ => Kc * (1 + x) ^ (-s) / s) atTop (𝓝 0) := by
      have h2 : Tendsto (fun x : ℝ => (1 + x) ^ (-s)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hs).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
      simpa using (h2.const_mul Kc).div_const s
    exact (h1.comp hq).eventually (ge_mem_nhds hε₁)
  filter_upwards [hsmall1, hsmall2, hsmall3, hsmall4, eventually_ge_atTop N₀, hgN.eventually_gt_atTop 0]
    with n hn1 hn2 hn3 hn4 hnN hpos
  intro Cc P Y hall' hP hY i a
  set N : ℕ := 3 * n with hNdef
  set h := stepH δ.H N with hhdef
  have hh : 0 < h := Real.rpow_pos_of_pos (by exact_mod_cast hpos) _
  have hNpos : 0 < N := hpos
  have hcpl : 0 < lam / (N : ℝ) := div_pos hlam (by exact_mod_cast hNpos)
  set ℓ : ℝ := (lam / (N : ℝ)) ^ (1 / s) with hℓdef
  have hℓ : 0 < ℓ := Real.rpow_pos_of_pos hcpl _
  set A := accelA 1 s δ.D N
  have hA0 : 0 ≤ A := Impl.LaneG.Perturb.accelA_nonneg _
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
  obtain ⟨hv1, hv2, hp1, hp2⟩ := tails_scaled (V := V) hs hcpl hc₀ (X := meanZeroLift (Y i))
    (hU (Y i) (hY i)) (hV (Y i) (hY i)) (hw i).1 (hw i).2 hh.le a
  have hq' : h / ℓ = stepH δ.H (3 * n) / (lam / ((3 * n : ℕ) : ℝ)) ^ (1 / s) := rfl
  rw [← hℓdef, ← hKcdef] at hv1 hv2
  rw [← hℓdef] at hp1 hp2
  have hve : Kc * (1 + h / ℓ) ^ (-s) / s ≤ ε₁ := hn4
  have hℓR : ℓ * ‖(meanZeroLift (Y i) a).1‖ ≤ h * ε₁ := by
    have h3 : Rb ≤ ε₁ * (h / ℓ) := hn3
    have h5 : ℓ * Rb ≤ h * ε₁ := by
      have := mul_le_mul_of_nonneg_left h3 hℓ.le
      rwa [show ℓ * (ε₁ * (h / ℓ)) = h * ε₁ by field_simp] at this
    exact (mul_le_mul_of_nonneg_left (hRb' _ (hY i) a) hℓ.le).trans h5
  have hgc : ∀ t, grpConfig (m := 3) Cc P (fun i => groupOrbitOf s (lam / (N : ℕ)) (tripleInt s lam N (Y i))) t
      (finProdFinEquiv (a, i)) = (Cc i + t • P i + (w t a).1, P i + (w t a).2) := by
    intro t; simp [grpConfig, hwdef]; exact ⟨rfl, rfl⟩
  have hep : ∀ t ∈ Icc (-h) h, ‖(x t (finProdFinEquiv (a, i))).1 - (Cc i + t • P i + (w t a).1)‖ ≤
      h * ε₁ ∧ ‖(x t (finProdFinEquiv (a, i))).2 - (P i + (w t a).2)‖ ≤ ε₁ := by
    intro t ht
    obtain ⟨b1, b2⟩ := hbound t ht (finProdFinEquiv (a, i))
    rw [hgc t] at b1 b2
    have hA : Cst * (A * h) ≤ ε₁ := hn1
    constructor
    · refine b1.trans ?_
      have : t ^ 2 ≤ h * h := by
        rw [← sq_abs]; nlinarith [abs_nonneg t, abs_le.2 ⟨ht.1, ht.2⟩]
      calc Cst * t ^ 2 * A ≤ Cst * (h * h) * A := by gcongr
        _ = h * (Cst * (A * h)) := by ring
        _ ≤ h * ε₁ := mul_le_mul_of_nonneg_left hA hh.le
    · refine b2.trans ?_
      have habs : |t| ≤ h := abs_le.2 ⟨ht.1, ht.2⟩
      calc Cst * |t| * A ≤ Cst * h * A := by gcongr
        _ = Cst * (A * h) := by ring
        _ ≤ ε₁ := hA
  have hPi : ‖P i‖ ≤ RP' := (hP i).trans (le_max_left _ _)
  have hym : ‖(w (-h) a).1‖ ≤ h * (V + ε₁) := by rw [mul_add]; linarith
  have hyp : ‖(w h a).1‖ ≤ h * (V + ε₁) := by rw [mul_add]; linarith
  have hfin : h * ε₁ + h * RP' + h * (V + ε₁) ≤ ε := by
    have e : h * (RP' + V + 2 * ε₁) = h * ε₁ + h * RP' + h * (V + ε₁) := by ring
    have : h * (RP' + V + 2 * ε₁) ≤ ε := hn2
    linarith
  have hεε : ε₁ + ε₁ = ε := by rw [hε₁def]; ring
  refine ⟨?_, ?_⟩
  · obtain ⟨e1, e2⟩ := hep (-h) hmI
    obtain ⟨b1, b2⟩ := close_of_motion (u₀ := tripleU s (meanZeroLift (Y i)) a)
      (by rw [abs_neg, abs_of_pos hh]) e1 e2 hPi hym (hv1.trans hve)
    exact ⟨b1.trans hfin, hεε ▸ b2⟩
  · obtain ⟨e1, e2⟩ := hep h hpI
    have hv2' : ‖(w h a).2 - -tripleU s (velRevL (meanZeroLift (Y i))) a‖ ≤ ε₁ := by
      rw [sub_neg_eq_add, ← norm_neg, neg_add, ← sub_eq_add_neg]
      exact hv2.trans hve
    obtain ⟨b1, b2⟩ := close_of_motion (u₀ := -tripleU s (velRevL (meanZeroLift (Y i))) a)
      (by rw [abs_of_pos hh]) e1 e2 hPi hyp hv2'
    refine ⟨b1.trans hfin, ?_⟩
    rw [sub_eq_add_neg (P i)]
    exact hεε ▸ b2

end KineticRiesz.Impl.LaneC.FailIII
