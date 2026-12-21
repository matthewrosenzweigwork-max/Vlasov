module
public import KineticRiesz.Pro.CovPlaneMixDensity
public import KineticRiesz.Impl.LaneC.FailIII.Lift

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.CovPlane
open KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneD.PairCentralSpec
open KineticRiesz.Impl.LaneD.PairCompact KineticRiesz.Impl.LaneD.PairLaw
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal NNReal
variable {d : ℕ}
variable (S : Pos d ≃ₗᵢ[ℝ] Pos d)

theorem pairCentral_compact_iso (s : ℝ) (δ : FailData d) (hs : 0 ≤ s)
    (hπs : Continuous δ.π) (hπc : HasCompactSupport δ.π) (hπI : tsupport δ.π ⊆ Ioi 0)
    (hϑs : Continuous δ.ϑ) (hϑc : HasCompactSupport δ.ϑ)
    {ε₀ : ℝ} {U : Set (Pos d)} {Gr : Set (Pos d ≃ₗᵢ[ℝ] Pos d)}
    (hcapd : IsSec5CapData S δ.g ε₀ U Gr) :
    ∃ K : Set (PairParam d), IsCompact K ∧ (∀ k ∈ K, IsPairParamDomain s k) ∧
      ∀ lam : ℝ, 0 < lam → ∀ N : ℕ, 1 ≤ N →
        ∀ᵐ q ∂(pairParamLawIso S δ.π δ.ϑ δ.g), ∃ k ∈ K, k.1 = q.1 ∧
          pairNMinus s k = q.2.1 ∧ pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
          ∃ w, IsPairOrbit s lam N k w ∧ w 0 = pairCentral s lam N q := by
  have hcapd_parts := hcapd
  obtain ⟨-, -, hε₂, hgs, -, hgU, -, -, hcap⟩ := hcapd_parts
  have hg : Continuous δ.g := hgs.continuous
  obtain ⟨a, b, hab, hgood⟩ := exists_Icc_dom hs hε₂
  refine ⟨(tsupport δ.π ×ˢ Icc a b ×ˢ Metric.sphere (0 : Pos d) 1 ×ˢ Metric.sphere (0 : Pos d) 1 ×ˢ
      tsupport δ.ϑ) ∩ {k | inner ℝ k.2.2.1 k.2.2.2.1 = (0 : ℝ)}, ?_, ?_, ?_⟩
  · refine (hπc.prod (isCompact_Icc.prod ((isCompact_sphere _ _).prod
      ((isCompact_sphere _ _).prod hϑc)))).inter_right ?_
    exact isClosed_eq ((continuous_fst.comp (continuous_snd.comp continuous_snd)).inner
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
      continuous_const
  · rintro k ⟨⟨h1, h2, h3, h4, -⟩, h5⟩
    rw [mem_sphere_zero_iff_norm] at h3 h4
    exact ⟨hπI h1, (hab _ h2).1, (hab _ h2).2, h3, h4, h5⟩
  · intro lam hlam N hN
    have hq1 : ∀ᵐ q ∂(pairParamLawIso S δ.π δ.ϑ δ.g), q.1 ∈ tsupport δ.π := by
      unfold pairParamLawIso
      exact Measure.quasiMeasurePreserving_fst.ae (ae_mem_tsupport hπs)
    have hq4 : ∀ᵐ q ∂(pairParamLawIso S δ.π δ.ϑ δ.g), q.2.2.2 ∈ tsupport δ.ϑ := by
      unfold pairParamLawIso
      exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_snd.ae (ae_mem_tsupport hϑs)))
    have hq2 : ∀ᵐ q ∂(pairParamLawIso S δ.π δ.ϑ δ.g), ‖q.2.1‖ = 1 ∧ δ.g q.2.1 ≠ 0 := by
      unfold pairParamLawIso
      exact Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_fst.ae (ae_capLawm hg.measurable))
    have hq3 : ∀ᵐ q ∂(pairParamLawIso S δ.π δ.ϑ δ.g),
        ‖S.symm q.2.2.1‖ = 1 ∧ δ.g (S.symm q.2.2.1) ≠ 0 := by
      unfold pairParamLawIso
      exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_fst.ae (ae_capLawm_iso S hg.measurable)))
    filter_upwards [pairCentral_spec_ae_iso S δ hs hlam hπs hπI hcapd N hN, hq1, hq2, hq3, hq4]
      with q hq h1 h2 h3 h4
    obtain ⟨k, hk, hk1, hk2, hk3, hk4, hw⟩ := hq
    obtain ⟨hm, hgm⟩ := h2
    obtain ⟨hn', hgn'⟩ := h3
    have hS : S (S.symm q.2.2.1) = q.2.2.1 := S.apply_symm_apply _
    have hin : |inner ℝ q.2.1 q.2.2.1| ≤ 2 * ε₀ := by
      have := hcap q.2.1 (S.symm q.2.2.1) hm hn' (hgU _ hgm) (hgU _ hgn')
      rwa [hS] at this
    have hcos : |Real.cos (2 * pairTheta s k.2.1)| ≤ 2 * ε₀ := by
      rw [← hk2, ← hk3, inner_pairNMinus_pairNPlus s k hk.2.2.2.1 hk.2.2.2.2.1 hk.2.2.2.2.2,
        abs_neg] at hin
      exact hin
    refine ⟨k, ⟨⟨?_, hgood _ hk.2.1 hk.2.2.1 hcos, ?_, ?_, ?_⟩, hk.2.2.2.2.2⟩, hk1, hk2, hk3, hk4, hw⟩
    · rw [hk1]; exact h1
    · rw [mem_sphere_zero_iff_norm]; exact hk.2.2.2.1
    · rw [mem_sphere_zero_iff_norm]; exact hk.2.2.2.2.1
    · rw [hk4]; exact h4


theorem endpoint_pair_iso (hd : 2 ≤ d) {s : ℝ} (hsr : (0 < s ∧ s < d) ∨ s = 0) {δ : FailData d}
    (hρC : 0 < δ.ρC) (hρP : 0 < δ.ρP) (hC₀ : 0 < δ.C₀) (hR₀ : 2 * δ.ρC < δ.R₀)
    (h4 : s = 0 → 0 < δ.ρ₄ ∧ 0 < δ.r ∧ δ.r + δ.ρ₄ < δ.ρC / 2 ∧ 0 < δ.c₄)
    (hDH : 0 < s → 1 / (d : ℝ) < δ.D ∧ δ.D < δ.H ∧ δ.H < 1 / s)
    (hDH0 : s = 0 → δ.D = 3 ∧ δ.H = 1000) {lam : ℝ} (hlam : 0 < lam) {K : Set (PairParam d)} (hK : IsCompact K)
    (hKdom : ∀ k ∈ K, IsPairParamDomain s k) (j : ℕ) (U : Set (Pos d)) (hU : ∀ u ∈ U, -u ∈ U) :
    ∀ᶠ n : ℕ in atTop, ∀ (Cc P : Fin n → Pos d) (X : Fin n → Config d 2),
      IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ 2 n Cc P →
      (∀ i, ‖Cc i‖ ≤ radIn j δ.ρC ∧ ‖P i‖ ≤ radIn j δ.ρP) →
      (∀ i, ∃ k ∈ K, k.1 • pairNMinus s k ∈ U ∧ k.1 • S (pairNPlus s k) ∈ U ∧
        ∃ w, IsPairOrbit s lam (2 * n) k w ∧ w 0 = X i) →
      ∀ jj : Fin (2 * n),
        (‖(exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)) (-stepH δ.H (2 * n))
            (grpConfig Cc P (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) 0) jj).1‖ ≤
              radOut j δ.ρC ∧
          ∃ u ∈ U, ‖(exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n))
            (-stepH δ.H (2 * n))
            (grpConfig Cc P (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) 0) jj).2 - u‖ ≤
              radOut j δ.ρP) ∧
        (‖S (exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n))
            (stepH δ.H (2 * n))
            (grpConfig Cc P (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) 0) jj).1‖ ≤
              radOut j δ.ρC ∧
          ∃ u ∈ U, ‖S (exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n))
            (stepH δ.H (2 * n))
            (grpConfig Cc P (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) 0) jj).2 - u‖ ≤
              radOut j δ.ρP) := by
  have hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := hsr.imp id (fun h => ⟨h, hd⟩)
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
    (fun h0 => by obtain ⟨a, b, c, e⟩ := h4 h0; exact ⟨a, b, by linarith, e⟩) K hK hKdom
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
  have hw : ∀ i, ∃ k ∈ K, k.1 • pairNMinus s k ∈ U ∧ k.1 • S (pairNPlus s k) ∈ U ∧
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
    have hSn : S (k.1 • pairNPlus s k) = k.1 • S (pairNPlus s k) := map_smul _ _ _
    rcases hmem h with ⟨-, h2⟩ | ⟨-, h2⟩
    · refine ⟨k.1 • S (pairNPlus s k), hUp, ?_⟩
      obtain ⟨-, b⟩ := member_bound (u₀ := k.1 • pairNPlus s k) (ε := ε)
        (abs_of_pos hh) e1 e2 hCi hPi le_rfl (by rw [h2]; exact hTp)
      rw [← hSn, ← map_sub, LinearIsometryEquiv.norm_map]
      linarith
    · refine ⟨-(k.1 • S (pairNPlus s k)), hU _ hUp, ?_⟩
      obtain ⟨-, b⟩ := member_bound (u₀ := -(k.1 • pairNPlus s k)) (ε := ε)
        (abs_of_pos hh) e1 e2 hCi hPi le_rfl
        (by rw [h2, neg_sub_neg, norm_sub_rev]; exact hTp)
      rw [← hSn, ← map_neg, ← map_sub, LinearIsometryEquiv.norm_map]
      linarith



end KineticRiesz.Pro.CovPlane
