module

public import KineticRiesz.Impl.LaneS.B3Inv
public import KineticRiesz.Impl.LaneS.B3Frame
public import KineticRiesz.Impl.LaneD.FivRepDefs
public import KineticRiesz.Impl.LaneD.PairLaw
public import KineticRiesz.LaneG.FailureProb
public import KineticRiesz.LaneG.Sec5Symmetry
public import KineticRiesz.Impl.LaneG.FailEntInternal

/-!
# th:failure (iv), Fiv5 node [B3] (Lane S): part (i), the group data lie in the restricted chart a.e.

Source l.6713-6722 (support facts and chart inversion `(p, n₋, n₊, u₀) ↔ (w, b, c, u₀)`).

* `exists_chartK`: every parameter `κ` with orthonormal `A, B`, `p > 0` and `n_σ ≠ -e` is a chart parameter:
  `κ = chartK σ e b u₀ c (p n_σ)` with `c ⊥ e` a unit vector (`c = H_{n_σ} ω`, `ω = -σ sin θ A + cos θ B`);
* `b3_data`: the compact data (`kSet` of the supports, the cap bounds) hold for a.e. pair parameter;
* `ae_phase`: a.e., every internal phase is `pairCentral` of a parameter in the compact set `Qc`;
* `b3_part_i`: the a.e. conjunct (i) of [B3], with `K = kSet`, `R = ρC + ρP`, `p₀ = pmin`.
Only compact supports, the cap data (`2ε < 1`) and `IsAllowedCenters` at `s = 0` (`D = 3`) are used.

Author S; reviewer B.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneS.B3

open MeasureTheory Set Filter Metric Topology KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneD.PairInverse
  KineticRiesz.Impl.LaneD.PairMeas KineticRiesz.Impl.LaneD.Fiv5

variable {d : ℕ}

theorem nSig_qParam {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (κ : PairParam d) :
    nSig σ (qParam 0 κ) =
      (σ * Real.cos (pairTheta 0 κ.2.1)) • κ.2.2.1 + Real.sin (pairTheta 0 κ.2.1) • κ.2.2.2.1 := by
  rcases hσ with rfl | rfl
  · simp only [nSig, ite_true, qParam, pairNPlus, one_mul]
  · simp only [nSig, show ((-1 : ℝ) = 1) = False by norm_num, ite_false, qParam, pairNMinus,
      neg_one_mul]

theorem norm_nSig_qParam {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {κ : PairParam d} (hA : ‖κ.2.2.1‖ = 1)
    (hB : ‖κ.2.2.2.1‖ = 1) (hAB : inner ℝ κ.2.2.1 κ.2.2.2.1 = (0 : ℝ)) :
    ‖nSig σ (qParam 0 κ)‖ = 1 := by
  rw [nSig_qParam hσ]
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hCS := Real.cos_sq_add_sin_sq (pairTheta 0 κ.2.1)
  have hAA : inner ℝ κ.2.2.1 κ.2.2.1 = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hA, one_pow]
  have hBB : inner ℝ κ.2.2.2.1 κ.2.2.2.1 = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hB, one_pow]
  have hBA : inner ℝ κ.2.2.2.1 κ.2.2.1 = (0 : ℝ) := by rw [real_inner_comm]; exact hAB
  have h : inner ℝ ((σ * Real.cos (pairTheta 0 κ.2.1)) • κ.2.2.1 + Real.sin (pairTheta 0 κ.2.1) • κ.2.2.2.1)
      ((σ * Real.cos (pairTheta 0 κ.2.1)) • κ.2.2.1 + Real.sin (pairTheta 0 κ.2.1) • κ.2.2.2.1) =
      (1 : ℝ) := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hAA, hBB, hAB, hBA,
      RCLike.conj_to_real]
    linear_combination Real.cos (pairTheta 0 κ.2.1) ^ 2 * hσ2 + hCS
  rw [real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [one_pow]; exact h)

/-- **Chart inversion**: an orthonormal pair parameter is a chart parameter. -/
theorem exists_chartK {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {e : Pos d} (he : ‖e‖ = 1) {κ : PairParam d}
    (hp : 0 < κ.1) (hA : ‖κ.2.2.1‖ = 1) (hB : ‖κ.2.2.2.1‖ = 1)
    (hAB : inner ℝ κ.2.2.1 κ.2.2.2.1 = (0 : ℝ)) (hne : nSig σ (qParam 0 κ) + e ≠ 0) :
    ∃ c : Pos d, ‖c‖ = 1 ∧ inner ℝ c e = (0 : ℝ) ∧
      κ = chartK σ e κ.2.1 κ.2.2.2.2 c (κ.1 • nSig σ (qParam 0 κ)) := by
  have hn1 := norm_nSig_qParam hσ hA hB hAB
  rw [nSig_qParam hσ] at hne hn1 ⊢
  obtain ⟨p, b, A, B, u⟩ := κ
  simp only at hp hA hB hAB hne hn1 ⊢
  set C := Real.cos (pairTheta 0 b) with hC
  set S := Real.sin (pairTheta 0 b) with hS
  set n := (σ * C) • A + S • B with hn
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hCS : C ^ 2 + S ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hAA : inner ℝ A A = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hA, one_pow]
  have hBB : inner ℝ B B = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hB, one_pow]
  have hBA : inner ℝ B A = (0 : ℝ) := by rw [real_inner_comm]; exact hAB
  set ω := (-(σ * S)) • A + C • B with hω
  have hω1 : ‖ω‖ = 1 := by
    have h : inner ℝ ω ω = (1 : ℝ) := by
      rw [hω]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hAA, hBB, hAB,
        hBA, RCLike.conj_to_real]
      linear_combination S ^ 2 * hσ2 + hCS
    rw [real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [one_pow]; exact h)
  have hωn : inner ℝ ω n = (0 : ℝ) := by
    rw [hω, hn]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hAA, hBB, hAB,
      hBA, RCLike.conj_to_real]
    linear_combination (-(S * C)) * hσ2
  refine ⟨hhFrame e n ω, by rw [norm_hhFrame, hω1], ?_, ?_⟩
  · rw [inner_hhFrame_left, hhFrame_e he hn1 hne, inner_neg_right, hωn, neg_zero]
  · have hw1 : ‖p • n‖ = p := by rw [norm_smul, hn1, mul_one, Real.norm_of_nonneg hp.le]
    have hw2 : ‖p • n‖⁻¹ • (p • n) = n := by
      rw [hw1, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
    unfold chartK
    rw [hw2, hw1, hhFrame_hhFrame]
    try simp only [← hC, ← hS]
    have h1 : σ • (C • n - S • ω) = (σ ^ 2 * (C ^ 2 + S ^ 2)) • A := by rw [hn, hω]; module
    have h2 : S • n + C • ω = (C ^ 2 + S ^ 2) • B := by rw [hn, hω]; module
    rw [h1, h2, hσ2, hCS, one_mul, one_smul, one_smul]

theorem capRef_one (hd : 2 ≤ d) : capRef d 1 = EuclideanSpace.single (⟨0, by omega⟩ : Fin d) 1 := by
  unfold capRef; rw [dif_pos hd, if_pos rfl]

theorem capRef_neg_one (hd : 2 ≤ d) :
    capRef d (-1) = EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1 := by
  unfold capRef; rw [dif_pos hd, if_neg (by norm_num)]

theorem norm_capRef' (hd : 2 ≤ d) (σ : ℝ) : ‖capRef d σ‖ = 1 := by
  unfold capRef; rw [dif_pos hd]; split_ifs <;> simp

/-- The compact data of [B3]. -/
theorem b3_data (hd : 2 ≤ d) {δ : FailData d} (hδ : IsFailData d 0 δ) :
    ∃ ε a b pmin : ℝ, 0 < a ∧ 0 < pmin ∧ 2 * ε < 1 ∧ IsCompact (tsupport δ.π) ∧
      tsupport δ.π ⊆ Ioi 0 ∧ IsCompact (tsupport δ.ϑ) ∧ (∀ r ∈ tsupport δ.π, pmin ≤ r) ∧
      ∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), q ∈ qParam 0 '' kSet d (tsupport δ.π) (tsupport δ.ϑ) a b ∧
        ‖q.2.1 - capRef d (-1)‖ ≤ ε ∧ ‖q.2.2.1 - capRef d 1‖ ≤ ε := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := hδ
  obtain ⟨hπs, -, -, hπc, hπI, hϑs, -, -, hϑc, ε, hcapd⟩ := hpair hd
  obtain ⟨-, -, hε₂, hgs, -, hgU, -, -, hcap⟩ := hcapd
  have hKp := hπc.isCompact
  have hKu := hϑc.isCompact
  have hπK : ∀ x, δ.π x ≠ 0 → x ∈ tsupport δ.π := fun x hx => subset_tsupport _ hx
  have hϑK : ∀ x, δ.ϑ x ≠ 0 → x ∈ tsupport δ.ϑ := fun x hx => subset_tsupport _ hx
  obtain ⟨a, b, ha, hab⟩ := KineticRiesz.Impl.LaneD.PairCompact.exists_Icc_zero hε₂
  obtain ⟨pmin, pmax, U, hpmin, hbox, -⟩ := exists_box hKp hπI hKu
  have hgm : Measurable δ.g := hgs.continuous.measurable
  have hae := KineticRiesz.Impl.LaneD.PairI1M0.ae_mem_Q0 (d := d) hπs.continuous.measurable
    hϑs.continuous.measurable hπI hπK hϑK hgm hε₂
    (fun a' b' ha' hb' hga hgb => hcap a' b' ha' hb' (hgU _ hga) (hgU _ hgb)) hab
  have h2 : ∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), ‖q.2.1‖ = 1 ∧ δ.g q.2.1 ≠ 0 := by
    unfold pairParamLaw
    exact Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (KineticRiesz.Impl.LaneD.PairLaw.ae_capLawm hgm))
  have h3 : ∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g),
      ‖(srcS d).symm q.2.2.1‖ = 1 ∧ δ.g ((srcS d).symm q.2.2.1) ≠ 0 := by
    unfold pairParamLaw
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (KineticRiesz.Impl.LaneD.PairLaw.ae_capLawm_srcS hgm)))
  refine ⟨ε, a, b, pmin, ha, hpmin, hε₂, hKp, hπI, hKu, fun r hr => (hbox hr).1, ?_⟩
  filter_upwards [hae, h2, h3] with q hq hq2 hq3
  refine ⟨hq, ?_, ?_⟩
  · rw [capRef_neg_one hd]
    have := hgU _ hq2.2
    rw [mem_ball, dist_eq_norm] at this
    exact this.le
  · rw [capRef_one hd, ← srcS_single_last hd]
    have := hgU _ hq3.2
    rw [mem_ball, dist_eq_norm] at this
    have hS : q.2.2.1 = srcS d ((srcS d).symm q.2.2.1) := ((srcS d).apply_symm_apply _).symm
    rw [hS, ← map_sub, LinearIsometryEquiv.norm_map]
    exact this.le

theorem continuous_castCfg' {a b : ℕ} (h : a = b) : Continuous (castCfg (d := d) h) := by
  unfold castCfg
  exact continuous_pi fun i => continuous_apply _

/-- The compact parameter set of [B3] with the cap bounds. -/
def qcSet (d : ℕ) (Kp Ku : Set ℝ) (a b ε : ℝ) : Set (ℝ × Pos d × Pos d × ℝ) :=
  qParam 0 '' kSet d Kp Ku a b ∩ {q | ‖q.2.1 - capRef d (-1)‖ ≤ ε ∧ ‖q.2.2.1 - capRef d 1‖ ≤ ε}

/-- A.e., every internal phase is `pairCentral` of a parameter in `qcSet`. -/
theorem ae_phase (hd : 2 ≤ d) {δ : FailData d} (hδ : IsFailData d 0 δ) {lam : ℝ} (hlam : 0 < lam)
    {n : ℕ} (hn : 1 ≤ n) (j : ℕ) {ε a b : ℝ} (ha : 0 < a) (hKp : IsCompact (tsupport δ.π))
    (hKp0 : tsupport δ.π ⊆ Ioi 0) (hKu : IsCompact (tsupport δ.ϑ))
    (hae : ∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), q ∈ qcSet d (tsupport δ.π) (tsupport δ.ϑ) a b ε) :
    ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ 0 lam (grpSize d * n))),
      ∀ i, ∃ q ∈ qcSet d (tsupport δ.π) (tsupport δ.ϑ) a b ε,
        (ω i).2 = castCfg (by simp [grpSize, hd]) (pairCentral 0 lam (grpSize d * n) q) := by
  have hN : 1 ≤ grpSize d * n := by
    have : grpSize d = 2 := by simp [grpSize, hd]
    rw [this]; omega
  have hcp := isProbabilityMeasure_cpLaw hδ j
  have hint := isProbabilityMeasure_internalLaw (Or.inr ⟨rfl, hd⟩) hδ lam (grpSize d * n)
  set h2 : 2 = grpSize d := by simp [grpSize, hd]
  set F : ℝ × Pos d × Pos d × ℝ → Config d (grpSize d) :=
    fun q => castCfg h2 (pairCentral 0 lam (grpSize d * n) q) with hF
  set Qc := qcSet d (tsupport δ.π) (tsupport δ.ϑ) a b ε with hQc
  have hQcK : IsCompact Qc := by
    have hcl : IsClosed {q : ℝ × Pos d × Pos d × ℝ |
        ‖q.2.1 - capRef d (-1)‖ ≤ ε ∧ ‖q.2.2.1 - capRef d 1‖ ≤ ε} := by
      have : {q : ℝ × Pos d × Pos d × ℝ | ‖q.2.1 - capRef d (-1)‖ ≤ ε ∧ ‖q.2.2.1 - capRef d 1‖ ≤ ε} =
          {q : ℝ × Pos d × Pos d × ℝ | ‖q.2.1 - capRef d (-1)‖ ≤ ε} ∩
            {q : ℝ × Pos d × Pos d × ℝ | ‖q.2.2.1 - capRef d 1‖ ≤ ε} := rfl
      rw [this]
      exact (isClosed_le (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const)
    rw [hQc, qcSet]
    exact (isCompact_qSet hKp hKu ha).inter_right hcl
  have hFc : ContinuousOn F Qc :=
    (continuous_castCfg' h2).comp_continuousOn
      ((continuousOn_pairCentral hlam hN hKp hKp0 hKu ha).mono inter_subset_left)
  have hImg : MeasurableSet (F '' Qc) := (hQcK.image_of_continuousOn hFc).isClosed.measurableSet
  have hFm : AEMeasurable F (pairParamLaw δ.π δ.ϑ δ.g) :=
    (measurable_castCfg h2).comp_aemeasurable
      (KineticRiesz.Impl.LaneD.PairI1M0.i1m_zero δ hd hδ hlam _ hN)
  have hint_ae : ∀ᵐ X ∂(internalLaw δ 0 lam (grpSize d * n)), X ∈ F '' Qc := by
    have hI : internalLaw δ 0 lam (grpSize d * n) = (pairParamLaw δ.π δ.ϑ δ.g).map F := by
      simp only [internalLaw, dif_pos hd, hF]
    rw [hI]
    refine (ae_map_iff hFm hImg).2 ?_
    filter_upwards [hae] with q hq
    exact ⟨q, hq, rfl⟩
  have hprod : ∀ᵐ x ∂((cpLaw δ j).prod (internalLaw δ 0 lam (grpSize d * n))), x.2 ∈ F '' Qc :=
    Measure.quasiMeasurePreserving_snd.ae hint_ae
  rw [ae_all_iff]
  intro i
  filter_upwards [Measure.tendsto_eval_ae_ae (i := i) hprod] with ω hω
  obtain ⟨q, hq, hqω⟩ := hω
  exact ⟨q, hq, hqω.symm⟩

/-- **[B3] (i)**: a.e. on the allowed event, the group data lie in the restricted chart of every unobserved `l`
satisfying eq:anglelog for one `w = p n_σ` in the cap with `p ≥ pmin`. -/
theorem b3_part_i (hd : 2 ≤ d) {δ : FailData d} (hδ : IsFailData d 0 δ) {lam : ℝ} (hlam : 0 < lam)
    {k : ℕ} (hk : 2 ≤ k) (j : ℕ) {ε a b pmin : ℝ} (ha : 0 < a) (hε : 2 * ε < 1)
    (hKp : IsCompact (tsupport δ.π)) (hKp0 : tsupport δ.π ⊆ Ioi 0) (hKu : IsCompact (tsupport δ.ϑ))
    (hpmin : ∀ r ∈ tsupport δ.π, pmin ≤ r)
    (hae : ∀ᵐ q ∂(pairParamLaw δ.π δ.ϑ δ.g), q ∈ qcSet d (tsupport δ.π) (tsupport δ.ϑ) a b ε)
    (δa : ℝ) {n : ℕ} (hkn : k ≤ n) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ 0 lam (grpSize d * n))),
      IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
          (fun i => (ω i).1.1) (fun i => (ω i).1.2) →
        ∃ w : Pos d, ‖‖w‖⁻¹ • w - capRef d σ‖ ≤ 1 / 2 ∧ pmin ≤ ‖w‖ ∧
          ∀ l : Fin n, k - 1 ≤ l.val → δa < ‖(ω ⟨0, by omega⟩).1.1 - (ω l).1.1‖ →
            δa < |inner ℝ ((ω ⟨0, by omega⟩).1.1 - (ω l).1.1) w| →
              ω ∈ goodSet lam hd hk l σ (kSet d (tsupport δ.π) (tsupport δ.ϑ) a b) (δ.ρC + δ.ρP) δa := by
  filter_upwards [ae_phase hd hδ hlam (by omega : 1 ≤ n) j ha hKp hKp0 hKu hae] with ω hω hall
  choose q hqc hωq using hω
  have hqQ : ∀ i, ∃ κ ∈ kSet d (tsupport δ.π) (tsupport δ.ϑ) a b, qParam 0 κ = q i :=
    fun i => (hqc i).1
  choose κ hκK hκq using hqQ
  have he := norm_capRef' hd σ
  set i0 : Fin n := ⟨0, by omega⟩ with hi0
  obtain ⟨hp0, -, hA0, hB0, -, hAB0⟩ := mem_kSet.1 (hκK i0)
  have hp : 0 < (κ i0).1 := hKp0 hp0
  have hq1 : (q i0).1 = (κ i0).1 := by rw [← hκq i0]; rfl
  have hnσ : ‖nSig σ (q i0)‖ = 1 := by rw [← hκq i0]; exact norm_nSig_qParam hσ hA0 hB0 hAB0
  have hcap : ‖nSig σ (q i0) - capRef d σ‖ ≤ ε := by
    rcases hσ with rfl | rfl
    · show ‖(if (1 : ℝ) = 1 then (q i0).2.2.1 else (q i0).2.1) - capRef d 1‖ ≤ ε
      rw [if_pos rfl]; exact (hqc i0).2.2
    · show ‖(if (-1 : ℝ) = 1 then (q i0).2.2.1 else (q i0).2.1) - capRef d (-1)‖ ≤ ε
      rw [if_neg (by norm_num)]; exact (hqc i0).2.1
  have hcap2 : ‖nSig σ (q i0) - capRef d σ‖ ≤ 1 / 2 := by linarith
  have hp' : 0 < (q i0).1 := hq1 ▸ hp
  have hwdir : ‖wOf σ (q i0)‖⁻¹ • wOf σ (q i0) = nSig σ (q i0) := dir_wOf hp' hnσ
  have hwn : ‖wOf σ (q i0)‖ = (q i0).1 := norm_wOf hp' hnσ
  refine ⟨wOf σ (q i0), by rw [hwdir]; exact hcap2, by rw [hwn, hq1]; exact hpmin _ hp0, ?_⟩
  intro l hl hδ1 hδ2
  have hne : nSig σ (qParam 0 (κ i0)) + capRef d σ ≠ 0 := by
    rw [hκq]; exact add_ne_zero_of_cap he hcap2
  obtain ⟨c, hc1, hce, hκ0⟩ := exists_chartK hσ he hp hA0 hB0 hAB0 hne
  have hw' : wOf σ (q i0) = (κ i0).1 • nSig σ (qParam 0 (κ i0)) := by
    rw [hκq i0, ← hq1]; rfl
  have hK : chartK σ (capRef d σ) (κ i0).2.1 (κ i0).2.2.2.2 c (wOf σ (q i0)) = κ i0 := by
    rw [hw']; exact hκ0.symm
  set ρ : Fin n → Pos d × Pos d × PairParam d := fun i => ((ω i).1.1, (ω i).1.2, κ i) with hρ
  set pr : ℝ × ℝ × Pos d := ((κ i0).2.1, (κ i0).2.2.2.2, c) with hpr
  set z : Fiv5In d k :=
    ((fun m : Fin (k - 1) => (ω ⟨m.val, by omega⟩).1), wOf σ (q i0), (ω l).1.1) with hz
  have hC : ∀ i, chartC l ρ z i = (ω i).1.1 := by
    intro i; unfold chartC
    split_ifs with h1 h2
    · rfl
    · subst h2; rfl
    · rfl
  have hP : ∀ i, chartP ρ z i = (ω i).1.2 := by
    intro i; unfold chartP
    split_ifs <;> rfl
  have hK' : chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1 = κ i0 := hK
  refine ⟨ρ, pr, z, ?_, ?_⟩
  · obtain ⟨hρC, hρP, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hDH⟩ := hδ
    obtain ⟨hD3, -⟩ := hDH rfl
    have hg2 : grpSize d = 2 := by simp [grpSize, hd]
    refine ⟨fun i => ⟨?_, ?_⟩, fun i i' hii' => ?_, fun i _ => hκK i, hc1, hce, ?_, ?_, hδ1, hδ2⟩
    · have h : ‖(ω i).1.1‖ ≤ δ.ρC := (hall.1 i).1
      rw [hC]; linarith
    · have h : ‖(ω i).1.2‖ ≤ δ.ρP := (hall.1 i).2
      rw [hP]; linarith
    · have h : 8 * sepB δ.D (grpSize d * n) < ‖(ω i).1.1 - (ω i').1.1‖ := hall.2.1 i i' hii'
      have h2n : grpSize d * n = 2 * n := by rw [hg2]
      rw [hD3, h2n] at h
      rw [hC, hC]; exact h
    · show ‖‖wOf σ (q i0)‖⁻¹ • wOf σ (q i0) - capRef d σ‖ ≤ 1 / 2
      rw [hwdir]; exact hcap2
    · rw [hK']; exact hκK i0
  · funext i
    simp only [chartOmega]
    refine Prod.ext ?_ ?_
    · rw [hC, hP]
    · split_ifs with h0
      · have : i = i0 := Fin.ext h0
        subst this
        rw [hK', hκq i0]; exact hωq _
      · rw [hωq i, ← hκq i]

end KineticRiesz.Impl.LaneS.B3
