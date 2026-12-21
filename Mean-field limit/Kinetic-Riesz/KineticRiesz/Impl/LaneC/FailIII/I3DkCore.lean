module

public import KineticRiesz.Impl.LaneC.FailIII.PairCore
public import KineticRiesz.Impl.LaneC.FailIII.TripleCore
public import KineticRiesz.Impl.LaneC.FailIII.LabelAvg
public import KineticRiesz.Impl.LaneC.FailIII.AvgLemma

/-!
# th:failure (iii), node Fiii5 (5e): the I3-Dk assembly

* `tendsto_ballMass`: the masses of the level-`j` balls of a compactly supported profile tend to its total mass;
* `i3dk_core`: from the per-selection bounds (`pair_per_g`, `triple_per_g`) to the I3-Dk v2 statement: label average
  (`labelAvg_eq`), average over label maps (`avg_bound`), and the choice of constants (`ε₀ = ε₁ = η`, `mm = 1 + η`,
  `Z_j^{-1} ≤ 1 + η` eventually, `(1 - ε)(1 + η)^{2k+1} ≤ 1 - η`).
Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal NNReal

theorem tendsto_ballMass {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {f : Pos d → ℝ} (hf : Integrable f)
    (h0 : ∀ x : Pos d, ρ ≤ ‖x‖ → f x = 0) :
    Tendsto (fun j : ℕ => ∫ x in closedBall (0 : Pos d) (radIn j ρ), f x) atTop (𝓝 (∫ x, f x)) := by
  have hmono : Monotone fun j : ℕ => closedBall (0 : Pos d) (radIn j ρ) := by
    intro i j hij
    apply closedBall_subset_closedBall
    unfold radIn
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    have h1 : (1 : ℝ) / ((j : ℝ) + 2) ≤ 1 / ((i : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    nlinarith
  have hcov : ∀ x : Pos d, ‖x‖ < ρ → x ∈ ⋃ j : ℕ, closedBall (0 : Pos d) (radIn j ρ) := by
    intro x hx
    have h1 : 0 < ρ - ‖x‖ := by linarith
    obtain ⟨j, hj⟩ := exists_nat_gt ((ρ - ‖x‖)⁻¹ * ρ)
    refine mem_iUnion.2 ⟨j, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    unfold radIn
    have h2 : ρ < j * (ρ - ‖x‖) := by
      rwa [inv_mul_lt_iff₀ h1, mul_comm] at hj
    have h3 : ‖x‖ * ((j : ℝ) + 2) ≤ ρ * ((j : ℝ) + 1) := by nlinarith [norm_nonneg x]
    have h4 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have : (1 - 1 / ((j : ℝ) + 2)) * ρ = ρ * ((j : ℝ) + 1) / ((j : ℝ) + 2) := by
      field_simp; ring
    rw [this, le_div_iff₀ h4]
    exact h3
  have h := tendsto_setIntegral_of_monotone (μ := (volume : Measure (Pos d))) (f := f)
    (fun j => measurableSet_closedBall) hmono hf.integrableOn
  have hU : ∫ x in ⋃ j : ℕ, closedBall (0 : Pos d) (radIn j ρ), f x = ∫ x, f x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      by_contra hne
      exact hx (hcov x (by by_contra hge; exact hne (h0 x (not_lt.1 hge))))
  rwa [hU] at h

theorem eventually_Zinv_le {d : ℕ} {δ : FailData d} {s : ℝ} (hδ : IsFailData d s δ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j : ℕ in atTop, ((∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖) *
        (∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹ ≤ 1 + η := by
  obtain ⟨hρC, hρP, hCs, hPs, hCpos, hC0, hPpos, hP0, hC1, hP1, -⟩ := hδ
  have hiC : Integrable fun x : Pos d => δ.rC ‖x‖ :=
    hCs.continuous.integrable_of_hasCompactSupport (hasCompactSupport_rad_norm (d := d) hC0)
  have hiP : Integrable fun x : Pos d => δ.rP ‖x‖ :=
    hPs.continuous.integrable_of_hasCompactSupport (hasCompactSupport_rad_norm (d := d) hP0)
  have h1 := tendsto_ballMass hρC hiC hC0
  have h2 := tendsto_ballMass hρP hiP hP0
  rw [hC1] at h1
  rw [hP1] at h2
  have h3 : Tendsto (fun j : ℕ => ((∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖) *
        (∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹) atTop (𝓝 1) := by
    have := (h1.mul h2).inv₀ (by norm_num)
    simpa using this
  exact (h3.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + η))).mono fun j hj => hj.le

theorem i3dk_core {d : ℕ} {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) (hm0 : 0 < grpSize d)
    (hPG : ∀ {lam : ℝ}, 0 < lam → ∀ {mm : ℝ≥0}, 1 < mm → ∀ (k j : ℕ) {ε₀ ε₁ : ℝ}, 0 < ε₀ → 0 < ε₁ →
      ∀ᶠ n : ℕ in atTop, ∀ g : Fin k → Fin n, Function.Injective g → ∀ B : Set (Config d k),
        MeasurableSet B →
        ENNReal.ofReal (1 - ε₀) *
            ∑ a : Fin k → Fin (grpSize d), ((failMix δ s j lam n).map (pick (secIdx g a))) B ≤
          (ENNReal.ofReal (((∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖) *
              (∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹) ^ k *
            (ENNReal.ofReal (1 + ε₁) ^ k * (mm : ℝ≥0∞))) * (grpSize d : ℝ≥0∞) ^ k *
            prodLaw (failF δ s) k B) :
    ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ hk : k ≤ grpSize d * n,
        ENNReal.ofReal (1 - ε) •
            ((((Finset.univ.filter fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                  Function.Injective fun i : Fin k =>
                    grpIdx (m := grpSize d) (σ (Fin.castLE hk i))).card : ℝ≥0∞)⁻¹) •
              ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                  Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i))),
                (failMix δ s j lam n).map fun Z (i : Fin k) => Z (σ (Fin.castLE hk i))) ≤
          prodLaw (failF δ s) k := by
  intro lam hlam k hk ε hε
  by_cases hε1 : 1 ≤ ε
  · refine Eventually.of_forall fun j => Eventually.of_forall fun n hkn => ?_
    rw [ENNReal.ofReal_of_nonpos (by linarith), zero_smul]
    exact Measure.zero_le _
  push_neg at hε1
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ (1 - ε) * (1 + η) ^ (2 * k + 1) ≤ 1 - η := by
    have hc : Continuous fun η : ℝ => (1 - ε) * (1 + η) ^ (2 * k + 1) + η := by fun_prop
    have h0 : (1 - ε) * (1 + (0 : ℝ)) ^ (2 * k + 1) + 0 < 1 := by simp; linarith
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), (1 - ε) * (1 + η) ^ (2 * k + 1) + η < 1 :=
      ((hc.tendsto 0).eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
    obtain ⟨η, h2, h3⟩ := (h1.and (self_mem_nhdsWithin : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioi (0 : ℝ))).exists
    exact ⟨η, h3, by linarith⟩
  set mm : ℝ≥0 := Real.toNNReal (1 + η) with hmmdef
  have hmm : 1 < mm := by
    have : ((1 : ℝ≥0) : ℝ) < (mm : ℝ) := by
      simp only [hmmdef, NNReal.coe_one, Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ 1 + η)]
      linarith
    exact_mod_cast this
  have hmmE : (mm : ℝ≥0∞) = ENNReal.ofReal (1 + η) := rfl
  filter_upwards [eventually_Zinv_le hδ hη0] with j hj
  filter_upwards [hPG hlam hmm k j hη0 hη0, eventually_ge_atTop k] with n hn hkn
  intro hk'
  rw [labelAvg_eq hk' (failMix δ s j lam n)]
  refine Measure.le_iff.2 fun B hB => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  have hbound := avg_bound hm0 hkn (failMix δ s j lam n) (prodLaw (failF δ s) k) (ENNReal.ofReal (1 - η))
    (ENNReal.ofReal (((∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖) *
              (∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹) ^ k *
            (ENNReal.ofReal (1 + η) ^ k * (mm : ℝ≥0∞)))
    (fun g hg B hB => hn g hg B hB) hB
  have hW : ENNReal.ofReal (((∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖) *
              (∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹) ^ k *
            (ENNReal.ofReal (1 + η) ^ k * (mm : ℝ≥0∞)) ≤ ENNReal.ofReal ((1 + η) ^ (2 * k + 1)) := by
    rw [ENNReal.ofReal_pow (by linarith), hmmE]
    calc _ ≤ ENNReal.ofReal (1 + η) ^ k * (ENNReal.ofReal (1 + η) ^ k * ENNReal.ofReal (1 + η)) := by
          gcongr
      _ = _ := by ring
  have hw0 : 0 < (1 + η) ^ (2 * k + 1) := by positivity
  have hne0 : ENNReal.ofReal ((1 + η) ^ (2 * k + 1)) ≠ 0 := (ENNReal.ofReal_pos.2 hw0).ne'
  have hnet : ENNReal.ofReal ((1 + η) ^ (2 * k + 1)) ≠ ∞ := ENNReal.ofReal_ne_top
  have hc : ENNReal.ofReal (1 - ε) * ENNReal.ofReal ((1 + η) ^ (2 * k + 1)) ≤ ENNReal.ofReal (1 - η) := by
    rw [← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  set A := ((((Finset.univ.filter fun φ : Fin k → Fin (grpSize d * n) =>
          Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (φ i)).card : ℝ≥0∞)⁻¹) •
      ∑ φ ∈ Finset.univ.filter (fun φ : Fin k → Fin (grpSize d * n) =>
          Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (φ i)),
        (failMix δ s j lam n).map (pick φ)) B with hA
  refine (ENNReal.mul_le_mul_iff_right hne0 hnet).1 ?_
  calc ENNReal.ofReal ((1 + η) ^ (2 * k + 1)) * (ENNReal.ofReal (1 - ε) * A)
      = (ENNReal.ofReal (1 - ε) * ENNReal.ofReal ((1 + η) ^ (2 * k + 1))) * A := by ring
    _ ≤ ENNReal.ofReal (1 - η) * A := by gcongr
    _ ≤ _ := hbound.trans (by gcongr)

/-- Fiii5 (5e/5f core): the I3-Dk conclusion under the I3-Dk v2 premises: the pair case `d ≥ 2` and the triple case
`d = 1` are the two per-selection theorems `pair_per_g` and `triple_per_g` fed to `i3dk_core`. -/
theorem i3dk_main (d : ℕ) (s : ℝ) (δ : FailData d) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (hδ : IsFailData d s δ) (hReg : d = 1 → IsFailData1Reg d s δ)
    (hDisp : d = 1 → ∃ c : ℝ, 0 < c ∧ ∀ Y ∈ tsupport δ.χ, ∀ u : ℝ → Config d 3, IsGroupOrbit s 1 u →
      u 0 = meanZeroLift Y → ∀ τ : ℝ, ∀ a b : Fin 3, a ≠ b →
        c * (1 + |τ|) ≤ ‖(u τ a).1 - (u τ b).1‖) :
    ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ hk : k ≤ grpSize d * n,
        ENNReal.ofReal (1 - ε) •
            ((((Finset.univ.filter fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                  Function.Injective fun i : Fin k =>
                    grpIdx (m := grpSize d) (σ (Fin.castLE hk i))).card : ℝ≥0∞)⁻¹) •
              ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                  Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i))),
                (failMix δ s j lam n).map fun Z (i : Fin k) => Z (σ (Fin.castLE hk i))) ≤
          prodLaw (failF δ s) k := by
  by_cases hd : 2 ≤ d
  · exact i3dk_core hδ (by rw [grpSize_two hd]; norm_num) fun {lam} hlam {mm} hmm k j {ε₀ ε₁} hε₀ hε₁ =>
      pair_per_g hs hd hδ hlam hmm k j hε₀ hε₁
  · have hd1 : d = 1 := by
      rcases hs with ⟨h0, h1⟩ | ⟨-, h2⟩
      · have : (0 : ℝ) < d := lt_trans h0 h1
        have : 0 < d := by exact_mod_cast this
        omega
      · omega
    subst hd1
    have hs' : 0 < s ∧ s < 1 := by
      rcases hs with ⟨h0, h1⟩ | ⟨-, h2⟩
      · exact ⟨h0, by simpa using h1⟩
      · omega
    exact i3dk_core hδ (by simp [grpSize]) fun {lam} hlam {mm} hmm k j {ε₀ ε₁} hε₀ hε₁ =>
      triple_per_g hs'.1 hs'.2 hδ (hReg rfl) (hDisp rfl) hlam hmm k j hε₀ hε₁

end KineticRiesz.Impl.LaneC.FailIII
