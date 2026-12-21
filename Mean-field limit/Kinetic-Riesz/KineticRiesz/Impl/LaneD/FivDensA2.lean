module

public import KineticRiesz.Impl.LaneD.FivRepDefs
public import KineticRiesz.Impl.LaneD.FivInjPkg2
public import KineticRiesz.LaneG.FailureDataAdm
public import KineticRiesz.Impl.LaneG.FailEntInternal
public import KineticRiesz.Impl.LaneG.FailEntLower
public import KineticRiesz.Impl.LaneG.FailEntAllowedZero
public import KineticRiesz.LaneG.FailureE1

/-!
# th:failure (iv), node Fiv5g (DENS_A): [REP] from its split, and DENS_A part (A) (source l.6700-6733)

* `rep_of_split`: D's 5g decomposition [REP] (REP_SPLIT c74a0b96) from [B1] (choice of `l`), [B2] (identification of
  failMix's selected endpoint phases with the chart), [B3] (bounded density of the chart variables + covering), all
  byte-copied explicit hypotheses, and `hρ4 : 2 * δ.ρ₄ < δ.r` (the source's "fixed small balls", l.6174; LANES 76:
  explicit hypothesis of the DENS_A export). Mixture of the two endpoint branches, conditioning on the allowed event
  (`P(allowed) ≥ 1/2` eventually, staged `allowed_zero_tendsto`), covering by the restricted charts (four-ball count
  and B1), chart terms by B3 and B2.
* `cube_const_le`, `densA_of_rep_chartPkg`: DENS_A part (A). Per chart term the cube lemma `map_le_of_pkg_v2`
  (density `1`, restricted set bounded via `norm_le_of_mem_fiv5SIn`) and the fixed Jacobian of `selCoord`
  (`exists_addHaar_preimage_eq`); the cube constant is polynomial in `n`; the sum over `l` costs one power of `n`.
* `densA_of_split`: the conditional export in the LANES 74/76 shape.
Uses no condition "p near 1" or "u₀ near 0". CONDITIONAL helpers (distinct names); never closures. Author D; reviewer B.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.Fiv5

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
  KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal

variable {d : ℕ}

/-! ### Composition: [REP] from [B1], [B2], [B3] (and the four-ball smallness `2 ρ₄ < r`, see the header). -/

theorem norm_capRef (hd : 2 ≤ d) (σ : ℝ) : ‖capRef d σ‖ = 1 := by
  unfold capRef; rw [dif_pos hd]; split_ifs <;> simp

theorem exists_capRef_eq_single (hd : 2 ≤ d) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ jd : Fin d, (jd.val = 0 ∨ jd.val = d - 1) ∧ capRef d σ = EuclideanSpace.single jd (1 : ℝ) := by
  rcases hσ with rfl | rfl
  · exact ⟨⟨0, by omega⟩, Or.inl rfl, by simp [capRef, hd]⟩
  · refine ⟨⟨d - 1, by omega⟩, Or.inr rfl, ?_⟩
    unfold capRef; rw [dif_pos hd, if_neg (by norm_num)]

theorem measurable_centCfg (lam : ℝ) (n : ℕ) : Measurable (centCfg (d := d) lam n) := by
  have h : centCfg (d := d) lam n = fun ω j =>
      ((ω (finProdFinEquiv.symm j).2).1.1 + ((ω (finProdFinEquiv.symm j).2).2 (finProdFinEquiv.symm j).1).1,
        (ω (finProdFinEquiv.symm j).2).1.2 + ((ω (finProdFinEquiv.symm j).2).2 (finProdFinEquiv.symm j).1).2) := by
    funext ω j; simp [centCfg, grpConfig, groupOrbitOf_zero]
  rw [h]
  fun_prop

theorem endPt_one (δ : FailData d) (lam : ℝ) (n : ℕ) : endPt δ lam 1 n = fun Z i =>
    (srcS d (exactFlowAt (odeField 0 lam) (-stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n))
        (stepH δ.H (grpSize d * n)) Z i).1,
      srcS d (exactFlowAt (odeField 0 lam) (-stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n))
        (stepH δ.H (grpSize d * n)) Z i).2) := by
  funext Z; simp only [endPt, if_true]

theorem endPt_neg_one (δ : FailData d) (lam : ℝ) (n : ℕ) : endPt δ lam (-1) n =
    exactFlowAt (odeField 0 lam) (-stepH δ.H (grpSize d * n)) (stepH δ.H (grpSize d * n))
      (-stepH δ.H (grpSize d * n)) := by
  funext Z; rw [endPt, if_neg (by norm_num)]

theorem measurable_endPt (hd : 2 ≤ d) (δ : FailData d) {lam : ℝ} (hlam : 0 < lam) (σ : ℝ) (n : ℕ) :
    Measurable (endPt δ lam σ n) := by
  have hh : 0 ≤ stepH δ.H (grpSize d * n) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hs : ((0 : ℝ) < 0 ∧ (0 : ℝ) < d) ∨ ((0 : ℝ) = 0 ∧ 2 ≤ d) := Or.inr ⟨rfl, hd⟩
  have hp := measurable_exactFlowAt (N := grpSize d * n) hs hlam hh
    (t := stepH δ.H (grpSize d * n)) ⟨by linarith, le_rfl⟩
  have hm := measurable_exactFlowAt (N := grpSize d * n) hs hlam hh
    (t := -stepH δ.H (grpSize d * n)) ⟨le_rfl, by linarith⟩
  unfold endPt
  split_ifs
  · refine measurable_pi_iff.2 fun i => ?_
    exact ((srcS d).continuous.measurable.comp ((measurable_pi_apply i).fst.comp hp)).prodMk
      ((srcS d).continuous.measurable.comp ((measurable_pi_apply i).snd.comp hp))
  · exact hm

theorem measurable_sel {n k : ℕ} (hkn : k ≤ n) (pat : Fin k → Fin (grpSize d)) :
    Measurable (fun (Z : Config d (grpSize d * n)) (i : Fin k) => Z (onePairIdxA (two_le_grpSize d) hkn pat i)) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply _

theorem measurableSet_selSet (hd : 2 ≤ d) (δ : FailData d) {lam : ℝ} (hlam : 0 < lam) (σ : ℝ) {n k : ℕ}
    (hkn : k ≤ n) (pat : Fin k → Fin (grpSize d)) {A : Set (Config d k)} (hA : MeasurableSet A) :
    MeasurableSet (selSet δ lam σ hkn pat A) :=
  ((measurable_sel hkn pat).comp ((measurable_endPt hd δ hlam σ n).comp (measurable_centCfg lam n))) hA

/-- Step 1: the one-pair marginal is bounded by the two conditioned branches (mixture weight `1/2 ≤ 1`). -/
theorem onePairMargA_le_branches (hd : 2 ≤ d) (δ : FailData d) (j : ℕ) {lam : ℝ} (hlam : 0 < lam) {n k : ℕ}
    (hkn : k ≤ n) (pat : Fin k → Fin (grpSize d)) {A : Set (Config d k)} (hA : MeasurableSet A) :
    onePairMargA δ j lam n k hkn pat A ≤
      ProbabilityTheory.cond (Measure.pi fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ 0 lam (grpSize d * n)))
          {ω | IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
            (fun i => (ω i).1.1) (fun i => (ω i).1.2)} (selSet δ lam 1 hkn pat A) +
      ProbabilityTheory.cond (Measure.pi fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ 0 lam (grpSize d * n)))
          {ω | IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
            (fun i => (ω i).1.1) (fun i => (ω i).1.2)} (selSet δ lam (-1) hkn pat A) := by
  set P := ProbabilityTheory.cond (Measure.pi fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ 0 lam (grpSize d * n)))
          {ω | IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
            (fun i => (ω i).1.1) (fun i => (ω i).1.2)} with hP
  have hmix : failMix δ 0 j lam n =
      mixLaw ((P.map (centCfg lam n)).map (endPt δ lam (-1) n)) ((P.map (centCfg lam n)).map (endPt δ lam 1 n)) := by
    rw [endPt_one, endPt_neg_one]; rfl
  have hsA := measurable_sel (d := d) hkn pat hA
  unfold onePairMargA
  rw [Measure.map_apply (measurable_sel hkn pat) hA, hmix, mixLaw, Measure.smul_apply, Measure.add_apply,
    Measure.map_apply (measurable_endPt hd δ hlam _ n) hsA,
    Measure.map_apply (measurable_centCfg lam n) ((measurable_endPt hd δ hlam _ n) hsA),
    Measure.map_apply (measurable_endPt hd δ hlam _ n) hsA,
    Measure.map_apply (measurable_centCfg lam n) ((measurable_endPt hd δ hlam _ n) hsA), smul_eq_mul, add_comm]
  exact mul_le_of_le_one_left zero_le (ENNReal.inv_le_one.2 one_le_two)

theorem exists_valid_of_card {n k : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (h : k - 1 < (Finset.univ.filter P).card) : ∃ l : Fin n, P l ∧ k - 1 ≤ l.val := by
  by_contra hne
  push Not at hne
  have hle : (Finset.univ.filter P).card ≤ (Finset.range (k - 1)).card :=
    Finset.card_le_card_of_injOn (fun i => i.val)
      (fun i hi => by
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi
        simp only [Finset.coe_range, Set.mem_Iio]; exact hne i hi)
      (fun a _ b _ hab => Fin.ext hab)
  rw [Finset.card_range] at hle
  omega

theorem rep_of_split (d : ℕ) (δ : FailData d) (hρ4 : 2 * δ.ρ₄ < δ.r)
    (hB1 :
  ∀ r ρ₄ p₀ : ℝ, 0 < r → 0 < ρ₄ → 2 * ρ₄ < r → 0 < p₀ →
  ∃ δa : ℝ, 0 < δa ∧ ∀ e : Pos d, ‖e‖ = 1 → ∀ C₀ w : Pos d, ‖‖w‖⁻¹ • w - e‖ ≤ 1 / 2 → p₀ ≤ ‖w‖ →
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x ∈ Metric.closedBall ((s * r) • e) ρ₄,
      δa < ‖C₀ - x‖ ∧ δa < |inner ℝ (C₀ - x) w|)
    (hB2 :
  ∀ hd : 2 ≤ d, IsFailData d 0 δ → ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, ∀ hk : 2 ≤ k,
  ∀ K : Set (PairParam d), (∀ κ ∈ K, IsPairParamDomain 0 κ) → ∀ R δa : ℝ,
  ∀ (n : ℕ) (hkn : k ≤ n) (l : Fin n), k - 1 ≤ l.val → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (pat : Fin k → Fin (grpSize d)),
    ∀ z ∈ fiv5SIn hk l σ ρ pr K R δa,
      (fun i : Fin k => endPt δ lam σ n (centCfg lam n (chartOmega lam hd l σ ρ pr z))
          (onePairIdxA (two_le_grpSize d) hkn pat i)) =
        selOut σ (fiv5Out lam 1000 hkn hk l σ ρ pr (patOf hd pat) z))
    (hB3 :
  ∀ hd : 2 ≤ d, IsFailData d 0 δ → ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, ∀ hk : 2 ≤ k, ∀ j : ℕ,
  ∃ K : Set (PairParam d), ∃ R p₀ : ℝ, IsCompact K ∧ (∀ κ ∈ K, IsPairParamDomain 0 κ) ∧ 0 < p₀ ∧
  ∀ δa : ℝ, 0 < δa → ∃ M : ℝ, ∃ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ hkn : k ≤ n, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    (∀ᵐ ω ∂(Measure.pi fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ 0 lam (grpSize d * n))),
      IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
          (fun i => (ω i).1.1) (fun i => (ω i).1.2) →
        ∃ w : Pos d, ‖‖w‖⁻¹ • w - capRef d σ‖ ≤ 1 / 2 ∧ p₀ ≤ ‖w‖ ∧
          ∀ l : Fin n, k - 1 ≤ l.val → δa < ‖(ω ⟨0, by omega⟩).1.1 - (ω l).1.1‖ →
            δa < |inner ℝ ((ω ⟨0, by omega⟩).1.1 - (ω l).1.1) w| → ω ∈ goodSet lam hd hk l σ K R δa) ∧
    ∀ l : Fin n, k - 1 ≤ l.val → ∀ T : Set (Fin n → (Pos d × Pos d) × Config d (grpSize d)), MeasurableSet T →
      Measure.pi (fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ 0 lam (grpSize d * n)))
          (T ∩ goodSet lam hd hk l σ K R δa) ≤
        ENNReal.ofReal (M * (n : ℝ) ^ c) * ⨆ ρ : Fin n → Pos d × Pos d × PairParam d, ⨆ pr : ℝ × ℝ × Pos d,
          volume {x ∈ fiv5S hk l σ ρ pr K R δa | chartOmega lam hd l σ ρ pr (fiv5InE d k hk x) ∈ T}) :
  ∀ hd : 2 ≤ d, IsFailData d 0 δ →
  ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, ∀ hk : 2 ≤ k, ∀ᶠ j : ℕ in atTop,
    ∃ K : Set (PairParam d), ∃ R δa M : ℝ, ∃ c : ℕ, IsCompact K ∧ (∀ κ ∈ K, IsPairParamDomain 0 κ) ∧ 0 < δa ∧
    ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (pat : Fin k → Fin (grpSize d)) (A : Set (Config d k)), MeasurableSet A →
      onePairMargA δ j lam n k hkn pat A ≤ ENNReal.ofReal (M * (n : ℝ) ^ c) *
        ∑ l : Fin n, ⨆ (_ : k - 1 ≤ l.val), ⨆ σ : ℝ, ⨆ (_ : σ = 1 ∨ σ = -1),
          ⨆ ρ : Fin n → Pos d × Pos d × PairParam d, ⨆ pr : ℝ × ℝ × Pos d,
            volume {x ∈ fiv5S hk l σ ρ pr K R δa |
              selCoord d σ hk (fiv5F lam 1000 hkn hk l σ ρ pr (patOf hd pat) x) ∈ A} := by
  intro hd hδ lam hlam k hk
  refine Eventually.of_forall fun j => ?_
  obtain ⟨K, R, p₀, hK, hKd, hp₀, hB3'⟩ := hB3 hd hδ lam hlam k hk j
  have hδ' := hδ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h0, -, -⟩ := hδ'
  obtain ⟨hρ₄, hr, -, hc₄, -⟩ := h0 rfl
  obtain ⟨δa, hδa, hB1'⟩ := hB1 δ.r δ.ρ₄ p₀ hr hρ₄ hρ4 hp₀
  obtain ⟨M, c, hev⟩ := hB3' δa hδa
  refine ⟨K, R, δa, 4 * max M 0, c, hK, hKd, hδa, ?_⟩
  have := KineticRiesz.Impl.LaneG.Failure.isProbabilityMeasure_cpLaw hδ j
  have hall : ∀ᶠ n : ℕ in atTop, (2⁻¹ : ℝ≥0∞) ≤
      Measure.pi (fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ 0 lam (grpSize d * n)))
        {ω | IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
          (fun i => (ω i).1.1) (fun i => (ω i).1.2)} := by
    filter_upwards [(allowed_zero_tendsto hd hδ j).eventually
      (lt_mem_nhds (by norm_num : (2⁻¹ : ℝ≥0∞) < 1))] with n hn
    haveI := isProbabilityMeasure_internalLaw (s := 0) (Or.inr ⟨rfl, hd⟩) hδ lam (grpSize d * n)
    rw [allowed_zero_prod_eq δ j n]
    exact hn.le
  have hcnt : ∀ᶠ n : ℕ in atTop, (k : ℝ) < δ.c₄ * n :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc₄).eventually_gt_atTop (k : ℝ)
  filter_upwards [hev, hall, hcnt] with n hn hal hcn
  intro hkn pat A hA
  set Pn := Measure.pi (fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ 0 lam (grpSize d * n))) with hPn
  set Al := {ω : Fin n → (Pos d × Pos d) × Config d (grpSize d) |
    IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
      (fun i => (ω i).1.1) (fun i => (ω i).1.2)} with hAl
  have hAlm : MeasurableSet Al := measurableSet_allowed_fst (Or.inr rfl) _ _ _ _ _ _ _ _ _ _
  set W : Fin n → ℝ≥0∞ := fun l => ⨆ σ : ℝ, ⨆ (_ : σ = 1 ∨ σ = -1),
    ⨆ ρ : Fin n → Pos d × Pos d × PairParam d, ⨆ pr : ℝ × ℝ × Pos d,
      volume {x ∈ fiv5S hk l σ ρ pr K R δa |
        selCoord d σ hk (fiv5F lam 1000 hkn hk l σ ρ pr (patOf hd pat) x) ∈ A} with hW
  set S := ∑ l : Fin n, ⨆ (_ : k - 1 ≤ l.val), W l with hS
  set E := ENNReal.ofReal (M * (n : ℝ) ^ c) with hE
  set F := Finset.univ.filter fun l : Fin n => k - 1 ≤ l.val with hF
  have hinv : (Pn Al)⁻¹ ≤ 2 := by
    calc (Pn Al)⁻¹ ≤ (2⁻¹ : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 hal
      _ = 2 := inv_inv 2
  have hFS : ∑ l ∈ F, W l ≤ S := by
    calc ∑ l ∈ F, W l = ∑ l ∈ F, ⨆ (_ : k - 1 ≤ l.val), W l := by
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [iSup_pos (by simpa [hF] using hl)]
      _ ≤ S := Finset.sum_le_sum_of_subset (Finset.subset_univ F)
  have hbranch : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ProbabilityTheory.cond Pn Al (selSet δ lam σ hkn pat A) ≤ 2 * (E * S) := by
    intro σ hσ
    obtain ⟨hcov, hden⟩ := hn hkn σ hσ
    set T := selSet δ lam σ hkn pat A with hT
    have hTm : MeasurableSet T := measurableSet_selSet hd δ hlam σ hkn pat hA
    -- covering of the allowed event by the restricted charts (choice of `l`)
    have hsub : Al ∩ T ≤ᵐ[Pn] ⋃ l ∈ F, T ∩ goodSet lam hd hk l σ K R δa := by
      filter_upwards [hcov] with ω hω hmem
      obtain ⟨hAlω, hTω⟩ := hmem
      obtain ⟨w, hcap, hpw, hgood⟩ := hω hAlω
      obtain ⟨s, hs, hball⟩ := hB1' (capRef d σ) (norm_capRef hd σ) (ω ⟨0, by omega⟩).1.1 w hcap hpw
      obtain ⟨jd, hjd, hcapj⟩ := exists_capRef_eq_single hd hσ
      have hcount := hAlω.2.2.2 rfl jd hjd s hs
      have hlt : k - 1 < (Finset.univ.filter fun i : Fin n =>
          ‖(ω i).1.1 - (s * δ.r) • EuclideanSpace.single jd (1 : ℝ)‖ ≤ δ.ρ₄).card := by
        have : (k : ℝ) < ((Finset.univ.filter fun i : Fin n =>
            ‖(ω i).1.1 - (s * δ.r) • EuclideanSpace.single jd (1 : ℝ)‖ ≤ δ.ρ₄).card : ℝ) :=
          hcn.trans_le hcount
        have := Nat.cast_lt.1 this
        omega
      obtain ⟨l, hlb, hl⟩ := exists_valid_of_card _ hlt
      have hx : (ω l).1.1 ∈ Metric.closedBall ((s * δ.r) • capRef d σ) δ.ρ₄ := by
        rw [Metric.mem_closedBall, dist_eq_norm, hcapj]; exact hlb
      obtain ⟨h1, h2⟩ := hball _ hx
      exact Set.mem_iUnion₂.2 ⟨l, by simpa [hF] using hl, hTω, hgood l hl h1 h2⟩
    have hcover : Pn (Al ∩ T) ≤ ∑ l ∈ F, Pn (T ∩ goodSet lam hd hk l σ K R δa) :=
      (measure_mono_ae hsub).trans (measure_biUnion_finset_le F _)
    -- each chart term (bounded density [B3], identification [B2])
    have hterm : ∀ l ∈ F, Pn (T ∩ goodSet lam hd hk l σ K R δa) ≤ E * W l := by
      intro l hl
      have hl' : k - 1 ≤ l.val := by simpa [hF] using hl
      refine (hden l hl' T hTm).trans (mul_le_mul' le_rfl ?_)
      refine iSup_le fun ρ => iSup_le fun pr => ?_
      have hset : {x ∈ fiv5S hk l σ ρ pr K R δa | chartOmega lam hd l σ ρ pr (fiv5InE d k hk x) ∈ T} =
          {x ∈ fiv5S hk l σ ρ pr K R δa |
            selCoord d σ hk (fiv5F lam 1000 hkn hk l σ ρ pr (patOf hd pat) x) ∈ A} := by
        ext x
        simp only [Set.mem_setOf_eq, and_congr_right_iff]
        intro hx
        have h2 := hB2 hd hδ lam hlam k hk K hKd R δa n hkn l hl' σ hσ ρ pr pat (fiv5InE d k hk x) hx
        rw [hT, selSet, Set.mem_setOf_eq, h2, selCoord_apply, fiv5F, ContinuousLinearEquiv.apply_symm_apply]
      rw [hset]
      exact le_iSup₂_of_le (f := fun σ' (_ : σ' = 1 ∨ σ' = -1) =>
        ⨆ ρ : Fin n → Pos d × Pos d × PairParam d, ⨆ pr : ℝ × ℝ × Pos d,
          volume {x ∈ fiv5S hk l σ' ρ pr K R δa |
            selCoord d σ' hk (fiv5F lam 1000 hkn hk l σ' ρ pr (patOf hd pat) x) ∈ A}) σ hσ
        (le_iSup₂_of_le (f := fun ρ' pr' => volume {x ∈ fiv5S hk l σ ρ' pr' K R δa |
            selCoord d σ hk (fiv5F lam 1000 hkn hk l σ ρ' pr' (patOf hd pat) x) ∈ A}) ρ pr le_rfl)
    calc ProbabilityTheory.cond Pn Al T = (Pn Al)⁻¹ * Pn (Al ∩ T) := ProbabilityTheory.cond_apply hAlm Pn T
      _ ≤ 2 * Pn (Al ∩ T) := mul_le_mul' hinv le_rfl
      _ ≤ 2 * (E * S) := by
          refine mul_le_mul' le_rfl ?_
          calc Pn (Al ∩ T) ≤ ∑ l ∈ F, Pn (T ∩ goodSet lam hd hk l σ K R δa) := hcover
            _ ≤ ∑ l ∈ F, E * W l := Finset.sum_le_sum hterm
            _ = E * ∑ l ∈ F, W l := (Finset.mul_sum _ _ _).symm
            _ ≤ E * S := mul_le_mul' le_rfl hFS
  have hE4 : 4 * E ≤ ENNReal.ofReal (4 * max M 0 * (n : ℝ) ^ c) := by
    rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  calc onePairMargA δ j lam n k hkn pat A
      ≤ ProbabilityTheory.cond Pn Al (selSet δ lam 1 hkn pat A) + ProbabilityTheory.cond Pn Al (selSet δ lam (-1) hkn pat A) :=
        onePairMargA_le_branches hd δ j hlam hkn pat hA
    _ ≤ 2 * (E * S) + 2 * (E * S) := add_le_add (hbranch 1 (Or.inl rfl)) (hbranch (-1) (Or.inr rfl))
    _ = (4 * E) * S := by ring
    _ ≤ ENNReal.ofReal (4 * max M 0 * (n : ℝ) ^ c) * S := mul_le_mul' hE4 le_rfl

/-! ### DENS_A part (A): [DENS_A] from [REP] and [CHART-PKG] (cube lemma `map_le_of_pkg_v2`, density `1`). -/

/-- The cube-lemma constant is polynomial in `n`. -/
theorem cube_const_le {R2 : ℝ} (hR : 0 ≤ R2) (J a : ℝ) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (((2 * ⌈R2 * (((2 * n : ℕ) : ℝ)) ^ J⌉ + 1).toNat ^ m : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal ((2 * (((2 * n : ℕ) : ℝ)) ^ a) ^ m) ≤
      ENNReal.ofReal ((2 * R2 + 3) ^ m * 2 ^ m * 2 ^ ((⌈J⌉₊ + ⌈a⌉₊) * m) *
        (n : ℝ) ^ ((⌈J⌉₊ + ⌈a⌉₊) * m)) := by
  set Nn : ℝ := ((2 * n : ℕ) : ℝ) with hNn
  have hNn2 : Nn = 2 * (n : ℝ) := by rw [hNn]; push_cast; ring
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN1 : 1 ≤ Nn := by rw [hNn2]; linarith
  have hx0 : 0 ≤ R2 * Nn ^ J := mul_nonneg hR (Real.rpow_nonneg (by linarith) _)
  have hz0 : (0 : ℤ) ≤ 2 * ⌈R2 * Nn ^ J⌉ + 1 := by
    have := Int.ceil_nonneg hx0; omega
  have hcast : (((2 * ⌈R2 * Nn ^ J⌉ + 1).toNat : ℕ) : ℝ) = ((2 * ⌈R2 * Nn ^ J⌉ + 1 : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hz0]
  have hJ : Nn ^ J ≤ Nn ^ ⌈J⌉₊ := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hN1 (Nat.le_ceil J)
  have ha : Nn ^ a ≤ Nn ^ ⌈a⌉₊ := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hN1 (Nat.le_ceil a)
  have hp1 : 1 ≤ Nn ^ ⌈J⌉₊ := one_le_pow₀ hN1
  have hz : ((2 * ⌈R2 * Nn ^ J⌉ + 1 : ℤ) : ℝ) ≤ (2 * R2 + 3) * Nn ^ ⌈J⌉₊ := by
    push_cast
    have h1 := Int.ceil_lt_add_one (R2 * Nn ^ J)
    have h2 : R2 * Nn ^ J ≤ R2 * Nn ^ ⌈J⌉₊ := mul_le_mul_of_nonneg_left hJ hR
    nlinarith
  have hz0' : (0 : ℝ) ≤ ((2 * ⌈R2 * Nn ^ J⌉ + 1 : ℤ) : ℝ) := by exact_mod_cast hz0
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Nat.cast_pow, hcast]
  calc ((2 * ⌈R2 * Nn ^ J⌉ + 1 : ℤ) : ℝ) ^ m * (2 * Nn ^ a) ^ m
      ≤ ((2 * R2 + 3) * Nn ^ ⌈J⌉₊) ^ m * (2 * Nn ^ ⌈a⌉₊) ^ m :=
        mul_le_mul (pow_le_pow_left₀ hz0' hz m)
          (pow_le_pow_left₀ (by positivity) (by linarith) m) (by positivity) (by positivity)
    _ = (2 * R2 + 3) ^ m * 2 ^ m * 2 ^ ((⌈J⌉₊ + ⌈a⌉₊) * m) * (n : ℝ) ^ ((⌈J⌉₊ + ⌈a⌉₊) * m) := by
        rw [hNn2]
        generalize 2 * R2 + 3 = X
        simp only [mul_pow, ← pow_mul]
        ring

theorem densA_of_rep_chartPkg (d : ℕ) (δ : FailData d) (hd : 2 ≤ d) (hδ : IsFailData d 0 δ)
    (hrep :
  ∀ hd : 2 ≤ d, IsFailData d 0 δ →
  ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, ∀ hk : 2 ≤ k, ∀ᶠ j : ℕ in atTop,
    ∃ K : Set (PairParam d), ∃ R δa M : ℝ, ∃ c : ℕ, IsCompact K ∧ (∀ κ ∈ K, IsPairParamDomain 0 κ) ∧ 0 < δa ∧
    ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (pat : Fin k → Fin (grpSize d)) (A : Set (Config d k)), MeasurableSet A →
      onePairMargA δ j lam n k hkn pat A ≤ ENNReal.ofReal (M * (n : ℝ) ^ c) *
        ∑ l : Fin n, ⨆ (_ : k - 1 ≤ l.val), ⨆ σ : ℝ, ⨆ (_ : σ = 1 ∨ σ = -1),
          ⨆ ρ : Fin n → Pos d × Pos d × PairParam d, ⨆ pr : ℝ × ℝ × Pos d,
            volume {x ∈ fiv5S hk l σ ρ pr K R δa |
              selCoord d σ hk (fiv5F lam 1000 hkn hk l σ ρ pr (patOf hd pat) x) ∈ A})
    (hpkg :
  2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, ∀ hk : 2 ≤ k, ∀ K : Set (PairParam d), IsCompact K →
  (∀ κ ∈ K, IsPairParamDomain 0 κ) → ∀ R δa : ℝ, 0 < δa →
  ∃ a b : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (l : Fin n), k - 1 ≤ l.val → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (pat : Fin (k - 2) → Fin 2),
    ∃ U : Set (Fin (2 * d * k) → ℝ),
      IsOpen U ∧ fiv5S hk l σ ρ pr K R δa ⊆ U ∧
      Metric.thickening ((((2 * n : ℕ) : ℝ)) ^ (-(4 : ℝ))) (fiv5S hk l σ ρ pr K R δa) ⊆ U ∧
      ContDiffOn ℝ 2 (fiv5F lam 1000 hkn hk l σ ρ pr pat) U ∧
      (∀ z ∈ fiv5S hk l σ ρ pr K R δa, ∀ v,
        (((2 * n : ℕ) : ℝ)) ^ (-a) * ‖v‖ ≤ ‖fderiv ℝ (fiv5F lam 1000 hkn hk l σ ρ pr pat) z v‖) ∧
      (∀ z ∈ U, ‖iteratedFDeriv ℝ 2 (fiv5F lam 1000 hkn hk l σ ρ pr pat) z‖ ≤ (((2 * n : ℕ) : ℝ)) ^ b)) :
    ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 2 ≤ k → ∀ᶠ j : ℕ in atTop, ∃ C : ℝ, ∃ a : ℕ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ hk : k ≤ n, ∀ pat : Fin k → Fin (grpSize d),
        onePairMargA δ j lam n k hk pat ≤ ENNReal.ofReal (C * (n : ℝ) ^ a) • (volume : Measure (Config d k)) := by
  intro lam hlam k hk
  filter_upwards [hrep hd hδ lam hlam k hk] with j hj
  obtain ⟨K, R, δa, M, c, hK, hKd, hδa, hev⟩ := hj
  obtain ⟨a, b, hpk⟩ := hpkg hd lam hlam k hk K hK hKd R δa hδa
  obtain ⟨RK, hRK⟩ := hK.isBounded.exists_norm_le
  set Lin := ‖((fiv5InE d k hk).symm : Fiv5In d k →L[ℝ] (Fin (2 * d * k) → ℝ))‖ with hLin
  set R2 := Lin * max (max R RK) 0 with hR2
  have hR2 : 0 ≤ R2 := mul_nonneg (norm_nonneg _) (le_max_right _ _)
  have hHC : (volume : Measure (Config d k)).IsAddHaarMeasure := by
    have hH2 : (volume : Measure (Phase d)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]; infer_instance
    rw [volume_pi]
    exact Measure.pi.isAddHaarMeasure (fun _ => (volume : Measure (Phase d)))
  obtain ⟨c₁, hc₁⟩ := exists_addHaar_preimage_eq (volume : Measure (Fin (2 * d * k) → ℝ))
    (volume : Measure (Config d k)) (selCoord d 1 hk)
  obtain ⟨c₂, hc₂⟩ := exists_addHaar_preimage_eq (volume : Measure (Fin (2 * d * k) → ℝ))
    (volume : Measure (Config d k)) (selCoord d (-1) hk)
  set cs : NNReal := c₁ + c₂ with hcs
  have hsel : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ A : Set (Config d k),
      volume (selCoord d σ hk ⁻¹' A) ≤ (cs : ℝ≥0∞) * volume A := by
    intro σ hσ A
    rcases hσ with rfl | rfl
    · rw [hc₁]; exact mul_le_mul' (by simp [hcs]) le_rfl
    · rw [hc₂]; exact mul_le_mul' (by simp [hcs]) le_rfl
  set J : ℝ := max 5 (a + b + 1) with hJdef
  set e : ℕ := (⌈J⌉₊ + ⌈a⌉₊) * (2 * d * k) with he
  set C₁ : ℝ := (2 * R2 + 3) ^ (2 * d * k) * 2 ^ (2 * d * k) * 2 ^ e with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨max M 0 * C₁ * cs + 1, c + 1 + e, by positivity, ?_⟩
  filter_upwards [hev, hpk, eventually_ge_atTop 1] with n hn hpkn hn1
  intro hkn pat
  set Nn : ℝ := ((2 * n : ℕ) : ℝ) with hNn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hN2 : 2 ≤ Nn := by rw [hNn]; push_cast; linarith
  set Cn : ℝ≥0∞ := (((2 * ⌈R2 * Nn ^ J⌉ + 1).toNat ^ (2 * d * k) : ℕ) : ℝ≥0∞) *
    ENNReal.ofReal ((2 * Nn ^ a) ^ (2 * d * k)) with hCn
  -- one chart term
  have hterm : ∀ (A : Set (Config d k)), MeasurableSet A → ∀ l : Fin n, k - 1 ≤ l.val → ∀ σ : ℝ,
      (σ = 1 ∨ σ = -1) → ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d),
      volume {x ∈ fiv5S hk l σ ρ pr K R δa |
          selCoord d σ hk (fiv5F lam 1000 hkn hk l σ ρ pr (patOf hd pat) x) ∈ A} ≤
        Cn * ((cs : ℝ≥0∞) * volume A) := by
    intro A hA l hl σ hσ ρ pr
    obtain ⟨U, hUo, hSU, hcol, hcd, hinv, hD2⟩ := hpkn hkn l hl σ hσ ρ pr (patOf hd pat)
    have hSm := measurableSet_fiv5S hk l σ ρ pr hK R δa
    have hSR : fiv5S hk l σ ρ pr K R δa ⊆ Metric.closedBall (0 : Fin (2 * d * k) → ℝ) R2 := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 := norm_le_of_mem_fiv5SIn hk hl hRK hx
      calc ‖x‖ = ‖((fiv5InE d k hk).symm : Fiv5In d k →L[ℝ] (Fin (2 * d * k) → ℝ)) (fiv5InE d k hk x)‖ := by
            simp
        _ ≤ Lin * ‖fiv5InE d k hk x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ R2 := mul_le_mul_of_nonneg_left (h1.trans (le_max_left _ _)) (norm_nonneg _)
    have hmap := map_le_of_pkg_v2 ⟨hUo, hSU, hcol, hcd, hinv, hD2⟩ hSm hSR hN2
      (lt_max_of_lt_left (by norm_num) : (4 : ℝ) < J) (le_max_right _ _)
      (ρ := 1) measurable_one (M := 1) (fun _ _ => by simp)
    rw [withDensity_one] at hmap
    have hB : MeasurableSet (selCoord d σ hk ⁻¹' A) := (selCoord d σ hk).continuous.measurable hA
    have hF : AEMeasurable (fiv5F lam 1000 hkn hk l σ ρ pr (patOf hd pat))
        (volume.restrict (fiv5S hk l σ ρ pr K R δa)) :=
      (hcd.continuousOn.mono hSU).aemeasurable hSm
    have hset : {x ∈ fiv5S hk l σ ρ pr K R δa |
          selCoord d σ hk (fiv5F lam 1000 hkn hk l σ ρ pr (patOf hd pat) x) ∈ A} =
        fiv5F lam 1000 hkn hk l σ ρ pr (patOf hd pat) ⁻¹' (selCoord d σ hk ⁻¹' A) ∩
          fiv5S hk l σ ρ pr K R δa := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage]; tauto
    rw [hset, ← Measure.restrict_apply' hSm, ← Measure.map_apply_of_aemeasurable hF hB]
    refine (hmap _).trans ?_
    rw [Measure.smul_apply, smul_eq_mul]
    simp only [ENNReal.coe_one, mul_one]
    exact mul_le_mul' le_rfl (hsel σ hσ A)
  have hCn : Cn ≤ ENNReal.ofReal (C₁ * (n : ℝ) ^ e) := by
    have := cube_const_le hR2 J a (2 * d * k) hn1
    rw [hC₁, he]; exact this
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  have hsum : ∑ l : Fin n, ⨆ (_ : k - 1 ≤ l.val), ⨆ σ : ℝ, ⨆ (_ : σ = 1 ∨ σ = -1),
      ⨆ ρ : Fin n → Pos d × Pos d × PairParam d, ⨆ pr : ℝ × ℝ × Pos d,
        volume {x ∈ fiv5S hk l σ ρ pr K R δa |
          selCoord d σ hk (fiv5F lam 1000 hkn hk l σ ρ pr (patOf hd pat) x) ∈ A} ≤
      (n : ℝ≥0∞) * (Cn * ((cs : ℝ≥0∞) * volume A)) := by
    calc _ ≤ ∑ _l : Fin n, Cn * ((cs : ℝ≥0∞) * volume A) :=
          Finset.sum_le_sum fun l _ => iSup_le fun hl => iSup_le fun σ => iSup_le fun hσ =>
            iSup_le fun ρ => iSup_le fun pr => hterm A hA l hl σ hσ ρ pr
      _ = (n : ℝ≥0∞) * (Cn * ((cs : ℝ≥0∞) * volume A)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hkey : ENNReal.ofReal (M * (n : ℝ) ^ c) * ((n : ℝ≥0∞) * (Cn * (cs : ℝ≥0∞))) ≤
      ENNReal.ofReal ((max M 0 * C₁ * cs + 1) * (n : ℝ) ^ (c + 1 + e)) := by
    have h1 : ENNReal.ofReal (M * (n : ℝ) ^ c) ≤ ENNReal.ofReal (max M 0 * (n : ℝ) ^ c) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc ENNReal.ofReal (M * (n : ℝ) ^ c) * ((n : ℝ≥0∞) * (Cn * (cs : ℝ≥0∞)))
        ≤ ENNReal.ofReal (max M 0 * (n : ℝ) ^ c) * (ENNReal.ofReal (n : ℝ) *
            (ENNReal.ofReal (C₁ * (n : ℝ) ^ e) * ENNReal.ofReal (cs : ℝ))) := by
          rw [ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
          exact mul_le_mul' h1 (mul_le_mul' le_rfl (mul_le_mul' hCn le_rfl))
      _ = ENNReal.ofReal (max M 0 * (n : ℝ) ^ c * ((n : ℝ) * (C₁ * (n : ℝ) ^ e * (cs : ℝ)))) := by
          rw [ENNReal.ofReal_mul (show 0 ≤ max M 0 * (n : ℝ) ^ c by positivity),
            ENNReal.ofReal_mul (show (0 : ℝ) ≤ n by positivity),
            ENNReal.ofReal_mul (show 0 ≤ C₁ * (n : ℝ) ^ e by positivity)]
      _ ≤ ENNReal.ofReal ((max M 0 * C₁ * cs + 1) * (n : ℝ) ^ (c + 1 + e)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hrw : max M 0 * (n : ℝ) ^ c * ((n : ℝ) * (C₁ * (n : ℝ) ^ e * (cs : ℝ))) =
              (max M 0 * C₁ * cs) * (n : ℝ) ^ (c + 1 + e) := by ring
          rw [hrw]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  calc onePairMargA δ j lam n k hkn pat A
      ≤ ENNReal.ofReal (M * (n : ℝ) ^ c) * ((n : ℝ≥0∞) * (Cn * ((cs : ℝ≥0∞) * volume A))) :=
        (hn hkn pat A hA).trans (mul_le_mul' le_rfl hsum)
    _ = (ENNReal.ofReal (M * (n : ℝ) ^ c) * ((n : ℝ≥0∞) * (Cn * (cs : ℝ≥0∞)))) * volume A := by ring
    _ ≤ _ := mul_le_mul' hkey le_rfl

/-- CONDITIONAL export of 5g (never a closure; distinct name): [DENS_A] (FIV5_IFACES v3.1, byte-copied) in the
LANES 74/76 shape `(d) (δ) (hd) (hδ) (hρ4)`, from [B1], [B2], [B3] (REP_SPLIT c74a0b96, byte-copied) and
[CHART-PKG] (v3.1, byte-copied). It becomes the unconditional DENS_A once those four are proved. -/
theorem densA_of_split (d : ℕ) (δ : FailData d) (hd : 2 ≤ d) (hδ : IsFailData d 0 δ) (hρ4 : 2 * δ.ρ₄ < δ.r)
    (hB1 :
  ∀ r ρ₄ p₀ : ℝ, 0 < r → 0 < ρ₄ → 2 * ρ₄ < r → 0 < p₀ →
  ∃ δa : ℝ, 0 < δa ∧ ∀ e : Pos d, ‖e‖ = 1 → ∀ C₀ w : Pos d, ‖‖w‖⁻¹ • w - e‖ ≤ 1 / 2 → p₀ ≤ ‖w‖ →
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x ∈ Metric.closedBall ((s * r) • e) ρ₄,
      δa < ‖C₀ - x‖ ∧ δa < |inner ℝ (C₀ - x) w|)
    (hB2 :
  ∀ hd : 2 ≤ d, IsFailData d 0 δ → ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, ∀ hk : 2 ≤ k,
  ∀ K : Set (PairParam d), (∀ κ ∈ K, IsPairParamDomain 0 κ) → ∀ R δa : ℝ,
  ∀ (n : ℕ) (hkn : k ≤ n) (l : Fin n), k - 1 ≤ l.val → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (pat : Fin k → Fin (grpSize d)),
    ∀ z ∈ fiv5SIn hk l σ ρ pr K R δa,
      (fun i : Fin k => endPt δ lam σ n (centCfg lam n (chartOmega lam hd l σ ρ pr z))
          (onePairIdxA (two_le_grpSize d) hkn pat i)) =
        selOut σ (fiv5Out lam 1000 hkn hk l σ ρ pr (patOf hd pat) z))
    (hB3 :
  ∀ hd : 2 ≤ d, IsFailData d 0 δ → ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, ∀ hk : 2 ≤ k, ∀ j : ℕ,
  ∃ K : Set (PairParam d), ∃ R p₀ : ℝ, IsCompact K ∧ (∀ κ ∈ K, IsPairParamDomain 0 κ) ∧ 0 < p₀ ∧
  ∀ δa : ℝ, 0 < δa → ∃ M : ℝ, ∃ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ hkn : k ≤ n, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    (∀ᵐ ω ∂(Measure.pi fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ 0 lam (grpSize d * n))),
      IsAllowedCenters d 0 δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
          (fun i => (ω i).1.1) (fun i => (ω i).1.2) →
        ∃ w : Pos d, ‖‖w‖⁻¹ • w - capRef d σ‖ ≤ 1 / 2 ∧ p₀ ≤ ‖w‖ ∧
          ∀ l : Fin n, k - 1 ≤ l.val → δa < ‖(ω ⟨0, by omega⟩).1.1 - (ω l).1.1‖ →
            δa < |inner ℝ ((ω ⟨0, by omega⟩).1.1 - (ω l).1.1) w| → ω ∈ goodSet lam hd hk l σ K R δa) ∧
    ∀ l : Fin n, k - 1 ≤ l.val → ∀ T : Set (Fin n → (Pos d × Pos d) × Config d (grpSize d)), MeasurableSet T →
      Measure.pi (fun _ : Fin n => (cpLaw δ j).prod (internalLaw δ 0 lam (grpSize d * n)))
          (T ∩ goodSet lam hd hk l σ K R δa) ≤
        ENNReal.ofReal (M * (n : ℝ) ^ c) * ⨆ ρ : Fin n → Pos d × Pos d × PairParam d, ⨆ pr : ℝ × ℝ × Pos d,
          volume {x ∈ fiv5S hk l σ ρ pr K R δa | chartOmega lam hd l σ ρ pr (fiv5InE d k hk x) ∈ T})
    (hpkg :
  2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, ∀ hk : 2 ≤ k, ∀ K : Set (PairParam d), IsCompact K →
  (∀ κ ∈ K, IsPairParamDomain 0 κ) → ∀ R δa : ℝ, 0 < δa →
  ∃ a b : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (l : Fin n), k - 1 ≤ l.val → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    ∀ (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (pat : Fin (k - 2) → Fin 2),
    ∃ U : Set (Fin (2 * d * k) → ℝ),
      IsOpen U ∧ fiv5S hk l σ ρ pr K R δa ⊆ U ∧
      Metric.thickening ((((2 * n : ℕ) : ℝ)) ^ (-(4 : ℝ))) (fiv5S hk l σ ρ pr K R δa) ⊆ U ∧
      ContDiffOn ℝ 2 (fiv5F lam 1000 hkn hk l σ ρ pr pat) U ∧
      (∀ z ∈ fiv5S hk l σ ρ pr K R δa, ∀ v,
        (((2 * n : ℕ) : ℝ)) ^ (-a) * ‖v‖ ≤ ‖fderiv ℝ (fiv5F lam 1000 hkn hk l σ ρ pr pat) z v‖) ∧
      (∀ z ∈ U, ‖iteratedFDeriv ℝ 2 (fiv5F lam 1000 hkn hk l σ ρ pr pat) z‖ ≤ (((2 * n : ℕ) : ℝ)) ^ b)) :
    ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 2 ≤ k → ∀ᶠ j : ℕ in atTop, ∃ C : ℝ, ∃ a : ℕ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ hk : k ≤ n, ∀ pat : Fin k → Fin (grpSize d),
        onePairMargA δ j lam n k hk pat ≤ ENNReal.ofReal (C * (n : ℝ) ^ a) • (volume : Measure (Config d k)) :=
  densA_of_rep_chartPkg d δ hd hδ (rep_of_split d δ hρ4 hB1 hB2 hB3) hpkg

end KineticRiesz.Impl.LaneD.Fiv5
