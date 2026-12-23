module

public import KineticRiesz.LaneG.FailureLawGen
public import KineticRiesz.LaneG.FailureLawData
public import KineticRiesz.LaneG.GroupOrbit

/-!
# th:failure, sub-chain (v), node Fv5c (generic part): support facts of the central law

Source l.6188-6212 (centres separated by `8B`, `h = o(B)`, distances of members of distinct groups
comparable to the centre distances) and l.6380-6388 (energy contributions within groups). For the
central configuration `grpConfig C P (W ∘ X) 0` of `n` groups of `m` members:

* `central_noCollision_energy` (deterministic): if the centres are `8B`-separated, every internal
  position has norm `≤ 2B`, velocities are `≤ V` and the scaled internal pair energies are `≤ E₀`,
  then the configuration is collision-free and its group energy is at most
  `N (V²/2 + (m E₀ + c N (4B)^{-s}/s)/2)`, `N = m n`.
* `ae_centralLaw_of`: an almost-sure property of `centralLaw` from a measurable weakening `Q` of the
  allowed predicate, an almost-sure set `K` for the internal law, and the deterministic step
  (for `W` with `W X 0 = X`, which `groupOrbitOf` satisfies).
* `tendsto_rate`: `x^{-H} √(a + b x^{Ds}) → 0` when `Ds/2 < H`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz.LaneG
open scoped ENNReal

variable {d : ℕ}

/-- The chosen group motion passes through its initial phase. -/
theorem groupOrbitOf_apply_zero {m : ℕ} (s c : ℝ) (X : Config d m) : groupOrbitOf s c X 0 = X := by
  unfold groupOrbitOf
  split_ifs with h
  · exact (Classical.choose_spec h).2
  · rfl

/-- The Riesz potential (`s > 0`) is antitone in the distance. -/
theorem rieszPotential_le_of_le {s r : ℝ} (hs : 0 < s) (hr : 0 < r) {x : Pos d} (hx : r ≤ ‖x‖) :
    KineticRiesz.rieszPotential s x ≤ r ^ (-s) / s := by
  simp only [KineticRiesz.rieszPotential, hs.ne', ite_false]
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr hx (by linarith)) hs.le

/-- Counting the members of one group: `Σ_k [group k = i] · a = m a`. -/
theorem sum_sameGroup {m n : ℕ} (i : Fin n) (a : ℝ) :
    ∑ k : Fin (m * n), (if (finProdFinEquiv.symm k).2 = i then a else 0) = m * a := by
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_ite_eq']

/-- Deterministic support fact for a central configuration (`s > 0`). -/
theorem central_noCollision_energy {m n : ℕ} {s c B V E₀ : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hB : 0 < B) (hE₀ : 0 ≤ E₀) (C P : Fin n → Pos d) (X : Fin n → Config d m)
    (hsep : ∀ i l, i ≠ l → 8 * B < ‖C i - C l‖) (hpos : ∀ i a, ‖(X i a).1‖ ≤ 2 * B)
    (hvel : ∀ i a, ‖P i + (X i a).2‖ ≤ V)
    (hin : ∀ i a b, a ≠ b → (X i a).1 ≠ (X i b).1 ∧
      c * KineticRiesz.rieszPotential s ((X i a).1 - (X i b).1) ≤ E₀)
    (w : Fin n → ℝ → Config d m) (hw : ∀ i, w i 0 = X i) :
    NoCollision (grpConfig C P w 0) ∧
      groupEnergy s c (grpConfig C P w 0) ≤
        ((m * n : ℕ) : ℝ) * (V ^ 2 / 2 + (m * E₀ + c * ((m * n : ℕ) : ℝ) * ((4 * B) ^ (-s) / s)) / 2) := by
  set e := (finProdFinEquiv (m := m) (n := n)).symm
  have hZ : ∀ k, grpConfig C P w 0 k = (C (e k).2 + (X (e k).2 (e k).1).1, P (e k).2 + (X (e k).2 (e k).1).2) := by
    intro k
    simp [grpConfig, hw, e]
  -- distances of members of distinct groups
  have hfar : ∀ j k, (e j).2 ≠ (e k).2 →
      4 * B < ‖(grpConfig C P w 0 j).1 - (grpConfig C P w 0 k).1‖ := by
    intro j k hjk
    rw [hZ, hZ]
    have h1 := hsep _ _ hjk
    have h2 := hpos (e j).2 (e j).1
    have h3 := hpos (e k).2 (e k).1
    have : ‖C (e j).2 - C (e k).2‖ ≤ ‖C (e j).2 + (X (e j).2 (e j).1).1 - (C (e k).2 + (X (e k).2 (e k).1).1)‖ +
        ‖(X (e j).2 (e j).1).1‖ + ‖(X (e k).2 (e k).1).1‖ := by
      have := norm_sub_le (C (e j).2 + (X (e j).2 (e j).1).1 - (C (e k).2 + (X (e k).2 (e k).1).1))
        ((X (e j).2 (e j).1).1 - (X (e k).2 (e k).1).1)
      have h4 := norm_sub_le (X (e j).2 (e j).1).1 (X (e k).2 (e k).1).1
      have h5 : C (e j).2 + (X (e j).2 (e j).1).1 - (C (e k).2 + (X (e k).2 (e k).1).1) -
          ((X (e j).2 (e j).1).1 - (X (e k).2 (e k).1).1) = C (e j).2 - C (e k).2 := by abel
      rw [h5] at this
      linarith
    simp only
    linarith
  -- members of one group
  have hnear : ∀ j k, j ≠ k → (e j).2 = (e k).2 →
      (grpConfig C P w 0 j).1 ≠ (grpConfig C P w 0 k).1 ∧
      c * KineticRiesz.rieszPotential s ((grpConfig C P w 0 j).1 - (grpConfig C P w 0 k).1) ≤ E₀ := by
    intro j k hjk hgr
    have hab : (e j).1 ≠ (e k).1 := by
      intro h
      apply hjk
      exact e.injective (Prod.ext h hgr)
    rw [hZ, hZ]
    simp only
    rw [hgr]
    have hsub : C (e k).2 + (X (e k).2 (e j).1).1 - (C (e k).2 + (X (e k).2 (e k).1).1) =
        (X (e k).2 (e j).1).1 - (X (e k).2 (e k).1).1 := by abel
    obtain ⟨hne, hle⟩ := hin (e k).2 (e j).1 (e k).1 hab
    refine ⟨fun h => hne (add_left_cancel h), ?_⟩
    rw [hsub]
    exact hle
  refine ⟨fun j k hjk => ?_, ?_⟩
  · by_cases hgr : (e j).2 = (e k).2
    · exact (hnear j k hjk hgr).1
    · intro h
      have := hfar j k hgr
      rw [h, sub_self, norm_zero] at this
      linarith
  -- energy
  have h4B : 0 < 4 * B := by linarith
  have hterm : ∀ j k, k ≠ j →
      KineticRiesz.rieszPotential s ((grpConfig C P w 0 j).1 - (grpConfig C P w 0 k).1) ≤
        (if (e k).2 = (e j).2 then E₀ / c else 0) + (4 * B) ^ (-s) / s := by
    intro j k hkj
    have hq : 0 ≤ (4 * B) ^ (-s) / s := div_nonneg (Real.rpow_nonneg h4B.le _) hs.le
    by_cases hgr : (e k).2 = (e j).2
    · simp only [hgr, ↓reduceIte]
      have := (hnear j k (Ne.symm hkj) hgr.symm).2
      have : KineticRiesz.rieszPotential s ((grpConfig C P w 0 j).1 - (grpConfig C P w 0 k).1) ≤ E₀ / c := by
        rw [le_div_iff₀ hc]; linarith
      linarith
    · simp only [hgr, ↓reduceIte, zero_add]
      exact rieszPotential_le_of_le hs h4B (hfar j k (Ne.symm hgr)).le
  have hrow : ∀ j, ∑ k ∈ Finset.univ.filter (· ≠ j),
      KineticRiesz.rieszPotential s ((grpConfig C P w 0 j).1 - (grpConfig C P w 0 k).1) ≤
        m * (E₀ / c) + ((m * n : ℕ) : ℝ) * ((4 * B) ^ (-s) / s) := by
    intro j
    calc _ ≤ ∑ k ∈ Finset.univ.filter (· ≠ j),
          ((if (e k).2 = (e j).2 then E₀ / c else 0) + (4 * B) ^ (-s) / s) :=
          Finset.sum_le_sum fun k hk => hterm j k (Finset.mem_filter.mp hk).2
      _ ≤ ∑ k, ((if (e k).2 = (e j).2 then E₀ / c else 0) + (4 * B) ^ (-s) / s) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => ?_
          have : 0 ≤ (if (e k).2 = (e j).2 then E₀ / c else 0) := by
            split_ifs
            · exact div_nonneg hE₀ hc.le
            · exact le_rfl
          have : 0 ≤ (4 * B) ^ (-s) / s := div_nonneg (Real.rpow_nonneg h4B.le _) hs.le
          linarith
      _ = m * (E₀ / c) + ((m * n : ℕ) : ℝ) * ((4 * B) ^ (-s) / s) := by
          rw [Finset.sum_add_distrib, sum_sameGroup, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
  have hpot : ∑ j, ∑ k ∈ Finset.univ.filter (· ≠ j),
      KineticRiesz.rieszPotential s ((grpConfig C P w 0 j).1 - (grpConfig C P w 0 k).1) ≤
        ((m * n : ℕ) : ℝ) * (m * (E₀ / c) + ((m * n : ℕ) : ℝ) * ((4 * B) ^ (-s) / s)) := by
    calc _ ≤ ∑ _j : Fin (m * n), (m * (E₀ / c) + ((m * n : ℕ) : ℝ) * ((4 * B) ^ (-s) / s)) :=
          Finset.sum_le_sum fun j _ => hrow j
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hkin : ∑ j, ‖(grpConfig C P w 0 j).2‖ ^ 2 / 2 ≤ ((m * n : ℕ) : ℝ) * (V ^ 2 / 2) := by
    calc _ ≤ ∑ _j : Fin (m * n), V ^ 2 / 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [hZ]
          have h := hvel (e j).2 (e j).1
          have : ‖P (e j).2 + (X (e j).2 (e j).1).2‖ ^ 2 ≤ V ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h 2
          simp only
          linarith
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcpot : c / 2 * ∑ j, ∑ k ∈ Finset.univ.filter (· ≠ j),
      KineticRiesz.rieszPotential s ((grpConfig C P w 0 j).1 - (grpConfig C P w 0 k).1) ≤
      c / 2 * (((m * n : ℕ) : ℝ) * (m * (E₀ / c) + ((m * n : ℕ) : ℝ) * ((4 * B) ^ (-s) / s))) :=
    mul_le_mul_of_nonneg_left hpot (by positivity)
  have hcE : c / 2 * (((m * n : ℕ) : ℝ) * (m * (E₀ / c) + ((m * n : ℕ) : ℝ) * ((4 * B) ^ (-s) / s))) =
      ((m * n : ℕ) : ℝ) * ((m * E₀ + c * ((m * n : ℕ) : ℝ) * ((4 * B) ^ (-s) / s)) / 2) := by
    field_simp
  unfold groupEnergy
  rw [hcE] at hcpot
  nlinarith [hkin, hcpot]

/-- Almost-sure properties of the central law from a deterministic step. -/
theorem ae_centralLaw_of {m n : ℕ} (cp : Measure (Pos d × Pos d)) (θ : Measure (Config d m))
    [SigmaFinite cp] [SigmaFinite θ]
    (allowed : (Fin n → Pos d) → (Fin n → Pos d) → Prop)
    (Q : (Fin n → Pos d) → (Fin n → Pos d) → Prop)
    (hQm : MeasurableSet {ω : Fin n → (Pos d × Pos d) × Config d m |
      Q (fun i => (ω i).1.1) (fun i => (ω i).1.2)})
    (hQ : ∀ C P, allowed C P → Q C P)
    (K : Set (Config d m)) (hθ : ∀ᵐ X ∂θ, X ∈ K)
    (W : Config d m → ℝ → Config d m) (hW0 : ∀ X, W X 0 = X)
    (p : Config d (m * n) → Prop) (hp : MeasurableSet {Z | p Z})
    (hdet : ∀ (C P : Fin n → Pos d) (X : Fin n → Config d m), Q C P → (∀ i, X i ∈ K) →
      p (grpConfig C P (fun i => W (X i)) 0)) :
    ∀ᵐ Z ∂(centralLaw cp θ allowed W), p Z := by
  set μ := Measure.pi fun _ : Fin n => cp.prod θ
  set A := {ω : Fin n → (Pos d × Pos d) × Config d m |
    allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)}
  set g := fun ω : Fin n → (Pos d × Pos d) × Config d m =>
    grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => W (ω i).2) 0
  have hg_eq : g = fun ω k => ((ω (finProdFinEquiv.symm k).2).1.1 + (0 : ℝ) • (ω (finProdFinEquiv.symm k).2).1.2 +
      ((ω (finProdFinEquiv.symm k).2).2 (finProdFinEquiv.symm k).1).1,
      (ω (finProdFinEquiv.symm k).2).1.2 + ((ω (finProdFinEquiv.symm k).2).2 (finProdFinEquiv.symm k).1).2) := by
    funext ω k
    simp [g, grpConfig, hW0]
  have hgm : Measurable g := by
    rw [hg_eq]
    refine Measurable.of_eval fun k => ?_
    refine Measurable.prodMk ?_ ?_
    · fun_prop
    · fun_prop
  have hK : ∀ᵐ ω ∂μ, ∀ i, (ω i).2 ∈ K := by
    rw [ae_all_iff]
    intro i
    have h2 : ∀ᵐ x ∂(cp.prod θ), x.2 ∈ K := (Measure.quasiMeasurePreserving_snd).ae hθ
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => cp.prod θ) (i := i)).eventually h2
  have hKc : ∀ᵐ ω ∂μ[|A], ∀ i, (ω i).2 ∈ K := cond_absolutelyContinuous.ae_le hK
  have hQc : ∀ᵐ ω ∂μ[|A], Q (fun i => (ω i).1.1) (fun i => (ω i).1.2) := by
    have : A ∩ {ω | Q (fun i => (ω i).1.1) (fun i => (ω i).1.2)}ᶜ = ∅ := by
      ext ω
      simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
        not_not, A]
      exact hQ _ _
    have h' : {ω | ¬Q (fun i => (ω i).1.1) (fun i => (ω i).1.2)} =
        {ω : Fin n → (Pos d × Pos d) × Config d m | Q (fun i => (ω i).1.1) (fun i => (ω i).1.2)}ᶜ := rfl
    rw [ae_iff, h', cond_apply' hQm.compl, this, measure_empty, mul_zero]
  unfold centralLaw
  rw [ae_map_iff hgm.aemeasurable hp]
  filter_upwards [hKc, hQc] with ω hωK hωQ
  exact hdet _ _ (fun i => (ω i).2) hωQ hωK

/-- The rate `x^{-H} √(a + b x^{e}) → 0` for `e < 2H`. -/
theorem tendsto_rate {H e a b : ℝ} (hH : 0 < H) (heH : e / 2 < H) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    Tendsto (fun x : ℝ => x ^ (-H) * Real.sqrt (a + b * x ^ e)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.sqrt a * x ^ (-H) + Real.sqrt b * x ^ (e / 2 - H)) atTop (𝓝 0) := by
    have t1 := (tendsto_rpow_neg_atTop hH).const_mul (Real.sqrt a)
    have t2 := (tendsto_rpow_neg_atTop (show 0 < H - e / 2 by linarith)).const_mul (Real.sqrt b)
    rw [mul_zero] at t1 t2
    have := t1.add t2
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [show e / 2 - H = -(H - e / 2) by ring]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact mul_nonneg (Real.rpow_nonneg hx.le _) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have hy : (x ^ (e / 2)) ^ 2 = x ^ e := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    have hsq : Real.sqrt (a + b * x ^ e) ≤ Real.sqrt a + Real.sqrt b * x ^ (e / 2) := by
      rw [Real.sqrt_le_left (by positivity)]
      have hab : (Real.sqrt a + Real.sqrt b * x ^ (e / 2)) ^ 2 =
          a + b * x ^ e + 2 * Real.sqrt a * Real.sqrt b * x ^ (e / 2) := by
        rw [← hy]
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
      rw [hab]
      have : 0 ≤ 2 * Real.sqrt a * Real.sqrt b * x ^ (e / 2) := by positivity
      linarith
    have hxH : 0 ≤ x ^ (-H) := Real.rpow_nonneg hx.le _
    calc x ^ (-H) * Real.sqrt (a + b * x ^ e) ≤ x ^ (-H) * (Real.sqrt a + Real.sqrt b * x ^ (e / 2)) :=
          mul_le_mul_of_nonneg_left hsq hxH
      _ = Real.sqrt a * x ^ (-H) + Real.sqrt b * x ^ (e / 2 - H) := by
          rw [Real.rpow_sub hx, Real.rpow_neg hx.le]
          field_simp

end KineticRiesz.Impl.LaneG.Failure
