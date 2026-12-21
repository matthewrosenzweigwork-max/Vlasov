module

public import KineticRiesz.Impl.LaneE.CriterionInterval
public import KineticRiesz.Impl.LaneE.CriterionDecay
public import KineticRiesz.Impl.LaneE.CriterionC4
public import KineticRiesz.Impl.LaneE.CriterionNormalizationTV

/-!
# prop:criterion, #interval (l.1031-1046): the event bound tends to zero on `[a, a+h]`, `A h ≤ 1`

`interval_bound` is applied to the time-shifted data `f(a+·)`, `Q_{N,m}(a+·, ·)` and the truncated flows from time `a`.
This gives, for every `m ≥ 1`,
`P_a(E_N) ≤ e^{3m+1}(∫_0^T E_t E_{N,m} + P_{a+h_N}(A_N) + ε⁻¹ ∫_0^T E_t G_N)` (`interval_bound_N`). We let `N → ∞`
and then `m → ∞` (`interval_tendsto`). Consumer: #induction.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneE.Criterion

variable {d N : ℕ}

attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos
  isAddHaarMeasure_volume_phase isAddHaarMeasure_volume_config isAddHaarMeasure_volume_rconfig

/-- Truncated flows started at time `a`, re-indexed to start at `0` and frozen outside `[0, T-a]`. -/
theorem exists_shifted_flows (c : ℝ) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hKb : KernelBounds s CK K) (hs : 0 ≤ s) {T a : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) :
    ∃ Y : ℕ → ℝ → Config d N → Config d N, (∀ n W, Y n 0 W = W) ∧
      (∀ n W, ∀ t ∈ Icc (0 : ℝ) (T - a), HasDerivWithinAt (fun u => Y n u W)
        (pairField c (truncK ((n : ℝ) + 1) K) (Y n t W)) (Icc 0 (T - a)) t) ∧
      (∀ n, ∀ t ∈ Icc (0 : ℝ) (T - a), MeasurePreserving (Y n t) volume volume) ∧
      (∀ n, Continuous fun p : ℝ × Config d N => Y n p.1 p.2) := by
  have hH : 0 ≤ T - a := sub_nonneg.2 haT
  have hT : 0 ≤ T := ha.trans haT
  have hR1 : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n => by
    have := n.cast_nonneg (α := ℝ); linarith
  have hex := fun n : ℕ => exists_truncFlow (d := d) (N := N) c (hR1 n) hK2 hKb hs hT
  choose X hX using hex
  have haI : a ∈ Icc (0 : ℝ) T := ⟨ha, haT⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) (T - a), a + t ∈ Icc a T := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpm : ∀ t : ℝ, a + (projIcc 0 (T - a) hH t : ℝ) ∈ Icc a T := fun t =>
    hmem _ (projIcc 0 (T - a) hH t).2
  refine ⟨fun n t W => X n a (a + projIcc 0 (T - a) hH t) W, fun n W => ?_, fun n W t ht => ?_,
    fun n t ht => ?_, fun n => ?_⟩
  · simp only [projIcc_left, add_zero]
    exact (hX n a haI).1 W
  · have hd := (hX n a haI).2.2.1 W (a + t) (hmem t ht)
    have hcomp := hd.scomp t ((hasDerivWithinAt_id t (Icc (0 : ℝ) (T - a))).const_add a)
      (fun u hu => hmem u hu)
    rw [one_smul] at hcomp
    have hpt : ((projIcc 0 (T - a) hH t : Icc (0 : ℝ) (T - a)) : ℝ) = t := by
      simp only [projIcc_of_mem hH ht]
    show HasDerivWithinAt (fun u => X n a (a + (projIcc 0 (T - a) hH u : ℝ)) W)
      (pairField c (truncK ((n : ℝ) + 1) K) (X n a (a + (projIcc 0 (T - a) hH t : ℝ)) W))
      (Icc 0 (T - a)) t
    rw [hpt]
    refine hcomp.congr (fun u hu => ?_) ?_
    · simp only [Function.comp, id, projIcc_of_mem hH hu]
    · simp only [Function.comp, id, projIcc_of_mem hH ht]
  · simp only [projIcc_of_mem hH ht]
    exact ((hX n a haI).2.2.2 (a + t) (hmem t ht)).2.2
  · obtain ⟨L₀, hL₀⟩ := exists_lipschitz_truncK hK2 hKb hs (hR1 n)
    obtain ⟨L, hL⟩ := pairField_truncK_lipschitz (N := N) c hL₀
    have hj := continuousOn_flow_prod hL ((hX n a haI).2.1) ((hX n a haI).2.2.1) ((hX n a haI).1)
    have hm : Continuous fun p : ℝ × Config d N =>
        (a + ((projIcc 0 (T - a) hH p.1 : Icc (0 : ℝ) (T - a)) : ℝ), p.2) :=
      (continuous_const.add (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst))).prodMk
        continuous_snd
    exact hj.comp_continuous hm fun p => ⟨hpm p.1, mem_univ _⟩

theorem locallyLipschitzOn_shift {T a : ℝ} {Q : ℝ → Config d N → ℝ}
    (hQ : LocallyLipschitzOn (Icc 0 T ×ˢ univ) (fun p : ℝ × Config d N => Q p.1 p.2)) (ha : 0 ≤ a) :
    LocallyLipschitzOn (Icc 0 (T - a) ×ˢ univ) (fun p : ℝ × Config d N => Q (a + p.1) p.2) := by
  set τ : ℝ × Config d N → ℝ × Config d N := fun p => (a + p.1, p.2) with hτ
  have hτL : LipschitzWith 1 τ := LipschitzWith.of_dist_le_mul fun p q => by
    simp only [hτ, Prod.dist_eq, dist_add_left, NNReal.coe_one, one_mul, le_refl]
  have hmaps : MapsTo τ (Icc 0 (T - a) ×ˢ univ) (Icc 0 T ×ˢ univ) := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  intro x hx
  obtain ⟨K, t, ht, hL⟩ := hQ (hmaps hx)
  refine ⟨K, τ ⁻¹' t, ?_, ?_⟩
  · exact (hτL.continuous.continuousWithinAt.tendsto_nhdsWithin hmaps) ht
  · have := hL.comp hτL.lipschitzOnWith (mapsTo_preimage τ t)
    rw [mul_one] at this
    exact this

theorem logDerivAlong_shift (F : Config d N → Config d N) (Q : ℝ → Config d N → ℝ) (a t : ℝ)
    (Z : Config d N) :
    logDerivAlong F (fun t Z => Q (a + t) Z) t Z = logDerivAlong F Q (a + t) Z := by
  rw [logDerivAlong_eq_div, logDerivAlong_eq_div]
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun q : ℝ × Config d N => Q q.1 q.2)
    (x := (t, Z)) ((a, 0) : ℝ × Config d N)
  have hfun : (fun p : ℝ × Config d N => Q (a + p.1) p.2) =
      fun p => Q (p + ((a, 0) : ℝ × Config d N)).1 (p + ((a, 0) : ℝ × Config d N)).2 := by
    funext p; simp only [Prod.fst_add, Prod.snd_add, add_zero, add_comm a]
  rw [hfun, h2]
  simp only [Prod.mk_add_mk, add_zero, add_comm t a]

theorem setLIntegral_Icc_shift (φ : ℝ → ℝ≥0∞) (a h : ℝ) :
    ∫⁻ t in Icc (0 : ℝ) h, φ (a + t) = ∫⁻ t in Icc a (a + h), φ t := by
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
    ← lintegral_add_left_eq_self (μ := volume) ((Icc a (a + h)).indicator φ) a]
  refine lintegral_congr fun t => ?_
  have hiff : a + t ∈ Icc a (a + h) ↔ t ∈ Icc 0 h := by
    simp only [mem_Icc]
    constructor <;> intro hh <;> constructor <;> linarith [hh.1, hh.2]
  simp only [indicator_apply, hiff]

theorem lintegral_mul_prodDensity {g : Phase d → ℝ} (hg : IsProbDensity g) (hgc : Continuous g)
    (φ : Config d N → ℝ≥0∞) :
    ∫⁻ Z, φ Z * ENNReal.ofReal (prodDensity g Z) = ∫⁻ Z, φ Z ∂(prodLaw g N) := by
  have hm : Measurable fun Z : Config d N => ENNReal.ofReal (prodDensity g Z) :=
    ENNReal.measurable_ofReal.comp
      (continuous_finset_prod _ fun i _ => hgc.comp (continuous_apply i)).measurable
  rw [prodLaw_eq_withDensity hg, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply, mul_comm]

/-- One interval for fixed `N` and `m`, in the frozen data: the event of `interval_bound` for the flow started at
time `a` (with law `P_a`) has `P_a`-measure at most `e^{3m+1}(∫_0^T E_t E + P_{a+b}(A) + ε⁻¹ ∫_0^T E_t G)`. -/
theorem interval_bound_N (hd : 2 ≤ d) {K : Pos d → Pos d} {s CK : ℝ} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hs : 0 ≤ s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) {T : ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (c : ℝ) (Qn : ℝ → Config d N → ℝ)
    (hQL : LocallyLipschitzOn (Icc 0 T ×ˢ univ) (fun p : ℝ × Config d N => Qn p.1 p.2)) {m : ℝ}
    (hQb : ∀ t ∈ Icc (0 : ℝ) T, ∀ Z, Real.exp (-m) * prodDensity (f t) Z ≤ Qn t Z ∧
      Qn t Z ≤ Real.exp m * prodDensity (f t) Z)
    {α a b : ℝ} (hα : 0 ≤ α) (ha : 0 ≤ a) (hb0 : 0 ≤ b) (habT : a + b ≤ T) (hαb : α * b ≤ m)
    (An : Set (Config d N)) (hAn : MeasurableSet An) (G : ℝ × Config d N → ℝ) (hG : Measurable G)
    {ε : ℝ≥0∞} (hε0 : ε ≠ 0) (hεt : ε ≠ ∞) :
    prodLaw (f a) N {W | ¬ SurvivesOn (pairField c K) b W ∨ ∃ z, IsCFSolution (pairField c K) b W z ∧
        (z b ∈ An ∨ ε ≤ ∫⁻ t in Icc (0 : ℝ) b, ENNReal.ofReal (G (a + t, z t)))} ≤
      ENNReal.ofReal (Real.exp (3 * m + 1)) *
        ((∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z, ENNReal.ofReal (|logDerivAlong (pairField c K) Qn t Z| - α)
            ∂(prodLaw (f t) N)) +
          prodLaw (f (a + b)) N An +
          ε⁻¹ * ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z, ENNReal.ofReal (G (t, Z)) ∂(prodLaw (f t) N)) := by
  have haT : a ≤ T := by linarith
  have hH : 0 ≤ T - a := sub_nonneg.2 haT
  have hmemT : ∀ t ∈ Icc (0 : ℝ) (T - a), a + t ∈ Icc (0 : ℝ) T := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hft : ∀ t ∈ Icc (0 : ℝ) T, IsProbDensity (f t) := fun t ht =>
    isProbDensity_of_continuous (hsol.regular t ht).1.continuous (hsol.nonneg t ht)
      (densMeas_isProbabilityMeasure_of_sol hf₀ hsol ht)
  have hfc : ∀ t ∈ Icc (0 : ℝ) T, Continuous (f t) := fun t ht => (hsol.regular t ht).1.continuous
  obtain ⟨Y, hY0, hYd, hYmp, hYc⟩ := exists_shifted_flows (N := N) c hK2 hKb hs ha haT
  have hρm : ∀ t ∈ Icc (0 : ℝ) (T - a),
      Measurable (fun Z : Config d N => prodDensity (f (a + t)) Z) := fun t ht => by
    simp only [prodDensity]
    exact (continuous_finset_prod _ fun i _ => (hfc _ (hmemT t ht)).comp (continuous_apply i)).measurable
  have hρ0 : ∀ t ∈ Icc (0 : ℝ) (T - a), ∀ Z : Config d N, 0 ≤ prodDensity (f (a + t)) Z :=
    fun t ht Z => Finset.prod_nonneg fun i _ => hsol.nonneg _ (hmemT t ht) _
  have hdecay : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) (T - a), ∀ Z : Config d N,
      η ≤ prodDensity (f (a + t)) Z → ‖Z‖ ≤ M := fun η hη => by
    obtain ⟨M, hM⟩ := exists_norm_le_of_prodDensity_ge (N := N) hw hsol η hη
    exact ⟨max M 0, fun t ht Z hZ => (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i =>
      (hM _ (hmemT t ht) Z hZ i).trans (le_max_left _ _)⟩
  have hb : b ∈ Icc (0 : ℝ) (T - a) := ⟨hb0, by linarith⟩
  have key := interval_bound hd c hK2 hKb hs hH Y hY0 hYd hYmp hYc (fun t Z => Qn (a + t) Z)
    (locallyLipschitzOn_shift hQL ha) (fun t Z => prodDensity (f (a + t)) Z) hρm hρ0
    (fun t ht Z => hQb (a + t) (hmemT t ht) Z) hdecay hα hb hαb An hAn
    (fun p => G (a + p.1, p.2)) (hG.comp ((measurable_const.add measurable_fst).prodMk measurable_snd))
    hε0 hεt
  have hP : prodLaw (f a) N =
      volume.withDensity fun Z => ENNReal.ofReal (prodDensity (f (a + 0)) Z) := by
    rw [add_zero]; exact prodLaw_eq_withDensity (hft a ⟨ha, haT⟩) N
  rw [hP]
  refine key.trans ?_
  have hsubT : Icc a (a + b) ⊆ Icc (0 : ℝ) T := Icc_subset_Icc ha habT
  have hE : (∫⁻ t in Icc (0 : ℝ) b, ∫⁻ Z,
      ENNReal.ofReal (|logDerivAlong (pairField c K) (fun t Z => Qn (a + t) Z) t Z| - α) *
        ENNReal.ofReal (prodDensity (f (a + t)) Z)) ≤
      ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z, ENNReal.ofReal (|logDerivAlong (pairField c K) Qn t Z| - α)
        ∂(prodLaw (f t) N) := by
    calc _ = ∫⁻ t in Icc (0 : ℝ) b, (fun u => ∫⁻ Z, ENNReal.ofReal
            (|logDerivAlong (pairField c K) Qn u Z| - α) ∂(prodLaw (f u) N)) (a + t) :=
          setLIntegral_congr_fun measurableSet_Icc fun t ht => by
            simp_rw [logDerivAlong_shift]
            exact lintegral_mul_prodDensity (hft _ (hmemT t ⟨ht.1, ht.2.trans hb.2⟩))
              (hfc _ (hmemT t ⟨ht.1, ht.2.trans hb.2⟩)) _
      _ = _ := setLIntegral_Icc_shift (fun u => ∫⁻ Z, ENNReal.ofReal
            (|logDerivAlong (pairField c K) Qn u Z| - α) ∂(prodLaw (f u) N)) a b
      _ ≤ _ := lintegral_mono_set hsubT
  have hA : ∫⁻ Z in An, ENNReal.ofReal (prodDensity (f (a + b)) Z) = prodLaw (f (a + b)) N An := by
    rw [prodLaw_eq_withDensity (hft _ ⟨by linarith, habT⟩), withDensity_apply _ hAn]
  have hG' : (∫⁻ t in Icc (0 : ℝ) b, ∫⁻ Z, ENNReal.ofReal (G (a + (t, Z).1, (t, Z).2)) *
        ENNReal.ofReal (prodDensity (f (a + t)) Z)) ≤
      ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z, ENNReal.ofReal (G (t, Z)) ∂(prodLaw (f t) N) := by
    calc _ = ∫⁻ t in Icc (0 : ℝ) b, (fun u => ∫⁻ Z, ENNReal.ofReal (G (u, Z)) ∂(prodLaw (f u) N))
            (a + t) :=
          setLIntegral_congr_fun measurableSet_Icc fun t ht =>
            lintegral_mul_prodDensity (hft _ (hmemT t ⟨ht.1, ht.2.trans hb.2⟩))
              (hfc _ (hmemT t ⟨ht.1, ht.2.trans hb.2⟩)) _
      _ = _ := setLIntegral_Icc_shift
            (fun u => ∫⁻ Z, ENNReal.ofReal (G (u, Z)) ∂(prodLaw (f u) N)) a b
      _ ≤ _ := lintegral_mono_set hsubT
  rw [hA]
  gcongr

/-- **#interval** (l.1031-1046): on `[a, a + h]` with `A h ≤ 1`, the event (breakdown by `a + h_N`, arrival in
`A_N`, or `∫ G_N ≥ ε`) has `P_a`-probability tending to zero (first `N → ∞`, then `m → ∞`). -/
theorem interval_tendsto (hd : 2 ≤ d) {K : Pos d → Pos d} {s CK : ℝ} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hs : 0 ≤ s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf₀ : IsLengthAdmissible w f₀) {T : ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (c : ℕ → ℝ) {A B : ℝ} (hA1 : 1 ≤ A) (hB1 : 1 ≤ B)
    (hstats : ∀ m : ℕ, 1 ≤ m → ∃ Qm : (N : ℕ) → ℝ → Config d N → ℝ,
      (∀ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ Z, 0 ≤ Qm N t Z) ∧
      (∀ N, LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ univ) (fun p : ℝ × Config d N => Qm N p.1 p.2)) ∧
      (∀ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ Z, Real.exp (-(m : ℝ)) * prodDensity (f t) Z ≤ Qm N t Z ∧
        Qm N t Z ≤ Real.exp (m : ℝ) * prodDensity (f t) Z) ∧
      limsup (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z,
          ENNReal.ofReal (|logDerivAlong (pairField (c N) K) (Qm N) t Z| - A * m)
            ∂(prodLaw (f t) N)) atTop ≤ ENNReal.ofReal (B * Real.exp (-6 * (m : ℝ))))
    {a h : ℝ} (ha : 0 ≤ a) (hahT : a + h ≤ T) (hAh : A * h ≤ 1) (hN : ℕ → ℝ)
    (hhN : ∀ N, hN N ∈ Icc (0 : ℝ) h) (An : (N : ℕ) → Set (Config d N))
    (hAn : ∀ N, MeasurableSet (An N))
    (hAn0 : Tendsto (fun N => prodLaw (f (a + hN N)) N (An N)) atTop (𝓝 0))
    (G : (N : ℕ) → ℝ × Config d N → ℝ) (hG : ∀ N, Measurable (G N))
    (hG0 : Tendsto (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z, ENNReal.ofReal (G N (t, Z))
      ∂(prodLaw (f t) N)) atTop (𝓝 0))
    {ε : ℝ≥0∞} (hε0 : ε ≠ 0) (hεt : ε ≠ ∞) :
    Tendsto (fun N => prodLaw (f a) N {W | ¬ SurvivesOn (pairField (c N) K) (hN N) W ∨
      ∃ z, IsCFSolution (pairField (c N) K) (hN N) W z ∧ (z (hN N) ∈ An N ∨
        ε ≤ ∫⁻ t in Icc (0 : ℝ) (hN N), ENNReal.ofReal (G N (a + t, z t)))}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  set g : ℕ → ℝ := fun m => (2 * B + 1) * Real.exp 1 * Real.exp (-3) ^ m with hg
  have hglim : Tendsto (fun m => ENNReal.ofReal (g m)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => Real.exp (-3) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num))
    have h2 := (h1.const_mul ((2 * B + 1) * Real.exp 1))
    rw [mul_zero] at h2
    have h3 := ENNReal.tendsto_ofReal h2
    rwa [ENNReal.ofReal_zero] at h3
  obtain ⟨m, hmδ, hm1⟩ := ((hglim.eventually (eventually_lt_nhds hδ)).and
    (eventually_ge_atTop 1)).exists
  obtain ⟨Qm, -, hQL, hQb, hlimsup⟩ := hstats m hm1
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have he6 : 0 < Real.exp (-6 * (m : ℝ)) := Real.exp_pos _
  have hlt : ENNReal.ofReal (B * Real.exp (-6 * (m : ℝ))) <
      ENNReal.ofReal (2 * B * Real.exp (-6 * (m : ℝ))) :=
    (ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by nlinarith, by positivity⟩)
  have hSE := eventually_lt_of_limsup_lt (hlimsup.trans_lt hlt)
  have hrest : Tendsto (fun N => prodLaw (f (a + hN N)) N (An N) +
      ε⁻¹ * ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z, ENNReal.ofReal (G N (t, Z)) ∂(prodLaw (f t) N))
      atTop (𝓝 0) := by
    have := hAn0.add (ENNReal.Tendsto.const_mul hG0 (Or.inr (ENNReal.inv_ne_top.2 hε0)))
    simpa only [mul_zero, add_zero] using this
  have hR := hrest.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.2 he6))
  filter_upwards [hSE, hR] with N h1 h2
  have hAhN : A * hN N ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hhN N).2 (by linarith)).trans hAh
  have hαb : A * m * hN N ≤ m := by nlinarith [(hhN N).1]
  have hb := interval_bound_N hd hK2 hKb hs hw hf₀ hsol (c N) (Qm N) (hQL N) (hQb N)
    (α := A * m) (a := a) (b := hN N) (by positivity) ha (hhN N).1
    (by linarith [(hhN N).2]) hαb (An N) (hAn N) (G N) (hG N) hε0 hεt
  have E : Real.exp (3 * (m : ℝ) + 1) * Real.exp (-6 * (m : ℝ)) = Real.exp 1 * Real.exp (-3) ^ m := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc _ ≤ _ := hb
    _ ≤ ENNReal.ofReal (Real.exp (3 * (m : ℝ) + 1)) *
        (ENNReal.ofReal (2 * B * Real.exp (-6 * (m : ℝ))) + ENNReal.ofReal (Real.exp (-6 * (m : ℝ)))) := by
      rw [add_assoc]
      gcongr
    _ = ENNReal.ofReal (g m) := by
      rw [← ENNReal.ofReal_add (by positivity) he6.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      calc Real.exp (3 * (m : ℝ) + 1) * (2 * B * Real.exp (-6 * (m : ℝ)) + Real.exp (-6 * (m : ℝ)))
          = (2 * B + 1) * (Real.exp (3 * (m : ℝ) + 1) * Real.exp (-6 * (m : ℝ))) := by ring
        _ = g m := by rw [E, hg]; ring
    _ ≤ δ := hmδ.le

end KineticRiesz.Impl.LaneE.Criterion
