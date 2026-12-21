module

public import KineticRiesz.Impl.LaneD.TriMixK
public import KineticRiesz.Impl.LaneG.FailEntI4KPos
public import KineticRiesz.Impl.LaneG.FailEntUpperV2
public import KineticRiesz.Impl.LaneG.FailEntInternalSmall
public import KineticRiesz.Impl.LaneG.FailEntSupport
public import KineticRiesz.Impl.LaneC.FailIII.Fiii4Pos
public import KineticRiesz.Impl.LaneD.TriFiv2

/-!
# th:failure (iv), node Fiv2: the upper half of I4-J+ over the whole `s > 0` range

Source sec:jointentropy l.6434-6469 (upper half): `H(Q°_N | (f°)^{⊗N}) ≤ ((m-1)/m (d/s - 1) + ε) N log N`
eventually. Route (LANES 58): F's staged `klDiv_failLaw_le_of_Fiii4pos_v2` (FailEntUpperV2, carrier
form `KL ≤ log (G · (K / bᴺ) / N!)`), with
* `hpos` discharged by C's staged Fiii4-pos v2 export `fiii4_pos d s δ` (R212; provenance C);
* `K` the Lebesgue constant of `failMix`: F's `exists_failMix_le_pair` (pairs, provenance F) and D's
  `exists_failMix_le_triple` (triples, TriMixK);
* the carrier `T` of `failMix` built from `grpSep (4B)`, `B = N^{-D}`, which carries the central law
  (F's `centralLaw_grpSep_compl`; allowed centres are `8B`-separated, internal positions are
  `O(N^{-1/s}) = o(B)` since `D < 1/s`: F's `internal_ae_small_of_isFailData` with D's `i1pos` for pairs,
  the compact support of `χ` for triples), transported to both endpoints (`endSet`, `phaseMap`);
  F's `card_filter_comp_mem_le` gives `G = 4 (n mᵐ)ⁿ` permutations;
* the rate `eventually_upper_rate`: `log (G K / bᴺ / N!) ≤ ((m-1)/m (d/s-1) + ε) N log N`.

`klDiv_failLaw_le_pos` carries the two Fiii4-pos v2 `d = 1` guards `hreg`, `hdisp` verbatim (the
th:failure `d = 1` provider's `δ` carries them, from D's `exists_isFailData_reg_disp_one`); no other
premise beyond the range and `IsFailData`. UNCONDITIONAL otherwise.

Author D (LANES 58; reviewer B). Consumer: Fiv6 (I4-J+ assembly, upper half).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.TriEnt

open MeasureTheory Set Filter Real InformationTheory ProbabilityTheory KineticRiesz
  KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal Nat Finset

variable {d : ℕ}

/-! ### The rate -/

/-- The real-analysis step of the upper half. -/
theorem eventually_upper_rate {m : ℕ} (hm : 1 ≤ m) {s A ε : ℝ} (hε : 0 < ε) (X : ℕ → ℝ)
    (hX0 : ∀ᶠ n : ℕ in atTop, 0 < X n)
    (hX : ∀ᶠ n : ℕ in atTop,
      log (X n) ≤ n * (A + ((m : ℝ) - 1) * ((d : ℝ) / s) * log ((m * n : ℕ) : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      log ((((4 * (n * m ^ m) ^ n : ℕ) : ℝ)) * X n / (((m * n) ! : ℕ) : ℝ)) ≤
        (((m : ℝ) - 1) / m * ((d : ℝ) / s - 1) + ε) *
          (((m * n : ℕ) : ℝ) * log ((m * n : ℕ) : ℝ)) := by
  set C : ℝ := log 4 + m * log m + |A| + m with hC
  have hlogn : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlogn.eventually_ge_atTop (C / ε), eventually_ge_atTop 1, hX0, hX]
    with n hn hn1 hXp hXn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hmn : 1 ≤ m * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hN : ((m * n : ℕ) : ℝ) = m * n := by push_cast; ring
  set L := log ((m * n : ℕ) : ℝ) with hL
  have hLn : log n ≤ L := by
    rw [hL]; exact log_le_log hn0 (by exact_mod_cast Nat.le_mul_of_pos_left n (by omega))
  have hlogm : 0 ≤ log (m : ℝ) := log_nonneg (by exact_mod_cast hm)
  have hG : log (((4 * (n * m ^ m) ^ n : ℕ) : ℝ)) = log 4 + n * (log n + m * log m) := by
    push_cast
    rw [log_mul (by norm_num) (by positivity), log_pow, log_mul hn0.ne' (by positivity), log_pow]
  have hfac := le_log_factorial (m * n)
  have hpos4 : (0 : ℝ) < ((4 * (n * m ^ m) ^ n : ℕ) : ℝ) := by
    have : 0 < 4 * (n * m ^ m) ^ n := by positivity
    exact_mod_cast this
  rw [log_div (mul_pos hpos4 hXp).ne' (by exact_mod_cast (m * n).factorial_pos.ne'),
    log_mul hpos4.ne' hXp.ne', hG]
  rw [← hL] at hfac
  rw [hN] at hfac ⊢
  have hL0 : 0 ≤ L := by
    rw [hL]; exact log_nonneg (by exact_mod_cast hmn)
  have hCε : C ≤ ε * L := by
    have := (div_le_iff₀ hε).1 (hn.trans hLn)
    linarith
  have hl4 : (0 : ℝ) ≤ log 4 := log_nonneg (by norm_num)
  have hC0 : log 4 ≤ n * log 4 := by
    have : (0 : ℝ) ≤ ((n : ℝ) - 1) * log 4 := mul_nonneg (by linarith [(by exact_mod_cast hn1 : (1 : ℝ) ≤ n)]) hl4
    linarith
  have hA := mul_le_mul_of_nonneg_left (le_abs_self A) hn0.le
  have e1 : (n : ℝ) * (log 4 + m * log m + |A| + m) ≤ n * (ε * L) := by
    rw [← hC]; exact mul_le_mul_of_nonneg_left hCε hn0.le
  have e2 : ((m : ℝ) - 1) / m * ((d : ℝ) / s - 1) * (m * n * L) =
      ((m : ℝ) - 1) * ((d : ℝ) / s) * n * L - ((m : ℝ) - 1) * n * L := by
    field_simp
  have e3 : ε * n * L ≤ ε * (m * n * L) := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h0 : 0 ≤ ε * n * L := mul_nonneg (mul_nonneg hε.le hn0.le) hL0
    nlinarith
  have e4 : (n : ℝ) * log n ≤ n * L := mul_le_mul_of_nonneg_left hLn hn0.le
  rw [add_mul, e2]
  have hXn' : log (X n) ≤ n * A + ((m : ℝ) - 1) * ((d : ℝ) / s) * n * L := by
    have : (n : ℝ) * (A + ((m : ℝ) - 1) * ((d : ℝ) / s) * L) =
        n * A + ((m : ℝ) - 1) * ((d : ℝ) / s) * n * L := by ring
    linarith
  have hexp : (n : ℝ) * (log n + m * log m) = n * log n + n * (m * log m) := by ring
  have hexp2 : (n : ℝ) * (log 4 + m * log m + |A| + m) =
      n * log 4 + n * (m * log m) + n * |A| + m * n := by ring
  have hexp3 : (n : ℝ) * (ε * L) = ε * n * L := by ring
  have hexp4 : ((m : ℝ) - 1) * n * L = m * n * L - n * L := by ring
  linarith

/-- `2 R / N^{1/s} < N^{-D}` eventually, for `D < 1/s`. -/
theorem eventually_two_mul_div_lt_sepB {m : ℕ} (hm : 1 ≤ m) {s D R : ℝ}
    (hD : D < 1 / s) (hR : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop, 2 * (R / ((m * n : ℕ) : ℝ) ^ (1 / s)) < sepB D (m * n) := by
  have hN : Tendsto (fun n : ℕ => ((m * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by omega)) tendsto_id)
  have hpow : Tendsto (fun x : ℝ => x ^ (-(1 / s - D))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hev := (hpow.comp hN).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * R + 1) by positivity))
  filter_upwards [hev, hN.eventually_gt_atTop 0] with n hn hN0
  simp only [Function.comp] at hn
  set x : ℝ := ((m * n : ℕ) : ℝ) with hx
  unfold sepB
  rw [← hx]
  have h1 : x ^ (-(1 / s - D)) = x ^ D / x ^ (1 / s) := by
    rw [show -(1 / s - D) = D - 1 / s by ring, Real.rpow_sub hN0]
  rw [h1] at hn
  have hb : 0 < x ^ (1 / s) := Real.rpow_pos_of_pos hN0 _
  have ha : 0 < x ^ D := Real.rpow_pos_of_pos hN0 _
  have hab : (2 * R + 1) * x ^ D < x ^ (1 / s) := by
    rw [div_lt_div_iff₀ hb (by positivity)] at hn
    linarith
  rw [Real.rpow_neg hN0.le, mul_div_assoc', div_lt_iff₀ hb]
  calc 2 * R < 2 * R + 1 := by linarith
    _ = (x ^ D)⁻¹ * ((2 * R + 1) * x ^ D) := by field_simp
    _ < (x ^ D)⁻¹ * x ^ (1 / s) := mul_lt_mul_of_pos_left hab (inv_pos.2 ha)

/-! ### The carrier of `failMix` -/

/-- The measurability and carrier parts of `map_exactFlowAt_le_endSet`, without a Lebesgue bound. -/
theorem endSet_carrier {N : ℕ} {s lam h : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (hlam : 0 < lam) (hh : 0 ≤ h) {t : ℝ} (ht : t ∈ Icc (-h) h) {μ : Measure (Config d N)}
    {S : Set (Config d N)} (hSm : MeasurableSet S) (hμS : μ Sᶜ = 0) :
    MeasurableSet (endSet s lam h t S) ∧
      (μ.map (exactFlowAt (odeField s lam) (-h) h t)) (endSet s lam h t S)ᶜ = 0 := by
  classical
  obtain ⟨Φ, hsolm, hΦm, hagree, hinj⟩ := failure_I2_iface d N s lam h hs hlam hh
  have hsolm' : MeasurableSet (solSet d N s lam h) := hsolm
  set E := exactFlowAt (odeField s lam) (-h) h t with hEdef
  have hEpw : E = (solSet d N s lam h).piecewise (Φ t) id :=
    funext (exactFlowAt_eq_piecewise hagree ht)
  have hEm : Measurable E := by rw [hEpw]; exact (hΦm t).piecewise hsolm' measurable_id
  have hEΦ : EqOn E (Φ t) (S ∩ solSet d N s lam h) := fun Z hZ => by
    rw [hEpw, piecewise_eq_of_mem _ _ _ hZ.2]
  have hS1 : S ∩ solSet d N s lam h ⊆ solSet d N s lam h := inter_subset_right
  have hS1m : MeasurableSet (S ∩ solSet d N s lam h) := hSm.inter hsolm'
  obtain ⟨hIm, -⟩ := (hinj t ht).2 _ hS1 hS1m
  have himg : E '' (S ∩ solSet d N s lam h) = Φ t '' (S ∩ solSet d N s lam h) := hEΦ.image_eq
  have hTm : MeasurableSet (endSet s lam h t S) := by
    unfold endSet; rw [← hEdef, himg]; exact hIm.union (hSm.diff hsolm')
  refine ⟨hTm, ?_⟩
  rw [Measure.map_apply hEm hTm.compl]
  refine measure_mono_null (fun Z hZ => Set.mem_compl fun hZS => hZ ?_) hμS
  by_cases hZs : Z ∈ solSet d N s lam h
  · exact Or.inl ⟨Z, ⟨hZS, hZs⟩, rfl⟩
  · refine Or.inr ?_
    have : E Z = Z := by rw [hEpw, piecewise_eq_of_notMem _ _ _ hZs]; rfl
    rw [this]; exact ⟨hZS, hZs⟩

open Classical in
/-- A carrier of `failMix` with at most `4 G` admissible relabellings, from a carrier `S` of the
central law with at most `G`. -/
theorem exists_failMix_carrier (δ : FailData d) {s lam : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (hlam : 0 < lam) (j n : ℕ) {S : Set (Config d (grpSize d * n))} (hSm : MeasurableSet S)
    (hμS : centralLaw (cpLaw δ j) (internalLaw δ s lam (grpSize d * n))
      (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
      (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X) Sᶜ = 0)
    {G : ℕ} (hG : ∀ Y, #{σ : Equiv.Perm (Fin (grpSize d * n)) | Y ∘ σ ∈ S} ≤ G) :
    ∃ T : Set (Config d (grpSize d * n)), MeasurableSet T ∧ failMix δ s j lam n Tᶜ = 0 ∧
      ∀ Z, #{σ : Equiv.Perm (Fin (grpSize d * n)) | Z ∘ σ ∈ T} ≤ 4 * G := by
  set h := stepH δ.H (grpSize d * n) with hhdef
  have hh : 0 ≤ h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have htm : -h ∈ Icc (-h) h := left_mem_Icc.2 (by linarith)
  have htp : h ∈ Icc (-h) h := right_mem_Icc.2 (by linarith)
  obtain ⟨hTm, hTmc⟩ := endSet_carrier hs hlam hh htm hSm hμS
  obtain ⟨hTp', hTpc'⟩ := endSet_carrier hs hlam hh htp hSm hμS
  set Tm := endSet s lam h (-h) S with hTmdef
  set Tp := phaseMap (srcS d).symm ⁻¹' endSet s lam h h S with hTpdef
  have hTp : MeasurableSet Tp := measurable_phaseMap' _ hTp'
  refine ⟨Tm ∪ Tp, hTm.union hTp, ?_, fun Z => ?_⟩
  · have h2 : ((Measure.map (exactFlowAt (odeField s lam) (-h) h h)
        (centralLaw (cpLaw δ j) (internalLaw δ s lam (grpSize d * n))
          (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
          (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X))).map (phaseMap (srcS d)))
          (Tm ∪ Tp)ᶜ = 0 := by
      have hpre : phaseMap (srcS d) ⁻¹' Tpᶜ = (endSet s lam h h S)ᶜ := by
        ext Z; simp [hTpdef, phaseMap_symm_phaseMap]
      refine measure_mono_null (compl_subset_compl.2 subset_union_right) ?_
      rw [Measure.map_apply (measurable_phaseMap' _) hTp.compl, hpre]
      exact hTpc'
    have h1 := measure_mono_null (compl_subset_compl.2 (subset_union_left (t := Tp))) hTmc
    have hfm : failMix δ s j lam n = mixLaw ((centralLaw (cpLaw δ j) (internalLaw δ s lam (grpSize d * n))
          (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
          (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X)).map
            (exactFlowAt (odeField s lam) (-h) h (-h)))
        (((centralLaw (cpLaw δ j) (internalLaw δ s lam (grpSize d * n))
          (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
          (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X)).map
            (exactFlowAt (odeField s lam) (-h) h h)).map (phaseMap (srcS d))) :=
      failMix_eq_map δ hs hlam j n
    rw [hfm]
    simp only [mixLaw, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    rw [h1, h2, add_zero, mul_zero]
  · have h1 := card_filter_comp_mem_endSet_le hs hlam hh htm hG Z
    have h2 := card_filter_comp_mem_endSet_le hs hlam hh htp hG (phaseMap (srcS d).symm Z)
    have hsplit : ({σ : Equiv.Perm (Fin (grpSize d * n)) | Z ∘ σ ∈ Tm ∪ Tp} : Finset _) ⊆
        ({σ : Equiv.Perm (Fin (grpSize d * n)) | Z ∘ σ ∈ Tm} : Finset _) ∪
          ({σ : Equiv.Perm (Fin (grpSize d * n)) | phaseMap (srcS d).symm Z ∘ σ ∈ endSet s lam h h S} :
            Finset _) := by
      intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, mem_union] at hσ ⊢
      rcases hσ with hσ | hσ
      · exact Or.inl hσ
      · right; rw [hTpdef, mem_preimage, phaseMap_comp_perm] at hσ; exact hσ
    calc _ ≤ _ := by convert Finset.card_le_card hsplit
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ 2 * G + 2 * G := add_le_add (by convert h1) (by convert h2)
      _ = 4 * G := by ring

open Classical in
/-- The group-separation carrier has at most `(n mᵐ)ⁿ` relabellings. -/
theorem card_filter_comp_mem_grpSep_le {m n : ℕ} (hm : 0 < m) (r : ℝ) (Y : Config d (m * n)) :
    #{σ : Equiv.Perm (Fin (m * n)) | Y ∘ σ ∈ grpSep d m n r} ≤ (n * m ^ m) ^ n :=
  card_filter_comp_mem_le hm (fun x y : Phase d => ‖x.1 - y.1‖ < r) (fun _ hZ => hZ) Y

/-- The measurable `grpPhase` of the group motions at time `0`. -/
theorem aemeasurable_grpPhase_groupOrbitOf (s c : ℝ) {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure ((Pos d × Pos d) × Config d (grpSize d))) :
    AEMeasurable (grpPhase (fun X : Config d (grpSize d) => groupOrbitOf s c X)) μ := by
  have : grpPhase (fun X : Config d (grpSize d) => groupOrbitOf s c X) =
      fun (ω : (Pos d × Pos d) × Config d (grpSize d)) a => (ω.1.1 + (ω.2 a).1, ω.1.2 + (ω.2 a).2) := by
    funext ω a; simp [grpPhase, groupOrbitOf_zero]
  rw [this]
  exact (by fun_prop : Measurable _).aemeasurable

/-- Internal positions of a triple (`d = 1`) are `O(N^{-1/s})`. -/
theorem triple_internal_ae_small {s lam : ℝ} {δ : FailData d} (hd1 : d = 1) (hlam : 0 < lam)
    (hδ : IsFailData d s δ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ᵐ X ∂(internalLaw δ s lam N), ∀ a, ‖(X a).1‖ ≤ R / (N : ℝ) ^ (1 / s) := by
  have hd : ¬ 2 ≤ d := by omega
  obtain ⟨-, hχ0, -, hχcs⟩ := chi_facts hd1 hδ
  obtain ⟨R₀, hR₀⟩ := hχcs.isCompact.isBounded.exists_norm_le
  set R₁ := max R₀ 0
  refine ⟨lam ^ (1 / s) * (2 * R₁), by positivity, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set μ := (volume : Measure (Config d 2)).withDensity fun Y => ENNReal.ofReal (δ.χ Y)
  set g := fun Y : Config d 2 => castCfg (by simp [grpSize, hd] : 3 = grpSize d)
    (fun a => (((lam / N) ^ (1 / s)) • (meanZeroLift Y a).1, (meanZeroLift Y a).2) : Config d 3)
  have hint : internalLaw δ s lam N = μ.map g := by simp only [internalLaw, hd, dite_false]; rfl
  set P : Set (Config d (grpSize d)) := {X | ∀ a, ‖(X a).1‖ ≤ lam ^ (1 / s) * (2 * R₁) / (N : ℝ) ^ (1 / s)}
  have hPm : MeasurableSet P := by
    have : P = ⋂ a, {X : Config d (grpSize d) | ‖(X a).1‖ ≤ lam ^ (1 / s) * (2 * R₁) / (N : ℝ) ^ (1 / s)} := by
      ext X; simp [P]
    rw [this]
    exact MeasurableSet.iInter fun a =>
      measurableSet_le (measurable_pi_apply a).fst.norm measurable_const
  rw [hint]
  have hgm : Measurable g := (measurable_castCfg _).comp (Measurable.of_eval fun a => by
    have h0 := (measurable_pi_apply a).comp (measurable_meanZeroLift (d := d))
    exact (h0.fst.const_smul ((lam / N) ^ (1 / s))).prodMk h0.snd)
  have hg : AEMeasurable g μ := hgm.aemeasurable
  refine (ae_map_iff hg hPm).2 ?_
  have hsupp : ∀ᵐ Y ∂μ, Y ∈ tsupport δ.χ := by
    have hm : MeasurableSet (tsupport δ.χ)ᶜ := (isClosed_tsupport _).measurableSet.compl
    rw [ae_iff]
    change μ (tsupport δ.χ)ᶜ = 0
    rw [withDensity_apply _ hm]
    refine (setLIntegral_congr_fun hm (fun Y hY => by
      rw [image_eq_zero_of_notMem_tsupport hY, ENNReal.ofReal_zero])).trans ?_
    simp
  filter_upwards [hsupp] with Y hY a
  have hY' := hR₀ Y hY
  have hc : 0 ≤ (lam / N) ^ (1 / s) := Real.rpow_nonneg (div_nonneg hlam.le hN0.le) _
  have hcl : (lam / N) ^ (1 / s) = lam ^ (1 / s) / (N : ℝ) ^ (1 / s) :=
    Real.div_rpow hlam.le hN0.le _
  have hb : ∀ i : Fin 2, ‖(Y i).1‖ ≤ R₁ := fun i =>
    ((norm_fst_le (Y i)).trans (norm_le_pi_norm Y i)).trans (hY'.trans (le_max_left _ _))
  have hm : ‖(meanZeroLift Y (Fin.cast (by simp [grpSize, hd]) a)).1‖ ≤ 2 * R₁ := by
    have hR1 : 0 ≤ R₁ := le_max_right _ _
    generalize Fin.cast _ a = b
    fin_cases b
    · simp [meanZeroLift]; linarith [hb 0]
    · simp [meanZeroLift]; linarith [hb 1]
    · simp only [meanZeroLift]
      simp
      calc ‖-(Y 0).1 - (Y 1).1‖ ≤ ‖(Y 0).1‖ + ‖(Y 1).1‖ := by
            rw [sub_eq_add_neg, ← neg_add]; rw [norm_neg]; exact norm_add_le _ _
        _ ≤ 2 * R₁ := by linarith [hb 0, hb 1]
  show ‖((g Y) a).1‖ ≤ _
  simp only [g, castCfg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  rw [hcl, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)

/-! ### Assembly -/

theorem isProbabilityMeasure_internalLaw_pos {s lam : ℝ} {δ : FailData d} (hs : 0 < s) (hsd : s < d)
    (hδ : IsFailData d s δ) (N : ℕ) : IsProbabilityMeasure (internalLaw δ s lam N) := by
  by_cases hd : 2 ≤ d
  · exact isProbabilityMeasure_internalLaw_pair hd hδ N
  · exact isProbabilityMeasure_internalLaw_triple (eq_one_of_triple hd hs hsd) hδ N

/-- Eventually the central law is carried by `grpSep (4 N^{-D})`. -/
theorem eventually_centralLaw_grpSep_null (δ : FailData d) {s lam : ℝ} (hs : 0 < s) (hsd : s < d)
    (hlam : 0 < lam) (hδ : IsFailData d s δ) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      centralLaw (cpLaw δ j) (internalLaw δ s lam (grpSize d * n))
        (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
        (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X)
        (grpSep d (grpSize d) n (4 * sepB δ.D (grpSize d * n)))ᶜ = 0 := by
  obtain ⟨R, hR0, hsmall⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ᵐ X ∂(internalLaw δ s lam N), ∀ a, ‖(X a).1‖ ≤ R / (N : ℝ) ^ (1 / s) := by
    by_cases hd : 2 ≤ d
    · obtain ⟨R, hR, h⟩ := internal_ae_small_of_isFailData δ hd hs hsd hlam hδ
        (KineticRiesz.Impl.LaneD.PairI1Pos.i1pos d s)
      exact ⟨R, hR, fun N hN => h N hN
        (KineticRiesz.Impl.LaneD.PairCentralSpec.pairCentral_spec_ae_all δ hd hs.le hlam hδ N hN)⟩
    · exact triple_internal_ae_small (eq_one_of_triple hd hs hsd) hlam hδ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsc, -⟩ := id hδ
  have hD : δ.D < 1 / s := by obtain ⟨-, h1, h2⟩ := hsc hs; linarith
  have hm1 : 1 ≤ grpSize d := by unfold grpSize; split_ifs <;> norm_num
  filter_upwards [eventually_two_mul_div_lt_sepB hm1 hD hR0, eventually_ge_atTop 1] with n hn hn1
  have hN1 : 1 ≤ grpSize d * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have := KineticRiesz.Impl.LaneG.FailEnt.isProbabilityMeasure_cpLaw hδ j
  have := isProbabilityMeasure_internalLaw_pos (lam := lam) hs hsd hδ (grpSize d * n)
  refine centralLaw_grpSep_compl (cpLaw δ j) (internalLaw δ s lam (grpSize d * n)) _ _
    (aemeasurable_grpPhase_groupOrbitOf (Θ := Unit) s _ _) hn (fun C P h => h.2.1) ?_
  filter_upwards [hsmall _ hN1] with X hX a
  rw [groupOrbitOf_zero]
  exact hX a

/-- The Lebesgue constant of `failMix` (pairs: lane F's `exists_failMix_le_pair`; triples:
`exists_failMix_le_triple`) and its logarithm over `bᴺ`. -/
theorem exists_failMix_le_K (δ : FailData d) {s lam : ℝ} (hs : 0 < s) (hsd : s < d) (hlam : 0 < lam)
    (hδ : IsFailData d s δ) (j : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ (K : ℕ → ℝ) (A : ℝ), ∀ᶠ n : ℕ in atTop,
      0 < K n / b ^ (grpSize d * n) ∧ IsProbabilityMeasure (failMix δ s j lam n) ∧
      (∀ A', MeasurableSet A' → failMix δ s j lam n A' ≤ ENNReal.ofReal (K n) * volume (A' ∩ univ)) ∧
      log (K n / b ^ (grpSize d * n)) ≤
        n * (A + ((grpSize d : ℝ) - 1) * ((d : ℝ) / s) * log ((grpSize d * n : ℕ) : ℝ)) := by
  by_cases hd : 2 ≤ d
  · have hm2 : grpSize d = 2 := by simp [grpSize, hd]
    obtain ⟨c₁, M, hc₁, hM, hev⟩ := exists_failMix_le_pair δ hd hs hsd hlam hδ j
    refine ⟨fun n => 2 * ((((1 : ℝ) / 2) ^ (n + 1))⁻¹ *
          (c₁ * (M * ((((grpSize d * n : ℕ) : ℝ)) ^ (1 / s)) ^ d) / 2 ^ (2 * d)) ^ n),
      3 * log 2 + |log c₁| + |log M| + 2 * |log b|, ?_⟩
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hN0 : (0 : ℝ) < ((grpSize d * n : ℕ) : ℝ) := by
      have : 0 < grpSize d * n := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    have hL : 0 < ((((grpSize d * n : ℕ) : ℝ)) ^ (1 / s)) := Real.rpow_pos_of_pos hN0 _
    refine ⟨by positivity, hn.1, hn.2, ?_⟩
    have h := log_failMixK_le (s := s) (d := d) hc₁ hM hb hn1
    simp only [hm2] at h ⊢
    have h2 : log (2 * (n : ℝ)) = log ((2 * n : ℕ) : ℝ) := by push_cast; ring_nf
    rw [h2] at h
    have h3 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    rw [h3, one_mul]
    linarith
  · have hd1 := eq_one_of_triple hd hs hsd
    have hm3 : grpSize d = 3 := grpSize_three hd
    obtain ⟨c₁, M, hc₁, hM, hev⟩ := exists_failMix_le_triple δ hd hs hsd hlam hδ j
    refine ⟨fun n => 2 * ((((1 : ℝ) / 2) ^ (n + 1))⁻¹ *
          (c₁ * (M * ((((lam / ((grpSize d * n : ℕ) : ℝ)) ^ (1 / s)) ^ d)⁻¹ *
            (((lam / ((grpSize d * n : ℕ) : ℝ)) ^ (1 / s)) ^ d)⁻¹)) / 3 ^ (2 * d)) ^ n),
      3 * log 2 + |log c₁| + |log M| + 2 * ((d : ℝ) / s) * |log lam| + 3 * |log b|, ?_⟩
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hN0 : (0 : ℝ) < ((grpSize d * n : ℕ) : ℝ) := by
      have : 0 < grpSize d * n := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    have hL : 0 < (lam / ((grpSize d * n : ℕ) : ℝ)) ^ (1 / s) :=
      Real.rpow_pos_of_pos (div_pos hlam hN0) _
    refine ⟨by positivity, hn.1, hn.2, ?_⟩
    have h := log_failMixK3_le (d := d) hs hlam hc₁ hM hb hn1
    simp only [hm3] at h ⊢
    have h2 : log (3 * (n : ℝ)) = log ((3 * n : ℕ) : ℝ) := by push_cast; ring_nf
    rw [h2] at h
    have h3 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
    rw [h3]
    have h4 : (n : ℝ) * ((3 * log 2 + |log c₁| + |log M| + 2 * ((d : ℝ) / s) * |log lam| + 3 * |log b|) +
        2 * ((d : ℝ) / s) * log ((3 * n : ℕ) : ℝ)) =
        n * (3 * log 2 + |log c₁| + |log M| + 2 * ((d : ℝ) / s) * |log lam| + 3 * |log b| +
          2 * ((d : ℝ) / s) * log ((3 * n : ℕ) : ℝ)) := by ring
    linarith

/-- **Fiv2, upper half (`s > 0`, pairs and triples).** `hreg`, `hdisp` are the Fiii4-pos v2 `d = 1`
guards verbatim; Fiii4-pos itself is discharged by C's `fiii4_pos`. -/
theorem klDiv_failLaw_le_pos (δ : FailData d) {s lam : ℝ} (hs : 0 < s) (hsd : s < d)
    (hlam : 0 < lam) (hδ : IsFailData d s δ) (hreg : d = 1 → IsFailData1Reg d s δ)
    (hdisp : d = 1 → ∃ c : ℝ, 0 < c ∧ ∀ Y ∈ tsupport δ.χ, ∀ u : ℝ → Config d 3, IsGroupOrbit s 1 u →
    u 0 = meanZeroLift Y → ∀ τ : ℝ, ∀ a b : Fin 3, a ≠ b →
      c * (1 + |τ|) ≤ ‖(u τ a).1 - (u τ b).1‖) :
    ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      klDiv (failLaw δ s j lam n) (prodLaw (failF δ s) (grpSize d * n)) ≤
        ENNReal.ofReal ((((grpSize d : ℝ) - 1) / grpSize d * ((d : ℝ) / s - 1) + ε) *
          (((grpSize d * n : ℕ) : ℝ) * Real.log ((grpSize d * n : ℕ) : ℝ))) := by
  intro ε hε j
  have hf : IsProbDensity (failF δ s) := by
    by_cases hd : 2 ≤ d
    · exact (failF_pair_isProbDensity hd hδ).1
    · have hd1 := eq_one_of_triple hd hs hsd
      exact failF_triple_isProbDensity_of_reg hd1 hδ (hreg hd1)
  obtain ⟨b, hb, hev⟩ := klDiv_failLaw_le_of_Fiii4pos_v2 δ s
    (KineticRiesz.Impl.LaneC.FailIII.fiii4_pos d s δ) hreg hdisp (Or.inl ⟨hs, hsd⟩) hδ hf j hlam
  obtain ⟨K, A, hK⟩ := exists_failMix_le_K δ hs hsd hlam hδ j hb
  have hm1 : 1 ≤ grpSize d := by unfold grpSize; split_ifs <;> norm_num
  have hm0 : 0 < grpSize d := hm1
  have hrate := eventually_upper_rate (d := d) (s := s) (A := A) hm1 hε
    (fun n => K n / b ^ (grpSize d * n)) (hK.mono fun n h => h.1) (hK.mono fun n h => h.2.2.2)
  filter_upwards [hev, hK, hrate, eventually_centralLaw_grpSep_null δ hs hsd hlam hδ j]
    with n hn hk hr hsep
  obtain ⟨T, hT, hTc, hTcount⟩ := exists_failMix_carrier δ (Or.inl ⟨hs, hsd⟩) hlam j n
    (measurableSet_grpSep _ _ _) hsep
    (fun Y => card_filter_comp_mem_grpSep_le hm0 (4 * sepB δ.D (grpSize d * n)) Y)
  have hKn : 0 ≤ K n := by
    have := hk.1
    have hbN : 0 < b ^ (grpSize d * n) := pow_pos hb _
    exact (div_pos_iff_of_pos_right hbN).1 this |>.le
  have hμ : ∀ A', MeasurableSet A' →
      failMix δ s j lam n A' ≤ ENNReal.ofReal (K n) * volume (A' ∩ T) := fun A' hA' => by
    calc failMix δ s j lam n A' = failMix δ s j lam n (A' ∩ T) := (measure_inter_conull hTc).symm
      _ ≤ ENNReal.ofReal (K n) * volume (A' ∩ T ∩ univ) := hk.2.2.1 _ (hA'.inter hT)
      _ = ENNReal.ofReal (K n) * volume (A' ∩ T) := by rw [inter_univ]
  refine (hn T (K n) (4 * (n * grpSize d ^ grpSize d) ^ n) hT hKn hk.2.1 hμ hTc hTcount).trans
    (ENNReal.ofReal_le_ofReal ?_)
  exact hr

/-- **Fiv2 (`s > 0`, both halves, all `d`)**: the FAILURE_SPLIT I4-J+ body at `m := grpSize d`,
`fc := failF δ s`, `P := failLaw δ s`, with the lower half for every `j`. `hreg`, `hdisp` are the
Fiii4-pos v2 `d = 1` guards verbatim. -/
theorem failure_I4Jplus (δ : FailData d) {s : ℝ} (hsd : s < d) (hδ : IsFailData d s δ)
    (hreg : d = 1 → IsFailData1Reg d s δ)
    (hdisp : d = 1 → ∃ c : ℝ, 0 < c ∧ ∀ Y ∈ tsupport δ.χ, ∀ u : ℝ → Config d 3, IsGroupOrbit s 1 u →
    u 0 = meanZeroLift Y → ∀ τ : ℝ, ∀ a b : Fin 3, a ≠ b →
      c * (1 + |τ|) ≤ ‖(u τ a).1 - (u τ b).1‖) :
    0 < s → ∀ lam : ℝ, 0 < lam → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((((grpSize d : ℝ) - 1) / grpSize d * ((d : ℝ) / s - 1) - ε) *
          (((grpSize d * n : ℕ) : ℝ) * Real.log ((grpSize d * n : ℕ) : ℝ))) ≤
        InformationTheory.klDiv (failLaw δ s j lam n) (prodLaw (failF δ s) (grpSize d * n)) ∧
      InformationTheory.klDiv (failLaw δ s j lam n) (prodLaw (failF δ s) (grpSize d * n)) ≤
        ENNReal.ofReal ((((grpSize d : ℝ) - 1) / grpSize d * ((d : ℝ) / s - 1) + ε) *
          (((grpSize d * n : ℕ) : ℝ) * Real.log ((grpSize d * n : ℕ) : ℝ))) := by
  intro hs lam hlam ε hε
  refine Eventually.of_forall fun j => ?_
  exact (klDiv_failLaw_ge_pos δ hs hsd hlam hδ hreg ε hε j).and
    (klDiv_failLaw_le_pos δ hs hsd hlam hδ hreg hdisp ε hε j)

end KineticRiesz.Impl.LaneD.TriEnt
