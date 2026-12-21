module

public import KineticRiesz.Impl.LaneC.FailIII.SecPairMap
public import KineticRiesz.Impl.LaneC.FailIII.EndpointClose
public import KineticRiesz.Impl.LaneC.FailIII.SecRatio
public import KineticRiesz.Impl.LaneC.FailIII.SecTripleMap
public import KineticRiesz.Impl.LaneC.FailIII.EndpointCloseOne

/-!
# th:failure (iii), node Fiii5 (part 5c (δ)): the section integral bound with a target set

Source l.6344-6364: the law of the selected endpoints on an allowed section is bounded by
`(1 + o(1)) ∫ 1_B(y) Π g(y_l.1, y_l.2 - u_{a_l})`. This is `section_integral_pair` (staged, file
`SecIntegral`) with the indicator of a measurable target set `T` that contains the endpoints of the
selected members on `A` (the consumer takes `T` = the event, or its `S`-preimage on the `+h` branch).

* `section_integral_mem_pair` / `section_integral_mem_pair_plus`: pairs (`d ≥ 2`, or `s = 0`), at `∓h`;
* `section_integral_mem_triple` / `section_integral_mem_triple_plus`: triples (`d = 1`), at `∓h`.

Proofs: those of `section_integral_pair` (and its `+h` / triple analogues, gated in
probes/fiii/SecIntPlusM1, SecIntOneM1), with `ψ` replaced by `T.indicator ψ`.
PRD-63 C1 (AEMeasurable from α), C2 (ratio applied pointwise on the image side), C3 (`m`, `η₀(m)`, `n`).

Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneD.FailTriple
open scoped ENNReal NNReal

/-- Fiii5 5c (δ), pairs: the section integral bound, restricted to a target set `T`, at the endpoint `-h`. -/
theorem section_integral_mem_pair {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {δ : FailData d} (hδ : IsFailData d s δ) {lam : ℝ} (hlam : 0 < lam) {K : Set (PairParam d)}
    (hK : IsCompact K) (hKdom : ∀ k ∈ K, IsPairParamDomain s k) {m : ℝ≥0} (hm : 1 < m) (q j : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Fin n → Config d 2) (k : Fin n → PairParam d),
      (∀ i, k i ∈ K ∧ ∃ w, IsPairOrbit s lam (2 * n) (k i) w ∧ w 0 = X i) →
      ∀ e : Fin q → Fin n, Function.Injective e → ∀ (a : Fin q → Fin 2) (C₀ P₀ : Fin n → Pos d),
      (∀ i, ‖P₀ i‖ ≤ radIn j δ.ρP) →
      ∀ A : Set (Fin q → Pos d × Pos d), MeasurableSet A →
      A ⊆ {z | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ 2 n
          (secC e (stepH δ.H (2 * n)) C₀ z) (secP e P₀ z)} →
      (∀ z ∈ A, ∀ l, ‖stepH δ.H (2 * n) • (z l).1‖ ≤ radIn j δ.ρC ∧ ‖(z l).2‖ ≤ radIn j δ.ρP) →
      ∀ T : Set (Fin q → Pos d × Pos d), MeasurableSet T →
      (∀ z ∈ A, (fun l => exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)) (-stepH δ.H (2 * n))
          (grpConfig (secC e (stepH δ.H (2 * n)) C₀ z) (secP e P₀ z) (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) 0) (secIdx e a l)) ∈ T) →
      ∃ hh : stepH δ.H (2 * n) ≠ 0,
        ∫⁻ y : Fin q → Pos d × Pos d in scaleC (stepH δ.H (2 * n)) hh '' A,
            ∏ l, ENNReal.ofReal (δ.rC ‖(y l).1‖ * δ.rP ‖(y l).2‖) ≤
          ENNReal.ofReal (1 + ε) ^ q * (m : ℝ≥0∞) *
            ∫⁻ y : Fin q → Pos d × Pos d in T, ∏ l, ENNReal.ofReal (δ.rC ‖(y l).1‖ *
              δ.rP ‖(y l).2 - pairSgn (a l) • ((k (e l)).1 • pairNMinus s (k (e l)))‖) := by
  have hsr : (0 < s ∧ s < d) ∨ s = 0 := hs'.imp id (fun h => h.1)
  obtain ⟨-, -, hCs, hPs, -⟩ := id hδ
  have hcC : Continuous (fun x : Pos d => δ.rC ‖x‖) := hCs.continuous
  have hcP : Continuous (fun v : Pos d => δ.rP ‖v‖) := hPs.continuous
  obtain ⟨η, hη, hratio⟩ := density_ratio_pair hδ j hε
  have hβ := endpoint_close_pair hd hsr hδ hlam hK hKdom (radIn j δ.ρP) (half_pos hη)
  obtain ⟨N₁, hα⟩ := section_pair_map_le hd hs' hδ hlam hK hKdom hm q
  filter_upwards [hβ, eventually_ge_atTop N₁] with n hβn hn
  intro X k hk e he a C₀ P₀ hP₀ A hA hAal hAj T hT hAT
  set w : Fin n → ℝ → Config d 2 := fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i) with hw
  have hwK : ∀ i, ∃ k' ∈ K, IsPairOrbit s lam (2 * n) k' (w i) := fun i => by
    obtain ⟨hki, w', hw', hw0'⟩ := hk i
    refine ⟨k i, hki, ?_⟩
    show IsPairOrbit s lam (2 * n) (k i) (groupOrbitOf s (lam / (2 * n : ℕ)) (X i))
    rw [← hw0', groupOrbitOf_eq_of_isGroupOrbit hw'.1]
    exact hw'
  have hnn : 0 ≤ stepH δ.H (2 * n) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ht : -stepH δ.H (2 * n) ∈ Icc (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)) :=
    ⟨le_rfl, by linarith⟩
  obtain ⟨hh, hmeas, hmap⟩ := hα n hn w hwK (-stepH δ.H (2 * n)) ht e he a C₀ P₀ A hA hAal
  refine ⟨hh, ?_⟩
  have hAm : MeasurableSet (scaleC (stepH δ.H (2 * n)) hh '' A) := by
    have hDA : scaleC (stepH δ.H (2 * n)) hh '' A = (scaleC (stepH δ.H (2 * n)) hh).symm ⁻¹' A :=
      (scaleC (stepH δ.H (2 * n)) hh).toEquiv.image_eq_preimage_symm A
    rw [hDA]
    exact (scaleC (stepH δ.H (2 * n)) hh).symm.continuous.measurable hA
  have hψ : Measurable fun y : Fin q → Pos d × Pos d => ∏ l, ENNReal.ofReal (δ.rC ‖(y l).1‖ *
      δ.rP ‖(y l).2 - pairSgn (a l) • ((k (e l)).1 • pairNMinus s (k (e l)))‖) := by
    refine Finset.measurable_prod _ fun l _ => ENNReal.measurable_ofReal.comp ?_
    exact ((hcC.comp (continuous_apply l).fst).mul
      (hcP.comp ((continuous_apply l).snd.sub continuous_const))).measurable
  rw [← lintegral_indicator hT]
  refine setLIntegral_le_of_map_le volume volume hAm hmeas hmap (hψ.indicator hT) ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have hzT : scaleC (stepH δ.H (2 * n)) hh (secMap e a (stepH δ.H (2 * n))
      (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)) (-stepH δ.H (2 * n))
        (grpConfig C P w 0)) C₀ P₀ z) ∈ T := by
    convert hAT z hz using 1
    funext l
    simp only [scaleC_apply, secMap, smul_inv_smul₀ hh]
  rw [indicator_of_mem hzT]
  have hall := hAal hz
  have hPall : ∀ i, ‖secP e P₀ z i‖ ≤ radIn j δ.ρP := by
    intro i
    by_cases hi : ∃ l, e l = i
    · obtain ⟨l, rfl⟩ := hi
      rw [secP_apply_e he]
      exact (hAj z hz l).2
    · rw [secP_apply_of_notMem hi]
      exact hP₀ i
  have hXall : ∀ i, ∃ k' ∈ K, ∃ w', IsPairOrbit s lam (2 * n) k' w' ∧ w' 0 = X i :=
    fun i => ⟨k i, (hk i).1, (hk i).2⟩
  calc ∏ l, ENNReal.ofReal (δ.rC ‖(scaleC (stepH δ.H (2 * n)) hh z l).1‖ *
        δ.rP ‖(scaleC (stepH δ.H (2 * n)) hh z l).2‖)
      ≤ ∏ l, (ENNReal.ofReal (1 + ε) * ENNReal.ofReal (δ.rC ‖(scaleC (stepH δ.H (2 * n)) hh
          (secMap e a (stepH δ.H (2 * n))
            (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n))
              (-stepH δ.H (2 * n)) (grpConfig C P w 0)) C₀ P₀ z) l).1‖ *
          δ.rP ‖(scaleC (stepH δ.H (2 * n)) hh
          (secMap e a (stepH δ.H (2 * n))
            (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n))
              (-stepH δ.H (2 * n)) (grpConfig C P w 0)) C₀ P₀ z) l).2 -
            pairSgn (a l) • ((k (e l)).1 • pairNMinus s (k (e l)))‖)) := by
        refine Finset.prod_le_prod fun l _ => ?_
        obtain ⟨⟨hb1, hb2⟩, -⟩ := hβn (secC e (stepH δ.H (2 * n)) C₀ z) (secP e P₀ z) X hall hPall
          hXall (e l) (k (e l)) (hk (e l)).1 (hk (e l)).2 (a l)
        rw [secC_apply_e he] at hb1
        rw [secP_apply_e he] at hb2
        rw [← ENNReal.ofReal_mul (by linarith)]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [scaleC_apply, secMap, secIdx, smul_inv_smul₀ hh]
        refine hratio _ _ _ _ (hAj z hz l).1 (hAj z hz l).2 (lt_of_le_of_lt hb1 (half_lt_self hη)) ?_
        calc ‖((exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n))
                (-stepH δ.H (2 * n)) (grpConfig (secC e (stepH δ.H (2 * n)) C₀ z) (secP e P₀ z) w 0)
                (finProdFinEquiv (a l, e l))).2 -
              pairSgn (a l) • ((k (e l)).1 • pairNMinus s (k (e l)))) - (z l).2‖
            = ‖(exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n))
                (-stepH δ.H (2 * n)) (grpConfig (secC e (stepH δ.H (2 * n)) C₀ z) (secP e P₀ z) w 0)
                (finProdFinEquiv (a l, e l))).2 -
              ((z l).2 + pairSgn (a l) • ((k (e l)).1 • pairNMinus s (k (e l))))‖ := by
              congr 1; abel
          _ ≤ η / 2 := hb2
          _ < η := half_lt_self hη
    _ = ENNReal.ofReal (1 + ε) ^ q * ∏ l, ENNReal.ofReal (δ.rC ‖(scaleC (stepH δ.H (2 * n)) hh
          (secMap e a (stepH δ.H (2 * n))
            (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n))
              (-stepH δ.H (2 * n)) (grpConfig C P w 0)) C₀ P₀ z) l).1‖ *
          δ.rP ‖(scaleC (stepH δ.H (2 * n)) hh
          (secMap e a (stepH δ.H (2 * n))
            (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n))
              (-stepH δ.H (2 * n)) (grpConfig C P w 0)) C₀ P₀ z) l).2 -
            pairSgn (a l) • ((k (e l)).1 • pairNMinus s (k (e l)))‖) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Fiii5 5c (δ), pairs: the section integral bound, restricted to a target set `T`, at the endpoint `+h`. -/
theorem section_integral_mem_pair_plus {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {δ : FailData d} (hδ : IsFailData d s δ) {lam : ℝ} (hlam : 0 < lam) {K : Set (PairParam d)}
    (hK : IsCompact K) (hKdom : ∀ k ∈ K, IsPairParamDomain s k) {m : ℝ≥0} (hm : 1 < m) (q j : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Fin n → Config d 2) (k : Fin n → PairParam d),
      (∀ i, k i ∈ K ∧ ∃ w, IsPairOrbit s lam (2 * n) (k i) w ∧ w 0 = X i) →
      ∀ e : Fin q → Fin n, Function.Injective e → ∀ (a : Fin q → Fin 2) (C₀ P₀ : Fin n → Pos d),
      (∀ i, ‖P₀ i‖ ≤ radIn j δ.ρP) →
      ∀ A : Set (Fin q → Pos d × Pos d), MeasurableSet A →
      A ⊆ {z | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ 2 n
          (secC e (stepH δ.H (2 * n)) C₀ z) (secP e P₀ z)} →
      (∀ z ∈ A, ∀ l, ‖stepH δ.H (2 * n) • (z l).1‖ ≤ radIn j δ.ρC ∧ ‖(z l).2‖ ≤ radIn j δ.ρP) →
      ∀ T : Set (Fin q → Pos d × Pos d), MeasurableSet T →
      (∀ z ∈ A, (fun l => exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)) (stepH δ.H (2 * n))
          (grpConfig (secC e (stepH δ.H (2 * n)) C₀ z) (secP e P₀ z) (fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i)) 0) (secIdx e a l)) ∈ T) →
      ∃ hh : stepH δ.H (2 * n) ≠ 0,
        ∫⁻ y : Fin q → Pos d × Pos d in scaleC (stepH δ.H (2 * n)) hh '' A,
            ∏ l, ENNReal.ofReal (δ.rC ‖(y l).1‖ * δ.rP ‖(y l).2‖) ≤
          ENNReal.ofReal (1 + ε) ^ q * (m : ℝ≥0∞) *
            ∫⁻ y : Fin q → Pos d × Pos d in T, ∏ l, ENNReal.ofReal (δ.rC ‖(y l).1‖ *
              δ.rP ‖(y l).2 - pairSgn (a l) • ((k (e l)).1 • pairNPlus s (k (e l)))‖) := by
  have hsr : (0 < s ∧ s < d) ∨ s = 0 := hs'.imp id (fun h => h.1)
  obtain ⟨-, -, hCs, hPs, -⟩ := id hδ
  have hcC : Continuous (fun x : Pos d => δ.rC ‖x‖) := hCs.continuous
  have hcP : Continuous (fun v : Pos d => δ.rP ‖v‖) := hPs.continuous
  obtain ⟨η, hη, hratio⟩ := density_ratio_pair hδ j hε
  have hβ := endpoint_close_pair hd hsr hδ hlam hK hKdom (radIn j δ.ρP) (half_pos hη)
  obtain ⟨N₁, hα⟩ := section_pair_map_le hd hs' hδ hlam hK hKdom hm q
  filter_upwards [hβ, eventually_ge_atTop N₁] with n hβn hn
  intro X k hk e he a C₀ P₀ hP₀ A hA hAal hAj T hT hAT
  set w : Fin n → ℝ → Config d 2 := fun i => groupOrbitOf s (lam / (2 * n : ℕ)) (X i) with hw
  have hwK : ∀ i, ∃ k' ∈ K, IsPairOrbit s lam (2 * n) k' (w i) := fun i => by
    obtain ⟨hki, w', hw', hw0'⟩ := hk i
    refine ⟨k i, hki, ?_⟩
    show IsPairOrbit s lam (2 * n) (k i) (groupOrbitOf s (lam / (2 * n : ℕ)) (X i))
    rw [← hw0', groupOrbitOf_eq_of_isGroupOrbit hw'.1]
    exact hw'
  have hnn : 0 ≤ stepH δ.H (2 * n) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ht : stepH δ.H (2 * n) ∈ Icc (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)) :=
    ⟨by linarith, le_rfl⟩
  obtain ⟨hh, hmeas, hmap⟩ := hα n hn w hwK (stepH δ.H (2 * n)) ht e he a C₀ P₀ A hA hAal
  refine ⟨hh, ?_⟩
  have hAm : MeasurableSet (scaleC (stepH δ.H (2 * n)) hh '' A) := by
    have hDA : scaleC (stepH δ.H (2 * n)) hh '' A = (scaleC (stepH δ.H (2 * n)) hh).symm ⁻¹' A :=
      (scaleC (stepH δ.H (2 * n)) hh).toEquiv.image_eq_preimage_symm A
    rw [hDA]
    exact (scaleC (stepH δ.H (2 * n)) hh).symm.continuous.measurable hA
  have hψ : Measurable fun y : Fin q → Pos d × Pos d => ∏ l, ENNReal.ofReal (δ.rC ‖(y l).1‖ *
      δ.rP ‖(y l).2 - pairSgn (a l) • ((k (e l)).1 • pairNPlus s (k (e l)))‖) := by
    refine Finset.measurable_prod _ fun l _ => ENNReal.measurable_ofReal.comp ?_
    exact ((hcC.comp (continuous_apply l).fst).mul
      (hcP.comp ((continuous_apply l).snd.sub continuous_const))).measurable
  rw [← lintegral_indicator hT]
  refine setLIntegral_le_of_map_le volume volume hAm hmeas hmap (hψ.indicator hT) ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have hzT : scaleC (stepH δ.H (2 * n)) hh (secMap e a (stepH δ.H (2 * n))
      (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n)) (stepH δ.H (2 * n))
        (grpConfig C P w 0)) C₀ P₀ z) ∈ T := by
    convert hAT z hz using 1
    funext l
    simp only [scaleC_apply, secMap, smul_inv_smul₀ hh]
  rw [indicator_of_mem hzT]
  have hall := hAal hz
  have hPall : ∀ i, ‖secP e P₀ z i‖ ≤ radIn j δ.ρP := by
    intro i
    by_cases hi : ∃ l, e l = i
    · obtain ⟨l, rfl⟩ := hi
      rw [secP_apply_e he]
      exact (hAj z hz l).2
    · rw [secP_apply_of_notMem hi]
      exact hP₀ i
  have hXall : ∀ i, ∃ k' ∈ K, ∃ w', IsPairOrbit s lam (2 * n) k' w' ∧ w' 0 = X i :=
    fun i => ⟨k i, (hk i).1, (hk i).2⟩
  calc ∏ l, ENNReal.ofReal (δ.rC ‖(scaleC (stepH δ.H (2 * n)) hh z l).1‖ *
        δ.rP ‖(scaleC (stepH δ.H (2 * n)) hh z l).2‖)
      ≤ ∏ l, (ENNReal.ofReal (1 + ε) * ENNReal.ofReal (δ.rC ‖(scaleC (stepH δ.H (2 * n)) hh
          (secMap e a (stepH δ.H (2 * n))
            (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n))
              (stepH δ.H (2 * n)) (grpConfig C P w 0)) C₀ P₀ z) l).1‖ *
          δ.rP ‖(scaleC (stepH δ.H (2 * n)) hh
          (secMap e a (stepH δ.H (2 * n))
            (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n))
              (stepH δ.H (2 * n)) (grpConfig C P w 0)) C₀ P₀ z) l).2 -
            pairSgn (a l) • ((k (e l)).1 • pairNPlus s (k (e l)))‖)) := by
        refine Finset.prod_le_prod fun l _ => ?_
        obtain ⟨-, ⟨hb1, hb2⟩⟩ := hβn (secC e (stepH δ.H (2 * n)) C₀ z) (secP e P₀ z) X hall hPall
          hXall (e l) (k (e l)) (hk (e l)).1 (hk (e l)).2 (a l)
        rw [secC_apply_e he] at hb1
        rw [secP_apply_e he] at hb2
        rw [← ENNReal.ofReal_mul (by linarith)]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [scaleC_apply, secMap, secIdx, smul_inv_smul₀ hh]
        refine hratio _ _ _ _ (hAj z hz l).1 (hAj z hz l).2 (lt_of_le_of_lt hb1 (half_lt_self hη)) ?_
        calc ‖((exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n))
                (stepH δ.H (2 * n)) (grpConfig (secC e (stepH δ.H (2 * n)) C₀ z) (secP e P₀ z) w 0)
                (finProdFinEquiv (a l, e l))).2 -
              pairSgn (a l) • ((k (e l)).1 • pairNPlus s (k (e l)))) - (z l).2‖
            = ‖(exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n))
                (stepH δ.H (2 * n)) (grpConfig (secC e (stepH δ.H (2 * n)) C₀ z) (secP e P₀ z) w 0)
                (finProdFinEquiv (a l, e l))).2 -
              ((z l).2 + pairSgn (a l) • ((k (e l)).1 • pairNPlus s (k (e l))))‖ := by
              congr 1; abel
          _ ≤ η / 2 := hb2
          _ < η := half_lt_self hη
    _ = ENNReal.ofReal (1 + ε) ^ q * ∏ l, ENNReal.ofReal (δ.rC ‖(scaleC (stepH δ.H (2 * n)) hh
          (secMap e a (stepH δ.H (2 * n))
            (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n))
              (stepH δ.H (2 * n)) (grpConfig C P w 0)) C₀ P₀ z) l).1‖ *
          δ.rP ‖(scaleC (stepH δ.H (2 * n)) hh
          (secMap e a (stepH δ.H (2 * n))
            (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (2 * n)) (stepH δ.H (2 * n))
              (stepH δ.H (2 * n)) (grpConfig C P w 0)) C₀ P₀ z) l).2 -
            pairSgn (a l) • ((k (e l)).1 • pairNPlus s (k (e l)))‖) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Fiii5 5c (δ), triples (`d = 1`): the section integral bound, restricted to a target set `T`, at the endpoint `-h`. -/
theorem section_integral_mem_triple {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {δ : FailData 1}
    (hδ : IsFailData 1 s δ) (hReg : IsFailData1Reg 1 s δ) (hDisp : IsFailData1Disp s δ)
    {lam : ℝ} (hlam : 0 < lam) {m : ℝ≥0} (hm : 1 < m) (q j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ Y : Fin n → Config 1 2, (∀ i, Y i ∈ tsupport δ.χ) →
      ∀ e : Fin q → Fin n, Function.Injective e → ∀ (a : Fin q → Fin 3) (C₀ P₀ : Fin n → Pos 1),
      (∀ i, ‖P₀ i‖ ≤ radIn j δ.ρP) →
      ∀ A : Set (Fin q → Pos 1 × Pos 1), MeasurableSet A →
      A ⊆ {z | IsAllowedCenters 1 s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ 3 n
          (secC e (stepH δ.H (3 * n)) C₀ z) (secP e P₀ z)} →
      (∀ z ∈ A, ∀ l, ‖stepH δ.H (3 * n) • (z l).1‖ ≤ radIn j δ.ρC ∧ ‖(z l).2‖ ≤ radIn j δ.ρP) →
      ∀ T : Set (Fin q → Pos 1 × Pos 1), MeasurableSet T →
      (∀ z ∈ A, (fun l => exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n)) (-stepH δ.H (3 * n))
          (grpConfig (m := 3) (secC e (stepH δ.H (3 * n)) C₀ z) (secP e P₀ z) (fun i => groupOrbitOf s (lam / (3 * n : ℕ)) (tripleInt s lam (3 * n) (Y i))) 0) (secIdx e a l)) ∈ T) →
      ∃ hh : stepH δ.H (3 * n) ≠ 0,
        ∫⁻ y : Fin q → Pos 1 × Pos 1 in scaleC (stepH δ.H (3 * n)) hh '' A,
            ∏ l, ENNReal.ofReal (δ.rC ‖(y l).1‖ * δ.rP ‖(y l).2‖) ≤
          ENNReal.ofReal (1 + ε) ^ q * (m : ℝ≥0∞) *
            ∫⁻ y : Fin q → Pos 1 × Pos 1 in T, ∏ l, ENNReal.ofReal (δ.rC ‖(y l).1‖ *
              δ.rP ‖(y l).2 - tripleU s (meanZeroLift (Y (e l))) (a l)‖) := by
  obtain ⟨-, -, hCs, hPs, -⟩ := id hδ
  have hcC : Continuous (fun x : Pos 1 => δ.rC ‖x‖) := hCs.continuous
  have hcP : Continuous (fun v : Pos 1 => δ.rP ‖v‖) := hPs.continuous
  obtain ⟨hρC, hρP, -, -, -, -, -, -, -, -, -, htri, -, hC₀, hR₀, -, -, hDH, -⟩ := id hδ
  obtain ⟨-, -, -, hχc, hsub, -, -⟩ := htri rfl
  have hs' : (0 < s ∧ s < ((1 : ℕ) : ℝ)) ∨ (s = 0 ∧ 2 ≤ 1) := Or.inl ⟨hs, by simpa using hs1⟩
  have hU' : tripleNbhd 1 s = Classical.choose ((lem_perturb 1 s hs').2 rfl) := by
    unfold tripleNbhd
    split_ifs with h
    · rfl
    · exact absurd ⟨hs', rfl⟩ h
  obtain ⟨-, hallP⟩ := Classical.choose_spec ((lem_perturb 1 s hs').2 rfl)
  set K : Set (Config 1 3) := meanZeroLift '' tsupport δ.χ with hKdef
  have hK : IsCompact K := (HasCompactSupport.isCompact hχc).image continuous_meanZeroLift
  have hKU' : K ⊆ Classical.choose ((lem_perturb 1 s hs').2 rfl) := hU' ▸ hsub
  have hK0 : ∀ X ∈ K, IsMeanZero X := by
    rintro X ⟨Y, -, rfl⟩
    exact isMeanZero_meanZeroLift Y
  obtain ⟨hex, -⟩ := hallP lam hlam δ.D δ.H ⟨hDH, fun h => absurd h hs.ne'⟩ δ.ρC δ.ρP
    δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ hρC hρP hC₀ hR₀ (fun h => absurd h hs.ne') K hK hKU' hK0
  obtain ⟨η, hη, hratio⟩ := density_ratio_pair hδ j hε
  have hβ := endpoint_close_triple hs hs1 hδ hReg hDisp hlam (radIn j δ.ρP) (half_pos hη)
  obtain ⟨N₁, hα⟩ := section_triple_map_le hs hs1 hδ hlam hK hsub hK0 hm q
  filter_upwards [hβ, eventually_ge_atTop N₁, eventually_gt_atTop 0] with n hβn hn hn0
  intro Y hY e he a C₀ P₀ hP₀ A hA hAal hAj T hT hAT
  have hwK : ∀ i, ∃ X ∈ K, IsTripleOrbit s lam (3 * n)  X
      (groupOrbitOf s (lam / (3 * n : ℕ)) (tripleInt s lam (3 * n) (Y i))) := fun i => by
    have hNpos : 0 < 3 * n := by omega
    have hwi : IsGroupOrbit s (lam / ((3 * n : ℕ) : ℝ))
        (groupOrbitOf s (lam / (3 * n : ℕ)) (tripleInt s lam (3 * n) (Y i))) ∧
        groupOrbitOf s (lam / (3 * n : ℕ)) (tripleInt s lam (3 * n) (Y i)) 0 =
          tripleInt s lam (3 * n) (Y i) := by
      obtain ⟨w', hw'⟩ := hex (3 * n) hNpos (meanZeroLift (Y i)) ⟨Y i, hY i, rfl⟩
      exact groupOrbitOf_spec_of_exists ⟨w', hw'.1, hw'.2⟩
    exact ⟨meanZeroLift (Y i), ⟨Y i, hY i, rfl⟩, hwi.1, hwi.2⟩
  set w : Fin n → ℝ → Config 1 3 := fun i =>
    groupOrbitOf s (lam / (3 * n : ℕ)) (tripleInt s lam (3 * n) (Y i)) with hw
  have hnn : 0 ≤ stepH δ.H (3 * n) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ht : -stepH δ.H (3 * n) ∈ Icc (-stepH δ.H (3 * n)) (stepH δ.H (3 * n)) :=
    ⟨le_rfl, by linarith⟩
  obtain ⟨hh, hmeas, hmap⟩ := hα n hn w hwK (-stepH δ.H (3 * n)) ht e he a C₀ P₀ A hA hAal
  refine ⟨hh, ?_⟩
  have hAm : MeasurableSet (scaleC (stepH δ.H (3 * n)) hh '' A) := by
    have hDA : scaleC (stepH δ.H (3 * n)) hh '' A = (scaleC (stepH δ.H (3 * n)) hh).symm ⁻¹' A :=
      (scaleC (stepH δ.H (3 * n)) hh).toEquiv.image_eq_preimage_symm A
    rw [hDA]
    exact (scaleC (stepH δ.H (3 * n)) hh).symm.continuous.measurable hA
  have hψ : Measurable fun y : Fin q → Pos 1 × Pos 1 => ∏ l, ENNReal.ofReal (δ.rC ‖(y l).1‖ *
      δ.rP ‖(y l).2 - tripleU s (meanZeroLift (Y (e l))) (a l)‖) := by
    refine Finset.measurable_prod _ fun l _ => ENNReal.measurable_ofReal.comp ?_
    exact ((hcC.comp (continuous_apply l).fst).mul
      (hcP.comp ((continuous_apply l).snd.sub continuous_const))).measurable
  rw [← lintegral_indicator hT]
  refine setLIntegral_le_of_map_le volume volume hAm hmeas hmap (hψ.indicator hT) ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have hzT : scaleC (stepH δ.H (3 * n)) hh (secMap e a (stepH δ.H (3 * n))
      (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n)) (-stepH δ.H (3 * n))
        (grpConfig C P w 0)) C₀ P₀ z) ∈ T := by
    convert hAT z hz using 1
    funext l
    simp only [scaleC_apply, secMap, smul_inv_smul₀ hh]
  rw [indicator_of_mem hzT]
  have hall := hAal hz
  have hPall : ∀ i, ‖secP e P₀ z i‖ ≤ radIn j δ.ρP := by
    intro i
    by_cases hi : ∃ l, e l = i
    · obtain ⟨l, rfl⟩ := hi
      rw [secP_apply_e he]
      exact (hAj z hz l).2
    · rw [secP_apply_of_notMem hi]
      exact hP₀ i
  calc ∏ l, ENNReal.ofReal (δ.rC ‖(scaleC (stepH δ.H (3 * n)) hh z l).1‖ *
        δ.rP ‖(scaleC (stepH δ.H (3 * n)) hh z l).2‖)
      ≤ ∏ l, (ENNReal.ofReal (1 + ε) * ENNReal.ofReal (δ.rC ‖(scaleC (stepH δ.H (3 * n)) hh
          (secMap e a (stepH δ.H (3 * n))
            (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n))
              (-stepH δ.H (3 * n)) (grpConfig C P w 0)) C₀ P₀ z) l).1‖ *
          δ.rP ‖(scaleC (stepH δ.H (3 * n)) hh
          (secMap e a (stepH δ.H (3 * n))
            (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n))
              (-stepH δ.H (3 * n)) (grpConfig C P w 0)) C₀ P₀ z) l).2 - tripleU s (meanZeroLift (Y (e l))) (a l)‖)) := by
        refine Finset.prod_le_prod fun l _ => ?_
        obtain ⟨⟨hb1, hb2⟩, -⟩ := hβn (secC e (stepH δ.H (3 * n)) C₀ z) (secP e P₀ z) Y hall hPall
          hY (e l) (a l)
        rw [secC_apply_e he] at hb1
        rw [secP_apply_e he] at hb2
        rw [← ENNReal.ofReal_mul (by linarith)]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [scaleC_apply, secMap, secIdx, smul_inv_smul₀ hh]
        refine hratio _ _ _ _ (hAj z hz l).1 (hAj z hz l).2 (lt_of_le_of_lt hb1 (half_lt_self hη)) ?_
        calc ‖((exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n))
                (-stepH δ.H (3 * n)) (grpConfig (secC e (stepH δ.H (3 * n)) C₀ z) (secP e P₀ z) w 0)
                (finProdFinEquiv (a l, e l))).2 - tripleU s (meanZeroLift (Y (e l))) (a l)) - (z l).2‖
            = ‖(exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n))
                (-stepH δ.H (3 * n)) (grpConfig (secC e (stepH δ.H (3 * n)) C₀ z) (secP e P₀ z) w 0)
                (finProdFinEquiv (a l, e l))).2 - ((z l).2 + tripleU s (meanZeroLift (Y (e l))) (a l))‖ := by
              congr 1; abel
          _ ≤ η / 2 := hb2
          _ < η := half_lt_self hη
    _ = ENNReal.ofReal (1 + ε) ^ q * ∏ l, ENNReal.ofReal (δ.rC ‖(scaleC (stepH δ.H (3 * n)) hh
          (secMap e a (stepH δ.H (3 * n))
            (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n))
              (-stepH δ.H (3 * n)) (grpConfig C P w 0)) C₀ P₀ z) l).1‖ *
          δ.rP ‖(scaleC (stepH δ.H (3 * n)) hh
          (secMap e a (stepH δ.H (3 * n))
            (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n))
              (-stepH δ.H (3 * n)) (grpConfig C P w 0)) C₀ P₀ z) l).2 - tripleU s (meanZeroLift (Y (e l))) (a l)‖) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Fiii5 5c (δ), triples (`d = 1`): the section integral bound, restricted to a target set `T`, at the endpoint `+h`. -/
theorem section_integral_mem_triple_plus {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {δ : FailData 1}
    (hδ : IsFailData 1 s δ) (hReg : IsFailData1Reg 1 s δ) (hDisp : IsFailData1Disp s δ)
    {lam : ℝ} (hlam : 0 < lam) {m : ℝ≥0} (hm : 1 < m) (q j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ Y : Fin n → Config 1 2, (∀ i, Y i ∈ tsupport δ.χ) →
      ∀ e : Fin q → Fin n, Function.Injective e → ∀ (a : Fin q → Fin 3) (C₀ P₀ : Fin n → Pos 1),
      (∀ i, ‖P₀ i‖ ≤ radIn j δ.ρP) →
      ∀ A : Set (Fin q → Pos 1 × Pos 1), MeasurableSet A →
      A ⊆ {z | IsAllowedCenters 1 s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ 3 n
          (secC e (stepH δ.H (3 * n)) C₀ z) (secP e P₀ z)} →
      (∀ z ∈ A, ∀ l, ‖stepH δ.H (3 * n) • (z l).1‖ ≤ radIn j δ.ρC ∧ ‖(z l).2‖ ≤ radIn j δ.ρP) →
      ∀ T : Set (Fin q → Pos 1 × Pos 1), MeasurableSet T →
      (∀ z ∈ A, (fun l => exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n)) (stepH δ.H (3 * n))
          (grpConfig (m := 3) (secC e (stepH δ.H (3 * n)) C₀ z) (secP e P₀ z) (fun i => groupOrbitOf s (lam / (3 * n : ℕ)) (tripleInt s lam (3 * n) (Y i))) 0) (secIdx e a l)) ∈ T) →
      ∃ hh : stepH δ.H (3 * n) ≠ 0,
        ∫⁻ y : Fin q → Pos 1 × Pos 1 in scaleC (stepH δ.H (3 * n)) hh '' A,
            ∏ l, ENNReal.ofReal (δ.rC ‖(y l).1‖ * δ.rP ‖(y l).2‖) ≤
          ENNReal.ofReal (1 + ε) ^ q * (m : ℝ≥0∞) *
            ∫⁻ y : Fin q → Pos 1 × Pos 1 in T, ∏ l, ENNReal.ofReal (δ.rC ‖(y l).1‖ *
              δ.rP ‖(y l).2 + tripleU s (velRevL (meanZeroLift (Y (e l)))) (a l)‖) := by
  obtain ⟨-, -, hCs, hPs, -⟩ := id hδ
  have hcC : Continuous (fun x : Pos 1 => δ.rC ‖x‖) := hCs.continuous
  have hcP : Continuous (fun v : Pos 1 => δ.rP ‖v‖) := hPs.continuous
  obtain ⟨hρC, hρP, -, -, -, -, -, -, -, -, -, htri, -, hC₀, hR₀, -, -, hDH, -⟩ := id hδ
  obtain ⟨-, -, -, hχc, hsub, -, -⟩ := htri rfl
  have hs' : (0 < s ∧ s < ((1 : ℕ) : ℝ)) ∨ (s = 0 ∧ 2 ≤ 1) := Or.inl ⟨hs, by simpa using hs1⟩
  have hU' : tripleNbhd 1 s = Classical.choose ((lem_perturb 1 s hs').2 rfl) := by
    unfold tripleNbhd
    split_ifs with h
    · rfl
    · exact absurd ⟨hs', rfl⟩ h
  obtain ⟨-, hallP⟩ := Classical.choose_spec ((lem_perturb 1 s hs').2 rfl)
  set K : Set (Config 1 3) := meanZeroLift '' tsupport δ.χ with hKdef
  have hK : IsCompact K := (HasCompactSupport.isCompact hχc).image continuous_meanZeroLift
  have hKU' : K ⊆ Classical.choose ((lem_perturb 1 s hs').2 rfl) := hU' ▸ hsub
  have hK0 : ∀ X ∈ K, IsMeanZero X := by
    rintro X ⟨Y, -, rfl⟩
    exact isMeanZero_meanZeroLift Y
  obtain ⟨hex, -⟩ := hallP lam hlam δ.D δ.H ⟨hDH, fun h => absurd h hs.ne'⟩ δ.ρC δ.ρP
    δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ hρC hρP hC₀ hR₀ (fun h => absurd h hs.ne') K hK hKU' hK0
  obtain ⟨η, hη, hratio⟩ := density_ratio_pair hδ j hε
  have hβ := endpoint_close_triple hs hs1 hδ hReg hDisp hlam (radIn j δ.ρP) (half_pos hη)
  obtain ⟨N₁, hα⟩ := section_triple_map_le hs hs1 hδ hlam hK hsub hK0 hm q
  filter_upwards [hβ, eventually_ge_atTop N₁, eventually_gt_atTop 0] with n hβn hn hn0
  intro Y hY e he a C₀ P₀ hP₀ A hA hAal hAj T hT hAT
  have hwK : ∀ i, ∃ X ∈ K, IsTripleOrbit s lam (3 * n)  X
      (groupOrbitOf s (lam / (3 * n : ℕ)) (tripleInt s lam (3 * n) (Y i))) := fun i => by
    have hNpos : 0 < 3 * n := by omega
    have hwi : IsGroupOrbit s (lam / ((3 * n : ℕ) : ℝ))
        (groupOrbitOf s (lam / (3 * n : ℕ)) (tripleInt s lam (3 * n) (Y i))) ∧
        groupOrbitOf s (lam / (3 * n : ℕ)) (tripleInt s lam (3 * n) (Y i)) 0 =
          tripleInt s lam (3 * n) (Y i) := by
      obtain ⟨w', hw'⟩ := hex (3 * n) hNpos (meanZeroLift (Y i)) ⟨Y i, hY i, rfl⟩
      exact groupOrbitOf_spec_of_exists ⟨w', hw'.1, hw'.2⟩
    exact ⟨meanZeroLift (Y i), ⟨Y i, hY i, rfl⟩, hwi.1, hwi.2⟩
  set w : Fin n → ℝ → Config 1 3 := fun i =>
    groupOrbitOf s (lam / (3 * n : ℕ)) (tripleInt s lam (3 * n) (Y i)) with hw
  have hnn : 0 ≤ stepH δ.H (3 * n) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ht : stepH δ.H (3 * n) ∈ Icc (-stepH δ.H (3 * n)) (stepH δ.H (3 * n)) :=
    ⟨by linarith, le_rfl⟩
  obtain ⟨hh, hmeas, hmap⟩ := hα n hn w hwK (stepH δ.H (3 * n)) ht e he a C₀ P₀ A hA hAal
  refine ⟨hh, ?_⟩
  have hAm : MeasurableSet (scaleC (stepH δ.H (3 * n)) hh '' A) := by
    have hDA : scaleC (stepH δ.H (3 * n)) hh '' A = (scaleC (stepH δ.H (3 * n)) hh).symm ⁻¹' A :=
      (scaleC (stepH δ.H (3 * n)) hh).toEquiv.image_eq_preimage_symm A
    rw [hDA]
    exact (scaleC (stepH δ.H (3 * n)) hh).symm.continuous.measurable hA
  have hψ : Measurable fun y : Fin q → Pos 1 × Pos 1 => ∏ l, ENNReal.ofReal (δ.rC ‖(y l).1‖ *
      δ.rP ‖(y l).2 + tripleU s (velRevL (meanZeroLift (Y (e l)))) (a l)‖) := by
    refine Finset.measurable_prod _ fun l _ => ENNReal.measurable_ofReal.comp ?_
    exact ((hcC.comp (continuous_apply l).fst).mul
      (hcP.comp ((continuous_apply l).snd.add continuous_const))).measurable
  rw [← lintegral_indicator hT]
  refine setLIntegral_le_of_map_le volume volume hAm hmeas hmap (hψ.indicator hT) ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have hzT : scaleC (stepH δ.H (3 * n)) hh (secMap e a (stepH δ.H (3 * n))
      (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n)) (stepH δ.H (3 * n))
        (grpConfig C P w 0)) C₀ P₀ z) ∈ T := by
    convert hAT z hz using 1
    funext l
    simp only [scaleC_apply, secMap, smul_inv_smul₀ hh]
  rw [indicator_of_mem hzT]
  have hall := hAal hz
  have hPall : ∀ i, ‖secP e P₀ z i‖ ≤ radIn j δ.ρP := by
    intro i
    by_cases hi : ∃ l, e l = i
    · obtain ⟨l, rfl⟩ := hi
      rw [secP_apply_e he]
      exact (hAj z hz l).2
    · rw [secP_apply_of_notMem hi]
      exact hP₀ i
  calc ∏ l, ENNReal.ofReal (δ.rC ‖(scaleC (stepH δ.H (3 * n)) hh z l).1‖ *
        δ.rP ‖(scaleC (stepH δ.H (3 * n)) hh z l).2‖)
      ≤ ∏ l, (ENNReal.ofReal (1 + ε) * ENNReal.ofReal (δ.rC ‖(scaleC (stepH δ.H (3 * n)) hh
          (secMap e a (stepH δ.H (3 * n))
            (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n))
              (stepH δ.H (3 * n)) (grpConfig C P w 0)) C₀ P₀ z) l).1‖ *
          δ.rP ‖(scaleC (stepH δ.H (3 * n)) hh
          (secMap e a (stepH δ.H (3 * n))
            (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n))
              (stepH δ.H (3 * n)) (grpConfig C P w 0)) C₀ P₀ z) l).2 + tripleU s (velRevL (meanZeroLift (Y (e l)))) (a l)‖)) := by
        refine Finset.prod_le_prod fun l _ => ?_
        obtain ⟨-, ⟨hb1, hb2⟩⟩ := hβn (secC e (stepH δ.H (3 * n)) C₀ z) (secP e P₀ z) Y hall hPall
          hY (e l) (a l)
        rw [secC_apply_e he] at hb1
        rw [secP_apply_e he] at hb2
        rw [← ENNReal.ofReal_mul (by linarith)]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [scaleC_apply, secMap, secIdx, smul_inv_smul₀ hh]
        refine hratio _ _ _ _ (hAj z hz l).1 (hAj z hz l).2 (lt_of_le_of_lt hb1 (half_lt_self hη)) ?_
        calc ‖((exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n))
                (stepH δ.H (3 * n)) (grpConfig (secC e (stepH δ.H (3 * n)) C₀ z) (secP e P₀ z) w 0)
                (finProdFinEquiv (a l, e l))).2 + tripleU s (velRevL (meanZeroLift (Y (e l)))) (a l)) - (z l).2‖
            = ‖(exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n))
                (stepH δ.H (3 * n)) (grpConfig (secC e (stepH δ.H (3 * n)) C₀ z) (secP e P₀ z) w 0)
                (finProdFinEquiv (a l, e l))).2 - ((z l).2 - tripleU s (velRevL (meanZeroLift (Y (e l)))) (a l))‖ := by
              congr 1; abel
          _ ≤ η / 2 := hb2
          _ < η := half_lt_self hη
    _ = ENNReal.ofReal (1 + ε) ^ q * ∏ l, ENNReal.ofReal (δ.rC ‖(scaleC (stepH δ.H (3 * n)) hh
          (secMap e a (stepH δ.H (3 * n))
            (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n))
              (stepH δ.H (3 * n)) (grpConfig C P w 0)) C₀ P₀ z) l).1‖ *
          δ.rP ‖(scaleC (stepH δ.H (3 * n)) hh
          (secMap e a (stepH δ.H (3 * n))
            (fun C P => exactFlowAt (odeField s lam) (-stepH δ.H (3 * n)) (stepH δ.H (3 * n))
              (stepH δ.H (3 * n)) (grpConfig C P w 0)) C₀ P₀ z) l).2 + tripleU s (velRevL (meanZeroLift (Y (e l)))) (a l)‖) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end KineticRiesz.Impl.LaneC.FailIII
