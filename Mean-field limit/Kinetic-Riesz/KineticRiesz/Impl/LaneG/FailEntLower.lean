module

public import KineticRiesz.Impl.LaneG.FailEntUpper
public import KineticRiesz.Impl.LaneG.FailEntEndpoint

/-!
# th:failure (iv), node Fiv2 (part d4-3): the Jensen lower bound for `Q°` (lane F)

Source: sec:jointentropy, l.6452-6463: "Volume preservation transfers it to either endpoint and
hence to the mixture. Conversely the total volume of the central support is at most ... The two
images have at most twice that volume. Write `V` for the volume of the endpoint union ... By
Jensen's inequality on the union, `-log V - N log‖f°‖∞ ≤ H(Q°_N | (f°)^{⊗N})`."

* `measurable_exactFlowAt`: the exact motion is measurable (from G's proved `failure_I2_iface`);
* `measurePreserving_phaseMap`, `map_phaseMap_le` (the `S`-transfer of the `+h` endpoint, `S` a
  linear isometry: carrier, Lebesgue bound, volume, relabelling);
* `prodLaw_le_pow`: `(f^{⊗N})(A) ≤ ‖f‖∞^N vol(A)`;
* `neg_log_le_klDiv_symmLaw_of_carrier`: if `μ` is carried by `T`, and the relabelled copies of
  `T` are among `|R|` of them, then `-log(|R| ‖f‖∞^N V) ≤ KL(symmLaw μ | f^{⊗N})` for any
  `V ≥ vol T`. When `symmLaw μ` is not absolutely continuous the KL is `∞`; otherwise `μ` has a
  density supported in `T` and `neg_log_le_klDiv_symmLaw` applies.

All UNCONDITIONAL. Proof-internal helpers for th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter Real InformationTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal Nat Finset

variable {d N : ℕ}

/-- The exact motion on `[-h, h]` is measurable. -/
theorem measurable_exactFlowAt {s lam h : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (hlam : 0 < lam) (hh : 0 ≤ h) {t : ℝ} (ht : t ∈ Icc (-h) h) :
    Measurable (exactFlowAt (odeField s lam) (-h) h t : Config d N → Config d N) := by
  classical
  obtain ⟨Φ, hsolm, hΦm, hagree, -⟩ := failure_I2_iface d N s lam h hs hlam hh
  have hsolm' : MeasurableSet (solSet d N s lam h) := hsolm
  rw [funext (exactFlowAt_eq_piecewise hagree ht)]
  exact (hΦm t).piecewise hsolm' measurable_id

/-- The phase map of a linear isometry, member by member. -/
@[expose] def phaseMap (L : Pos d ≃ₗᵢ[ℝ] Pos d) (Z : Config d N) : Config d N :=
  fun i => (L (Z i).1, L (Z i).2)

theorem phaseMap_symm_phaseMap (L : Pos d ≃ₗᵢ[ℝ] Pos d) (Z : Config d N) :
    phaseMap L.symm (phaseMap L Z) = Z := by
  funext i; simp [phaseMap]

theorem phaseMap_comp_perm (L : Pos d ≃ₗᵢ[ℝ] Pos d) (Z : Config d N) (σ : Fin N → Fin N) :
    phaseMap L (Z ∘ σ) = phaseMap L Z ∘ σ := rfl

theorem measurePreserving_phaseMap (L : Pos d ≃ₗᵢ[ℝ] Pos d) :
    MeasurePreserving (phaseMap (N := N) L) volume volume := by
  have hL : MeasurePreserving (fun z : Phase d => (L z.1, L z.2)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (L.measurePreserving).prod L.measurePreserving
  exact measurePreserving_pi (fun _ : Fin N => (volume : Measure (Phase d)))
    (fun _ => volume) fun _ => hL

theorem measurable_phaseMap' (L : Pos d ≃ₗᵢ[ℝ] Pos d) : Measurable (phaseMap (N := N) L) :=
  (measurePreserving_phaseMap L).measurable

/-- The `S`-transfer: carrier, Lebesgue bound and volume pass to the image under `phaseMap L`. -/
theorem map_phaseMap_le (L : Pos d ≃ₗᵢ[ℝ] Pos d) {μ : Measure (Config d N)}
    {T : Set (Config d N)} (hT : MeasurableSet T) {K : ℝ}
    (hμ : ∀ A, MeasurableSet A → μ A ≤ ENNReal.ofReal K * volume (A ∩ T)) (hμT : μ Tᶜ = 0) :
    MeasurableSet (phaseMap L.symm ⁻¹' T) ∧ volume (phaseMap L.symm ⁻¹' T) = volume T ∧
      (μ.map (phaseMap L)) (phaseMap L.symm ⁻¹' T)ᶜ = 0 ∧
      ∀ A, MeasurableSet A → (μ.map (phaseMap L)) A ≤
        ENNReal.ofReal K * volume (A ∩ phaseMap L.symm ⁻¹' T) := by
  have hP := measurePreserving_phaseMap (N := N) L
  have hPs := measurePreserving_phaseMap (N := N) L.symm
  have hpre : ∀ B : Set (Config d N), phaseMap L ⁻¹' (phaseMap L.symm ⁻¹' B) = B := fun B => by
    ext Z; simp [phaseMap_symm_phaseMap]
  have hTm : MeasurableSet (phaseMap L.symm ⁻¹' T) := hPs.measurable hT
  refine ⟨hTm, hPs.measure_preimage hT.nullMeasurableSet, ?_, fun A hA => ?_⟩
  · rw [Measure.map_apply hP.measurable hTm.compl, preimage_compl, hpre]; exact hμT
  · rw [Measure.map_apply hP.measurable hA]
    refine (hμ _ (hP.measurable hA)).trans (le_of_eq ?_)
    congr 1
    rw [← hpre T, ← preimage_inter, hpre T,
      hP.measure_preimage (hA.inter hTm).nullMeasurableSet]

/-- Relabelling commutes with the transfer. -/
theorem comp_mem_phaseMap_preimage_iff (L : Pos d ≃ₗᵢ[ℝ] Pos d) (T : Set (Config d N))
    (Z : Config d N) (σ : Fin N → Fin N) :
    Z ∘ σ ∈ phaseMap L.symm ⁻¹' T ↔ phaseMap L.symm Z ∘ σ ∈ T := Iff.rfl

/-- `(f^{⊗N})(A) ≤ M^N vol(A)` for `f ≤ M`. -/
theorem prodLaw_le_pow {f : Phase d → ℝ} (hf : IsProbDensity f) {M : ℝ} (hfM : ∀ z, f z ≤ M)
    (A : Set (Config d N)) : prodLaw f N A ≤ ENNReal.ofReal (M ^ N) * volume A := by
  have : SigmaFinite (volume : Measure (Phase d)) := Measure.prod.instSigmaFinite
  rw [KineticRiesz.Impl.LaneE.Criterion.prodLaw_eq_withDensity hf N]
  rw [withDensity_apply' _ A, ← setLIntegral_const]
  refine lintegral_mono fun Z => ENNReal.ofReal_le_ofReal ?_
  have h2 : ∏ i : Fin N, f (Z i) ≤ ∏ _i : Fin N, M :=
    Finset.prod_le_prod₀ (fun i _ => hf.1 _) (fun i _ => hfM _)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
  exact h2

/-- Jensen lower bound for a label average, with the `KL = ∞` branch. -/
theorem neg_log_le_klDiv_symmLaw_of_carrier {f : Phase d → ℝ} (hf : IsProbDensity f) {M : ℝ}
    (hfM : ∀ z, f z ≤ M) {μ : Measure (Config d N)} [IsProbabilityMeasure μ]
    {T : Set (Config d N)} (hT : MeasurableSet T) (hμT : μ Tᶜ = 0)
    (R : Finset (Equiv.Perm (Fin N)))
    (hR : ∀ σ : Equiv.Perm (Fin N), ∃ ρ ∈ R,
      (fun Z : Config d N => Z ∘ σ.symm) ⁻¹' T = (fun Z : Config d N => Z ∘ ρ.symm) ⁻¹' T)
    {V : ℝ} (hV0 : 0 ≤ V) (hV : volume T ≤ ENNReal.ofReal V) :
    ENNReal.ofReal (-log (#R * (M ^ N * V))) ≤ klDiv (symmLaw μ) (prodLaw f N) := by
  have := KineticRiesz.LaneE.prodLaw_isProbabilityMeasure hf N
  set ν := prodLaw f N with hνdef
  by_cases hac : symmLaw μ ≪ ν
  swap
  · rw [klDiv_of_not_ac hac]; exact le_top
  have hμac : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun A hA h0 =>
    measure_eq_zero_of_symmLaw hA (hac h0)
  set r := μ.rnDeriv ν with hr
  have hrm : Measurable r := Measure.measurable_rnDeriv μ ν
  have heq := Measure.withDensity_rnDeriv_eq μ ν hμac
  have hrfin : ∀ᵐ x ∂ν, r x < ∞ := Measure.rnDeriv_lt_top μ ν
  have hr0 : ∀ᵐ x ∂ν, x ∉ T → r x = 0 := by
    have h1 : ∫⁻ x in Tᶜ, r x ∂ν = 0 :=
      le_antisymm ((Measure.setLIntegral_rnDeriv_le Tᶜ).trans hμT.le) bot_le
    rw [setLIntegral_eq_zero_iff hT.compl hrm] at h1
    filter_upwards [h1] with x hx hxT using hx hxT
  set h : Config d N → ℝ := T.indicator fun Z => (r Z).toReal with hh
  have hm : Measurable h := hrm.ennreal_toReal.indicator hT
  have h0 : ∀ Z, 0 ≤ h Z := fun Z => by
    simp only [hh]; by_cases hZ : Z ∈ T
    · rw [indicator_of_mem hZ]; exact ENNReal.toReal_nonneg
    · rw [indicator_of_notMem hZ]
  have hoff : ∀ Z ∉ T, h Z = 0 := fun Z hZ => by simp only [hh, indicator_of_notMem hZ]
  have hμeq : μ = ν.withDensity fun Z => ENNReal.ofReal (h Z) := by
    conv_lhs => rw [← heq]
    refine withDensity_congr_ae ?_
    filter_upwards [hrfin, hr0] with x hx1 hx2
    simp only [hh]
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx, ENNReal.ofReal_toReal hx1.ne]
    · rw [indicator_of_notMem hx, ENNReal.ofReal_zero]; exact hx2 hx
  have : IsProbabilityMeasure (ν.withDensity fun Z => ENNReal.ofReal (h Z)) := hμeq ▸ inferInstance
  have hlow := neg_log_le_klDiv_symmLaw (KineticRiesz.LaneE.prodLaw_isSymmetric hf N) hm h0 hT
    hoff R hR
  rw [← hμeq] at hlow
  refine le_trans (ENNReal.ofReal_le_ofReal (neg_le_neg (log_le_log ?_ ?_))) hlow
  · -- positivity of `|R| ν(T)`
    obtain ⟨ρ, hρ, -⟩ := hR 1
    have hR0 : (0 : ℝ) < #R := by exact_mod_cast Finset.card_pos.2 ⟨ρ, hρ⟩
    have hμT1 : μ T = 1 := (prob_compl_eq_zero_iff hT).1 hμT
    have hνT : ν T ≠ 0 := fun h0 => by
      have := hμac h0; rw [hμT1] at this; exact one_ne_zero this
    have : 0 < ν.real T := ENNReal.toReal_pos hνT (measure_ne_top _ _)
    exact mul_pos hR0 this
  · have hM0 : 0 ≤ M := (hf.1 0).trans (hfM 0)
    have h1 : ν T ≤ ENNReal.ofReal (M ^ N * V) := by
      rw [ENNReal.ofReal_mul (pow_nonneg hM0 N)]
      exact (prodLaw_le_pow hf hfM T).trans (by gcongr)
    have h2 : ν.real T ≤ M ^ N * V := by
      rw [measureReal_def, ← ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hM0 N) hV0)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

end KineticRiesz.Impl.LaneG.FailEnt
