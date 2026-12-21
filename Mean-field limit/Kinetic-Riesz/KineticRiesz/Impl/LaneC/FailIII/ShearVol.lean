module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Group.Prod
public import KineticRiesz.Frozen.Shared.Pos

/-!
# th:failure (iii), node Fiii3: change of variables on the allowed sections

Source l.6331-6344: on each allowed section the endpoint map `F` (scaled variables `(C/h, P)`) is a
translation followed, up to an error of Lipschitz constant `o(1)`, by the product `L` of `k` shears
`(c, p) ↦ (c ± p, p)`; hence `|det DF| = 1 + O_k(h² L_N)` a.e. "Thus we can change variables on the section".

Route (PRD proposal, see Workers/C/notes/FAIL_III_PLAN.txt): the a.e. Jacobian is not needed. We use
Mathlib's `addHaar_image_le_mul_of_det_lt` with `A = id` for the left inverse of
`Φ = L⁻¹ (F - T)`, which approximates the identity on `Φ '' A`. This gives directly the consequence the
source draws from the Jacobian bound, the one-sided change of variables
`(vol|_A).map F ≤ m • vol` for every `m > 1` once the Lipschitz constant of the error is small.
No differentiability (Rademacher) is used. Shears and translations preserve Lebesgue measure.

* `approx_id_left_inv`, `aemeasurable_of_lip_disp`, `map_restrict_le_of_lip_disp` (generic);
* `shearK` (the product of `k` shears, `σ i = ±1`), `measurePreserving_shearK`, `norm_shearK_le`;
* `map_restrict_shear_le` (the node). Author C, reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map whose displacement `Φ z - z` is `η`-Lipschitz on `A` (`η ≤ 1/2`) is injective on `A`, and its
left inverse approximates the identity on `Φ '' A` with constant `2 η`. -/
theorem approx_id_left_inv {Φ : E → E} {A : Set E} {η : ℝ≥0} (hη : η ≤ 1 / 2)
    (hΦ : LipschitzOnWith η (fun z => Φ z - z) A) :
    InjOn Φ A ∧ ApproximatesLinearOn (Function.invFunOn Φ A) (ContinuousLinearMap.id ℝ E) (Φ '' A)
      (2 * η) := by
  have hη' : (η : ℝ) ≤ 1 / 2 := by exact_mod_cast hη
  have key : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ 2 * ‖Φ x - Φ y‖ := by
    intro x hx y hy
    have h1 : ‖(Φ x - x) - (Φ y - y)‖ ≤ η * ‖x - y‖ := hΦ.norm_sub_le hx hy
    have h2 : ‖x - y‖ ≤ ‖Φ x - Φ y‖ + ‖(Φ x - x) - (Φ y - y)‖ := by
      have e : x - y = (Φ x - Φ y) - ((Φ x - x) - (Φ y - y)) := by abel
      rw [e]
      exact norm_sub_le _ _
    have h3 : (η : ℝ) * ‖x - y‖ ≤ 1 / 2 * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right hη' (norm_nonneg _)
    linarith
  have hinj : InjOn Φ A := by
    intro x hx y hy hxy
    have := key x hx y hy
    rw [hxy, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  refine ⟨hinj, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [hinj.leftInvOn_invFunOn hx, hinj.leftInvOn_invFunOn hy, ContinuousLinearMap.id_apply]
  have h1 : ‖(Φ x - x) - (Φ y - y)‖ ≤ η * ‖x - y‖ := hΦ.norm_sub_le hx hy
  have e : x - y - (Φ x - Φ y) = -((Φ x - x) - (Φ y - y)) := by abel
  rw [e, norm_neg]
  calc ‖(Φ x - x) - (Φ y - y)‖ ≤ η * ‖x - y‖ := h1
    _ ≤ η * (2 * ‖Φ x - Φ y‖) := mul_le_mul_of_nonneg_left (key x hx y hy) η.2
    _ = ((2 * η : ℝ≥0) : ℝ) * ‖Φ x - Φ y‖ := by push_cast; ring

omit [NormedSpace ℝ E] in
/-- A map with Lipschitz displacement on `A` is continuous on `A`. -/
theorem continuousOn_of_lip_disp {Φ : E → E} {A : Set E} {η : ℝ≥0}
    (hΦ : LipschitzOnWith η (fun z => Φ z - z) A) : ContinuousOn Φ A := by
  have e : Φ = fun z => (Φ z - z) + z := by funext z; abel
  rw [e]
  exact hΦ.continuousOn.add continuousOn_id

omit [NormedSpace ℝ E] in
theorem aemeasurable_of_lip_disp [MeasurableSpace E] [BorelSpace E] {Φ : E → E}
    {A : Set E} {η : ℝ≥0} (μ : Measure E) (hA : MeasurableSet A)
    (hΦ : LipschitzOnWith η (fun z => Φ z - z) A) : AEMeasurable Φ (μ.restrict A) :=
  (continuousOn_of_lip_disp hΦ).aemeasurable hA

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- One-sided change of variables for approximate identities: for every `m > 1` there is `η₀ > 0`
such that a map with `η`-Lipschitz displacement on a measurable `A`, `η ≤ η₀`, pushes `μ|_A` below
`m • μ`. -/
theorem map_restrict_le_of_lip_disp (μ : Measure E) [μ.IsAddHaarMeasure] {m : ℝ≥0} (hm : 1 < m) :
    ∃ η₀ : ℝ≥0, 0 < η₀ ∧ ∀ (A : Set E) (Φ : E → E) (η : ℝ≥0), η ≤ η₀ → MeasurableSet A →
      LipschitzOnWith η (fun z => Φ z - z) A → (μ.restrict A).map Φ ≤ (m : ℝ≥0∞) • μ := by
  have hdet : ENNReal.ofReal |(ContinuousLinearMap.id ℝ E).det| < m := by
    have : (ContinuousLinearMap.id ℝ E).det = 1 := LinearMap.det_id
    rw [this, abs_one, ENNReal.ofReal_one]
    exact_mod_cast hm
  obtain ⟨u, hu0, hu⟩ :=
    (mem_nhdsGT_iff_exists_Ioo_subset).1 (addHaar_image_le_mul_of_det_lt μ _ hdet)
  have hu0' : (0 : ℝ≥0) < u := hu0
  set δ : ℝ≥0 := u / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδu : δ < u := by rw [hδ]; exact NNReal.half_lt_self hu0'.ne'
  have hPδ := hu ⟨hδpos, hδu⟩
  refine ⟨min (1 / 2) (δ / 2), lt_min (by norm_num) (by positivity), ?_⟩
  intro A Φ η hη hA hL
  have hη2 : η ≤ 1 / 2 := hη.trans (min_le_left _ _)
  have h2δ : 2 * η ≤ δ := by
    have : η ≤ δ / 2 := hη.trans (min_le_right _ _)
    calc 2 * η ≤ 2 * (δ / 2) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = δ := by rw [mul_div_cancel₀ _ two_ne_zero]
  obtain ⟨hinj, happ⟩ := approx_id_left_inv hη2 hL
  have hmeas : AEMeasurable Φ (μ.restrict A) := aemeasurable_of_lip_disp μ hA hL
  rw [Measure.le_iff]
  intro S hS
  rw [Measure.map_apply_of_aemeasurable hmeas hS, Measure.restrict_apply' hA, Measure.smul_apply,
    smul_eq_mul]
  have hset : Φ ⁻¹' S ∩ A = Function.invFunOn Φ A '' (S ∩ Φ '' A) := by
    ext x
    constructor
    · rintro ⟨hxS, hxA⟩
      exact ⟨Φ x, ⟨hxS, x, hxA, rfl⟩, hinj.leftInvOn_invFunOn hxA⟩
    · rintro ⟨_, ⟨huS, y, hyA, rfl⟩, rfl⟩
      rw [hinj.leftInvOn_invFunOn hyA]
      exact ⟨huS, hyA⟩
  rw [hset]
  calc μ (Function.invFunOn Φ A '' (S ∩ Φ '' A)) ≤ m * μ (S ∩ Φ '' A) :=
        hPδ _ _ ((happ.mono_set inter_subset_right).mono_num h2δ)
    _ ≤ m * μ S := by gcongr; exact inter_subset_left

end Generic

section Shear

variable {d k : ℕ}

/-- The product of the `k` shears `(c, p) ↦ (c + σ_i p, p)`. -/
@[expose] def shearK (σ : Fin k → ℝ) (z : Fin k → Pos d × Pos d) : Fin k → Pos d × Pos d :=
  fun i => ((z i).1 + σ i • (z i).2, (z i).2)

theorem shearK_add (σ : Fin k → ℝ) (z z' : Fin k → Pos d × Pos d) :
    shearK σ (z + z') = shearK σ z + shearK σ z' := by
  funext i
  simp only [shearK, Pi.add_apply, Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk]
  congr 1
  abel

theorem shearK_sub (σ : Fin k → ℝ) (z z' : Fin k → Pos d × Pos d) :
    shearK σ (z - z') = shearK σ z - shearK σ z' := by
  funext i
  simp only [shearK, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, smul_sub, Prod.mk_sub_mk]
  congr 1
  abel

theorem shearK_neg_shearK (σ : Fin k → ℝ) (z : Fin k → Pos d × Pos d) :
    shearK (-σ) (shearK σ z) = z := by
  funext i
  simp only [shearK, Pi.neg_apply, neg_smul]
  ext <;> simp

theorem shearK_shearK_neg (σ : Fin k → ℝ) (z : Fin k → Pos d × Pos d) :
    shearK σ (shearK (-σ) z) = z := by
  simpa using shearK_neg_shearK (-σ) z

theorem continuous_shearK (σ : Fin k → ℝ) : Continuous (shearK (d := d) σ) := by
  unfold shearK
  fun_prop

theorem norm_shearK_le (σ : Fin k → ℝ) (hσ : ∀ i, |σ i| ≤ 1) (z : Fin k → Pos d × Pos d) :
    ‖shearK σ z‖ ≤ 2 * ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hz1 : ‖(z i).1‖ ≤ ‖z‖ := (norm_fst_le (z i)).trans (norm_le_pi_norm z i)
  have hz2 : ‖(z i).2‖ ≤ ‖z‖ := (norm_snd_le (z i)).trans (norm_le_pi_norm z i)
  have hs : ‖σ i • (z i).2‖ ≤ ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |σ i| * ‖(z i).2‖ ≤ 1 * ‖(z i).2‖ :=
          mul_le_mul_of_nonneg_right (hσ i) (norm_nonneg _)
      _ ≤ ‖z‖ := by rw [one_mul]; exact hz2
  simp only [shearK, Prod.norm_def]
  refine max_le ?_ (by linarith [norm_nonneg z])
  linarith [norm_add_le (z i).1 (σ i • (z i).2)]

theorem measurePreserving_shear1 (a : ℝ) :
    MeasurePreserving (fun z : Pos d × Pos d => (z.1 + a • z.2, z.2)) volume volume := by
  rw [Measure.volume_eq_prod]
  have hS : MeasurePreserving (fun p : Pos d × Pos d => (p.1, p.2 + a • p.1))
      ((volume : Measure (Pos d)).prod volume) ((volume : Measure (Pos d)).prod volume) :=
    (MeasurePreserving.id (volume : Measure (Pos d))).skew_product
      (g := fun v x => x + a • v) (measurable_snd.add (measurable_fst.const_smul a))
      (Filter.Eventually.of_forall fun v => (measurePreserving_add_right volume (a • v)).map_eq)
  have e : (fun z : Pos d × Pos d => (z.1 + a • z.2, z.2)) =
      Prod.swap ∘ (fun p : Pos d × Pos d => (p.1, p.2 + a • p.1)) ∘ Prod.swap := by
    funext p
    rfl
  rw [e]
  exact Measure.measurePreserving_swap.comp (hS.comp Measure.measurePreserving_swap)

theorem measurePreserving_shearK (σ : Fin k → ℝ) :
    MeasurePreserving (shearK (d := d) σ) volume volume := by
  rw [volume_pi]
  exact measurePreserving_pi _ _ fun i => measurePreserving_shear1 (σ i)

/-- Fiii3 (node): one-sided change of variables on a section. For every `m > 1` there is `η₀ > 0`
such that, whenever on a measurable section `A` the map `F` is a translation `T` plus the product of
shears `shearK σ` (`|σ i| ≤ 1`) plus an error `R` with Lipschitz constant `η ≤ η₀` (sup norms, as in
lem:perturb), the push-forward of Lebesgue measure on `A` is at most `m` times Lebesgue measure. -/
theorem map_restrict_shear_le {m : ℝ≥0} (hm : 1 < m) :
    ∃ η₀ : ℝ≥0, 0 < η₀ ∧ ∀ (σ : Fin k → ℝ), (∀ i, |σ i| ≤ 1) →
      ∀ (T : Fin k → Pos d × Pos d) (A : Set (Fin k → Pos d × Pos d))
        (F R : (Fin k → Pos d × Pos d) → Fin k → Pos d × Pos d) (η : ℝ≥0), η ≤ η₀ →
        MeasurableSet A → LipschitzOnWith η R A → (∀ z ∈ A, F z = T + shearK σ z + R z) →
        ((volume : Measure (Fin k → Pos d × Pos d)).restrict A).map F ≤ (m : ℝ≥0∞) • volume := by
  have : (volume : Measure (Pos d × Pos d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have : (volume : Measure (Fin k → Pos d × Pos d)).IsAddHaarMeasure := by
    rw [volume_pi]; exact Measure.pi.isAddHaarMeasure _
  obtain ⟨η₁, hη₁, hgen⟩ := map_restrict_le_of_lip_disp
    (volume : Measure (Fin k → Pos d × Pos d)) hm
  refine ⟨η₁ / 2, by positivity, ?_⟩
  intro σ hσ T A F R η hη hA hR hF
  have hσ' : ∀ i, |(-σ) i| ≤ 1 := fun i => by simpa using hσ i
  set Φ : (Fin k → Pos d × Pos d) → Fin k → Pos d × Pos d := fun z => shearK (-σ) (F z - T) with hΦ
  have hΦA : ∀ z ∈ A, Φ z - z = shearK (-σ) (R z) := by
    intro z hz
    simp only [hΦ, hF z hz]
    rw [show T + shearK σ z + R z - T = shearK σ z + R z by abel, shearK_add, shearK_neg_shearK]
    abel
  have hL : LipschitzOnWith (2 * η) (fun z => Φ z - z) A := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm, hΦA x hx, hΦA y hy, ← shearK_sub]
    calc ‖shearK (-σ) (R x - R y)‖ ≤ 2 * ‖R x - R y‖ := norm_shearK_le _ hσ' _
      _ ≤ 2 * (η * ‖x - y‖) := by gcongr; exact hR.norm_sub_le hx hy
      _ = ((2 * η : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring
  have h2η : 2 * η ≤ η₁ := by
    calc 2 * η ≤ 2 * (η₁ / 2) := mul_le_mul_of_nonneg_left hη (by positivity)
      _ = η₁ := by rw [mul_div_cancel₀ _ two_ne_zero]
  have hmapΦ := hgen A Φ (2 * η) h2η hA hL
  have hΦmeas : AEMeasurable Φ ((volume : Measure (Fin k → Pos d × Pos d)).restrict A) :=
    aemeasurable_of_lip_disp _ hA hL
  set G : (Fin k → Pos d × Pos d) → Fin k → Pos d × Pos d := fun w => T + shearK σ w with hG
  have hGmp : MeasurePreserving G volume volume :=
    (measurePreserving_add_left volume T).comp (measurePreserving_shearK σ)
  have hFG : F =ᵐ[(volume : Measure (Fin k → Pos d × Pos d)).restrict A] G ∘ Φ := by
    refine (ae_restrict_iff' hA).2 (Filter.Eventually.of_forall fun z hz => ?_)
    simp only [Function.comp_apply, hG, hΦ, shearK_shearK_neg]
    abel
  have hGae : AEMeasurable G (((volume : Measure (Fin k → Pos d × Pos d)).restrict A).map Φ) :=
    hGmp.measurable.aemeasurable
  rw [Measure.map_congr hFG, ← AEMeasurable.map_map_of_aemeasurable hGae hΦmeas]
  calc (((volume : Measure (Fin k → Pos d × Pos d)).restrict A).map Φ).map G
      ≤ ((m : ℝ≥0∞) • (volume : Measure (Fin k → Pos d × Pos d))).map G :=
        Measure.map_mono hmapΦ hGmp.measurable
    _ = (m : ℝ≥0∞) • volume := by
      rw [Measure.map_smul, hGmp.map_eq]
      exact hGmp.measurable.aemeasurable

end Shear

end KineticRiesz.Impl.LaneC.FailIII
