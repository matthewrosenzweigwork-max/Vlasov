module

public import KineticRiesz.Impl.LaneE.X5dOsgood
public import KineticRiesz.Impl.LaneA.RieszUniqLip

/-!
# th:main approximation chain, X5d.5: the eq:super field inequality (source l.9293-9320)

Above Coulomb (`d - 2 < s < d - 1`) with the second sum of eq:slabs. "For an unchanged initial density
`F_0^i` the two transported densities differ, after integrating in velocity, by at most `C_{M,T} D(t)`
... This bounds the force difference for the local part of the kernel by its `L¹` norm times
`C_{M,T} D(t)`. For the remaining smooth part `K_1` ... `≤ ‖∇K_1‖_∞ D(t)`. Together with eq:mass this
gives `‖E^i_t - E^j_t‖_∞ ≤ C_{M,T}(δ^{1-α/d} + D(t))`. The same inequality holds for `D(t) > 1` by
boundedness."

Here `Φ` is a characteristic solution for `f₀` (representative `g` with both slab sums finite) and
`Φ'` one for another density `F₀`. The constant depends only on `f₀, g, T` and the explicit bounds
`R` (spatial densities), `L` (field Lipschitz constants) and `M` (masses), not on `F₀, Φ, Φ'`.
The same-density part is Lane B's `density_gap` with Lane A's kernel split (`near_gap`, `far_gap`),
as in `LaneA.rieszCharSol_eqOn_of_gt`; the change of density is X5d.1.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5d

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Same initial measure `ν`, two position maps: the near part is paid by the gap `E` of the spatial
densities, the far part by the displacement `D` (Lane A's `near_gap` and `far_gap`). -/
theorem same_density_gap (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d) {R M : ℝ≥0}
    {ν : Measure (Phase d)} (hM : ν univ ≤ M) {X X' : Phase d → Pos d} (hX : Measurable X)
    (hX' : Measurable X') (hρ : ν.map X ≤ (R : ℝ≥0∞) • volume) {r r' : Pos d → ℝ}
    (hr : Measurable r) (hr' : Measurable r') (hr0 : ∀ y, 0 ≤ r y) (hr0' : ∀ y, 0 ≤ r' y)
    (hνr : ν.map X = volume.withDensity fun y => ENNReal.ofReal (r y))
    (hνr' : ν.map X' = volume.withDensity fun y => ENNReal.ofReal (r' y))
    {E : ℝ} (hE0 : 0 ≤ E) (hE : ∀ y, |r y - r' y| ≤ E) (x' : Pos d)
    (hK : Integrable (fun y => rieszForce s (x' - y)) (ν.map X))
    (hK' : Integrable (fun y => rieszForce s (x' - y)) (ν.map X'))
    {D : ℝ} (hD0 : 0 < D) (hD : D ≤ 1 / 6) (hXX : ∀ w, ‖X w - X' w‖ ≤ D) :
    ‖rieszField s (ν.map X) x' - rieszField s (ν.map X') x'‖ ≤
      E * LaneA.nearConst d s + ((s + 3) * 2 ^ (s + 2) * D * M +
        R * (d * volume.real (ball (0 : Pos d) 1) * (2 ^ (d - 1) * (2 * D)))) := by
  have hmn : Measurable (fun y => LaneA.nearCut s (x' - y)) :=
    (LaneA.measurable_nearCut s).comp (measurable_const.sub measurable_id)
  have hmf : Measurable (fun y => LaneA.farCut s (x' - y)) :=
    (LaneA.measurable_farCut s).comp (measurable_const.sub measurable_id)
  have hn := hK.norm.mono' hmn.aestronglyMeasurable
    (ae_of_all _ fun y => LaneA.norm_nearCut_le_norm s _)
  have hn' := hK'.norm.mono' hmn.aestronglyMeasurable
    (ae_of_all _ fun y => LaneA.norm_nearCut_le_norm s _)
  have hf := hK.norm.mono' hmf.aestronglyMeasurable
    (ae_of_all _ fun y => LaneA.norm_farCut_le_norm s _)
  have hf' := hK'.norm.mono' hmf.aestronglyMeasurable
    (ae_of_all _ fun y => LaneA.norm_farCut_le_norm s _)
  have hsplit : ∀ (μ : Measure (Pos d)), Integrable (fun y => LaneA.nearCut s (x' - y)) μ →
      Integrable (fun y => LaneA.farCut s (x' - y)) μ →
      rieszField s μ x' = ∫ y, LaneA.nearCut s (x' - y) ∂μ + ∫ y, LaneA.farCut s (x' - y) ∂μ := by
    intro μ h1 h2
    unfold rieszField
    rw [← integral_add h1 h2]
    congr 1; funext y; rw [LaneA.nearCut_add_farCut]
  have hnear : ‖∫ y, LaneA.nearCut s (x' - y) ∂(ν.map X) - ∫ y, LaneA.nearCut s (x' - y) ∂(ν.map X')‖ ≤
      E * LaneA.nearConst d s := by
    rw [hνr, hνr'] at *
    exact LaneA.near_gap hd hsd hr hr' hr0 hr0' x' hn hn' hE0 hE
  have hfar := LaneA.far_gap hd hs hM hX hX' hρ x' hf hf' hD0 hD hXX
  rw [hsplit _ hn hf, hsplit _ hn' hf']
  calc ‖(∫ y, LaneA.nearCut s (x' - y) ∂(ν.map X) + ∫ y, LaneA.farCut s (x' - y) ∂(ν.map X)) -
        (∫ y, LaneA.nearCut s (x' - y) ∂(ν.map X') + ∫ y, LaneA.farCut s (x' - y) ∂(ν.map X'))‖
      = ‖(∫ y, LaneA.nearCut s (x' - y) ∂(ν.map X) - ∫ y, LaneA.nearCut s (x' - y) ∂(ν.map X')) +
        (∫ y, LaneA.farCut s (x' - y) ∂(ν.map X) - ∫ y, LaneA.farCut s (x' - y) ∂(ν.map X'))‖ := by
        congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hnear hfar)

/-- The field bound of a characteristic solution with explicit density and mass bounds. -/
noncomputable def superB (d : ℕ) (s : ℝ) (R M : ℝ≥0) : ℝ :=
  R * (LaneA.ballConst d / ((d : ℝ) - (s + 1))) + M

theorem superB_nonneg {s : ℝ} (hsd : s + 1 < d) (R M : ℝ≥0) : 0 ≤ superB d s R M :=
  add_nonneg (mul_nonneg R.coe_nonneg (div_nonneg (LaneA.ballConst_nonneg d) (by linarith)))
    M.coe_nonneg

/-- Mass bound of a position marginal of `pushDensity`. -/
theorem pushDensity_map_fst_univ_le {f₀ : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {t : ℝ}
    (hΦ : Measurable (Φ t)) {M : ℝ≥0}
    (hM : (volume.withDensity fun z => ENNReal.ofReal (f₀ z)) univ ≤ M) :
    ((pushDensity f₀ Φ t).map Prod.fst) univ ≤ M := by
  rw [LaneA.pushDensity_map_fst f₀ hΦ, Measure.map_apply
    (show Measurable fun z => (Φ t z).1 from measurable_fst.comp hΦ) MeasurableSet.univ, preimage_univ]
  exact hM

/-- X5d.5, the eq:super field inequality (l.9293-9320), above Coulomb. The constant `C` depends
only on `f₀, g, T, R, L, M`. For every characteristic solution `Φ` of `f₀` and `Φ'` of a
nonnegative integrable `F₀` on `[0, T]`, with masses `≤ M`, spatial densities of `f₀` by `Φ`, of
`f₀` by `Φ'` and of `F₀` by `Φ'` at most `R`, and both fields `L`-Lipschitz on `[0, T]`:
whenever `∫ |f₀ - F₀| ≤ δ` (`δ > 0`), `‖Φ t - Φ' t‖ ≤ D` (`D > 0`) and `‖x - x'‖ ≤ D`,
`‖E_t x - E'_t x'‖ ≤ C (δ^{1-(s+1)/d} + D)`. -/
theorem norm_rieszField_sub_le_super (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s)
    (hsd : s < (d : ℝ) - 1) (hsd2 : (d : ℝ) - 2 < s) {f₀ : Phase d → ℝ} (hf₀0 : ∀ z, 0 ≤ f₀ z)
    {g : Phase d → ℝ} (hgf : g =ᵐ[volume] f₀)
    (hsup : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤)
    (hlipg : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (g z) (g z') / edist z z') < ⊤)
    (T : ℝ) (R L M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F₀ : Phase d → ℝ) (Φ Φ' : ℝ → Phase d → Phase d),
      Integrable f₀ → Integrable F₀ → (∀ z, 0 ≤ F₀ z) →
      IsRieszCharSol s f₀ T Φ → IsRieszCharSol s F₀ T Φ' →
      (volume.withDensity fun z => ENNReal.ofReal (f₀ z)) univ ≤ M →
      (volume.withDensity fun z => ENNReal.ofReal (F₀ z)) univ ≤ M →
      (∀ t ∈ Icc (0 : ℝ) T, (pushDensity f₀ Φ t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T, (pushDensity f₀ Φ' t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T, (pushDensity F₀ Φ' t).map Prod.fst ≤ (R : ℝ≥0∞) • volume) →
      (∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (rieszField s ((pushDensity f₀ Φ t).map Prod.fst))) →
      (∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (rieszField s ((pushDensity F₀ Φ' t).map Prod.fst))) →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ δ : ℝ, 0 < δ → ∫ z, |f₀ z - F₀ z| ≤ δ →
      ∀ D : ℝ, 0 < D → (∀ z, ‖Φ t z - Φ' t z‖ ≤ D) → ∀ x x' : Pos d, ‖x - x'‖ ≤ D →
      ‖rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x -
          rieszField s ((pushDensity F₀ Φ' t).map Prod.fst) x'‖ ≤
        C * (δ ^ (1 - (s + 1) / d) + D) := by
  have hd1 : 1 ≤ d := by omega
  have hs1 : s + 1 < d := by linarith
  set B : ℝ≥0 := ⟨superB d s R M, superB_nonneg hs1 R M⟩ with hBdef
  obtain ⟨C₀, hC₀⟩ := KineticRiesz.Impl.IntFlow.density_gap hf₀0 hgf hsup hlipg T L B
  have hgc := LaneA.continuous_of_slabLip_sum hlipg
  have hg0 := KineticRiesz.Impl.IntFlow.nonneg_of_continuous hgc hf₀0 hgf
  set N := LaneA.nearConst d s with hN
  have hN0 : 0 ≤ N := LaneA.nearConst_nonneg hs1
  set V1 := (d : ℝ) * volume.real (ball (0 : Pos d) 1) * (2 ^ (d - 1) * 2) with hV1
  have hV10 : 0 ≤ V1 := by positivity
  set cF := (s + 3) * 2 ^ (s + 2) with hcF
  have hcF0 : 0 ≤ cF := by positivity
  have hmc0 := massConst_nonneg hs1 R
  have hB0 := superB_nonneg hs1 R M
  set C := (L : ℝ) + max C₀ 0 * N + cF * M + R * V1 + 12 * superB d s R M + massConst d s R
    with hCdef
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, ?_⟩
  intro F₀ Φ Φ' hf₀ hF₀ hF₀0 h h' hMf hMF hρ hρ' hρF hLip hLip' t ht δ hδ hfF D hD0 hsupD x x' hxx
  have hβ : 0 ≤ δ ^ (1 - (s + 1) / d) := Real.rpow_nonneg hδ.le _
  have hc : Continuous (Φ t) := LaneA.rieszCharSol_continuous_slice h ht
  have hc' : Continuous (Φ' t) := LaneA.rieszCharSol_continuous_slice h' ht
  have hBf : ∀ u ∈ Icc (0 : ℝ) T, ∀ y, ‖rieszField s ((pushDensity f₀ Φ u).map Prod.fst) y‖ ≤ B :=
    fun u hu y => LaneA.field_bound hd1 hs0 hs1 (hρ u hu)
      (pushDensity_map_fst_univ_le (LaneA.rieszCharSol_continuous_slice h hu).measurable hMf) y
  have hBF : ∀ u ∈ Icc (0 : ℝ) T, ∀ y, ‖rieszField s ((pushDensity F₀ Φ' u).map Prod.fst) y‖ ≤ B :=
    fun u hu y => LaneA.field_bound hd1 hs0 hs1 (hρF u hu)
      (pushDensity_map_fst_univ_le (LaneA.rieszCharSol_continuous_slice h' hu).measurable hMF) y
  -- large displacements: boundedness
  rcases le_or_gt D (1 / 6) with hD | hD
  swap
  · calc _ ≤ ‖rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x‖ +
          ‖rieszField s ((pushDensity F₀ Φ' t).map Prod.fst) x'‖ := norm_sub_le _ _
      _ ≤ superB d s R M + superB d s R M := add_le_add (hBf t ht x) (hBF t ht x')
      _ ≤ 12 * superB d s R M * D := by nlinarith
      _ ≤ C * (δ ^ (1 - (s + 1) / d) + D) := by
          have h1 : 12 * superB d s R M ≤ C := by
            rw [hCdef]
            have : 0 ≤ max C₀ 0 * N := mul_nonneg (le_max_right _ _) hN0
            have : 0 ≤ cF * M := mul_nonneg hcF0 M.coe_nonneg
            have : 0 ≤ (R : ℝ) * V1 := mul_nonneg R.coe_nonneg hV10
            have : (0 : ℝ) ≤ L := L.coe_nonneg
            linarith
          nlinarith
  -- small displacements
  have hX : Measurable (fun z => (Φ t z).1) := measurable_fst.comp hc.measurable
  have hX' : Measurable (fun z => (Φ' t z).1) := measurable_fst.comp hc'.measurable
  have hmapf := LaneA.pushDensity_map_fst f₀ hc.measurable
  have hmapf' := LaneA.pushDensity_map_fst f₀ hc'.measurable
  have hmapF' := LaneA.pushDensity_map_fst F₀ hc'.measurable
  -- term 1: Lipschitz in the evaluation point
  have hfirst : ‖rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x -
      rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x'‖ ≤ L * D := by
    have := (hLip t ht).dist_le_mul x x'
    rw [dist_eq_norm, dist_eq_norm] at this
    exact this.trans (mul_le_mul_of_nonneg_left hxx L.coe_nonneg)
  -- term 2: same density, two flows
  have hint := h.field_integrable
  have hint' := h'.field_integrable
  have heq := h.flow_eq
  have heq' := h'.flow_eq
  have hmeas := fun y => KineticRiesz.Impl.IntFlow.rieszCharSol_force_meas h y
  have hmeas' := fun y => KineticRiesz.Impl.IntFlow.rieszCharSol_force_meas h' y
  obtain ⟨Ψ, -, hΨ, hΨL⟩ :=
    KineticRiesz.Impl.IntFlow.intFlow_lipschitz_inverse hLip hBf hmeas hint heq t ht
  obtain ⟨Ψ', -, hΨ', hΨL'⟩ :=
    KineticRiesz.Impl.IntFlow.intFlow_lipschitz_inverse hLip' hBF hmeas' hint' heq' t ht
  have hρr := KineticRiesz.Impl.IntFlow.pushDensity_map_fst hf₀0 hgf hsup hlipg hLip hBf hmeas
    hint heq ht hΨ
  have hρr' := KineticRiesz.Impl.IntFlow.pushDensity_map_fst hf₀0 hgf hsup hlipg hLip' hBF hmeas'
    hint' heq' ht hΨ'
  have hrm : Measurable (fun y : Pos d => ∫ v, g (Ψ (y, v))) := by
    have hsm : StronglyMeasurable (fun p : Phase d => g (Ψ p)) :=
      (hgc.comp hΨL.continuous).stronglyMeasurable
    exact (hsm.integral_prod_right' (ν := (volume : Measure (Pos d)))).measurable
  have hrm' : Measurable (fun y : Pos d => ∫ v, g (Ψ' (y, v))) := by
    have hsm : StronglyMeasurable (fun p : Phase d => g (Ψ' p)) :=
      (hgc.comp hΨL'.continuous).stronglyMeasurable
    exact (hsm.integral_prod_right' (ν := (volume : Measure (Pos d)))).measurable
  have hr0 : ∀ y : Pos d, 0 ≤ ∫ v, g (Ψ (y, v)) := fun y => integral_nonneg (fun v => hg0 _)
  have hr0' : ∀ y : Pos d, 0 ≤ ∫ v, g (Ψ' (y, v)) := fun y => integral_nonneg (fun v => hg0 _)
  have hgapr : ∀ y : Pos d, |(∫ v, g (Ψ (y, v))) - ∫ v, g (Ψ' (y, v))| ≤ max C₀ 0 * D := fun y =>
    (hC₀ _ _ Φ Φ' hLip hBf hint heq hLip' hBF hint' heq' t ht Ψ Ψ' hΨ hΨ' D (by linarith)
      hsupD y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hD0.le)
  have hXX : ∀ w, ‖(Φ t w).1 - (Φ' t w).1‖ ≤ D := fun w =>
    (norm_fst_le (Φ t w - Φ' t w)).trans (hsupD w)
  have hρX : (volume.withDensity fun z => ENNReal.ofReal (f₀ z)).map (fun z => (Φ t z).1) ≤
      (R : ℝ≥0∞) • volume := by rw [← hmapf]; exact hρ t ht
  have hρX' : (volume.withDensity fun z => ENNReal.ofReal (f₀ z)).map (fun z => (Φ' t z).1) ≤
      (R : ℝ≥0∞) • volume := by rw [← hmapf']; exact hρ' t ht
  have hρFX' : (volume.withDensity fun z => ENNReal.ofReal (F₀ z)).map (fun z => (Φ' t z).1) ≤
      (R : ℝ≥0∞) • volume := by rw [← hmapF']; exact hρF t ht
  have hsecond := same_density_gap hd1 hs0 hs1 hMf hX hX' hρX hrm hrm' hr0 hr0'
    (by rw [← hmapf]; exact hρr) (by rw [← hmapf']; exact hρr') (by positivity) hgapr x'
    (integrable_force_map hd1 hs0 hs1 hf₀0 hf₀ hX hρX x')
    (integrable_force_map hd1 hs0 hs1 hf₀0 hf₀ hX' hρX' x') hD0 hD hXX
  rw [← hmapf, ← hmapf'] at hsecond
  -- term 3: change of density along `Φ'`
  have hthird := norm_rieszField_sub_le_mass hd1 hs0 hs1 hf₀0 hF₀0 hf₀ hF₀ hX' hρX' hρFX' hδ hfF x'
  rw [← hmapf', ← hmapF'] at hthird
  set a := rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x
  set b := rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x'
  set b' := rieszField s ((pushDensity f₀ Φ' t).map Prod.fst) x'
  set c := rieszField s ((pushDensity F₀ Φ' t).map Prod.fst) x'
  have hdec : a - c = (a - b) + ((b - b') + (b' - c)) := by abel
  calc ‖a - c‖ ≤ ‖a - b‖ + (‖b - b'‖ + ‖b' - c‖) := by
        rw [hdec]; exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ L * D + ((max C₀ 0 * D) * N + (cF * D * M +
          R * (d * volume.real (ball (0 : Pos d) 1) * (2 ^ (d - 1) * (2 * D)))) +
          massConst d s R * δ ^ (1 - (s + 1) / d)) :=
        add_le_add hfirst (add_le_add hsecond hthird)
    _ = ((L : ℝ) + max C₀ 0 * N + cF * M + R * V1) * D + massConst d s R * δ ^ (1 - (s + 1) / d) := by
        rw [hV1]; ring
    _ ≤ C * (δ ^ (1 - (s + 1) / d) + D) := by
        have hle1 : (L : ℝ) + max C₀ 0 * N + cF * M + R * V1 ≤ C := by
          rw [hCdef]; nlinarith
        have hle2 : massConst d s R ≤ C := by
          rw [hCdef]
          have : 0 ≤ max C₀ 0 * N := mul_nonneg (le_max_right _ _) hN0
          have : 0 ≤ cF * M := mul_nonneg hcF0 M.coe_nonneg
          have : 0 ≤ (R : ℝ) * V1 := mul_nonneg R.coe_nonneg hV10
          have : (0 : ℝ) ≤ L := L.coe_nonneg
          linarith
        nlinarith

end KineticRiesz.Impl.LaneE.X5d
