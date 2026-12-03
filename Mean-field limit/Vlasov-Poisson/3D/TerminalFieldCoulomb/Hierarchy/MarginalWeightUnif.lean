import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarginalC2
import TerminalFieldCoulomb.Hierarchy.PolyWeightUnif
import TerminalFieldCoulomb.Hierarchy.MarkedTimeCont
import TerminalFieldCoulomb.Hierarchy.MarkedS3
import TerminalFieldCoulomb.Hierarchy.MarkedFlux

/-!
# Polynomial-weight bounds for `H_k`, `DH_k`, `D²H_k` and the fluxes, uniform in time
(used in `hier_smooth_regularity`)

Source (the corresponding source passage): the transported density and its phase derivatives are bounded and supported in
boxes of deterministic volume whose translations have moments of every order; "Fubini therefore
gives integrability of the densities … against every polynomial weight".

* `one_add_norm_le_noiseRadius`: the support radius `1 + ‖z‖ ≤ κ (1 + ρ + noiseMajorant W' t ω)`
  on the noise box (the `hrad` step of `zetaAux_density_integrable_polyWeight`), `κ = noiseKappa ν`.
* `lintegral_polyWeight_omitted_le`: integrating out omitted labels does not increase the weighted
  mass; `lintegral_polyWeight_lintegral_le_of_box`: box Tonelli for `E g`, `g ≥ 0`.
* `lintegral_polyWeight_of_rep`: weighted mass from a representation `H = ∫ F d(dZ' ⊗ P)`.
* `zetaAux_markedMarginal_polyWeight_unif`: weighted masses of `|H_k|`, `‖DH_k‖`, `‖D²H_k‖`
  bounded uniformly in `t ∈ [0, T]`, `Ψ`, and marks `|w| ≤ B` (the derivatives are differentiated
  under the joint `(Z', ω)` integral with the integrable domination `(1+‖Z'‖)^{-L} r(ω)^L`).
* `zetaAux_density_polyWeight_unif`: weighted mass of the density `E G₀(Ψ_ω ·)`, uniform in `t`.
* flux layer: `enorm_fluxJ_le`, `enorm_srcS1_le`, `enorm_srcS2_le`, `enorm_srcS3Bound_le`
  (pointwise, by the `H_{k+1}`/`H_{k+2}` masses), `lintegral_enorm_markedMarginal1_le`,
  `lintegral_enorm_markedMarginal2_le`, `enorm_markedMarginal_le` (by the omitted-label mass of
  `G`), and the composer `lintegral_polyWeight_of_omitted_bound`; with
  `zetaAux_density_polyWeight_unif` these give the uniform weighted bounds of all fluxes
  (`C_i` via the registered `norm_fluxC_le_ae` and `S₃` via `abs_omSource_clip_le_ae`).
* `integrable_polyWeight_of_lintegral_le`: conversion to integrability and a Bochner bound.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section Radius

variable {Ω : Type*} {N : ℕ}

/-- The noise radius factor `κ = max (√(2ν)) 1`. -/
noncomputable def noiseKappa (ν : ℝ) : ℝ := max (Real.sqrt (2 * ν)) 1

theorem one_le_noiseKappa (ν : ℝ) : 1 ≤ noiseKappa ν := le_max_right _ _

/-- **Support radius at fixed noise** (the `hrad` step of `zetaAux_density_integrable_polyWeight`):
a point of the translated box of radius `ρ` satisfies
`1 + ‖z‖ ≤ κ (1 + ρ + noiseMajorant W' t ω)`. -/
theorem one_add_norm_le_noiseRadius (ν : ℝ) {W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} {ω : Ω}
    (hc : Continuous fun s => W' s ω) {t ρ : ℝ} {z : PS N}
    (h1 : ‖z.2 - noiseVel ν (fun s => W' s ω) t‖ ≤ ρ)
    (h2 : ‖z.1 - ∫ s in Icc 0 t, noiseVel ν (fun s => W' s ω) s‖ ≤ ρ) :
    1 + ‖z‖ ≤ noiseKappa ν * (1 + ρ + noiseMajorant W' t ω) := by
  set κ := noiseKappa ν
  have hκ1 : 1 ≤ κ := one_le_noiseKappa ν
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans h1
  have hmaj := noiseMajorant_nonneg W' t ω
  have hv := norm_noiseVel_le ν (fun s => W' s ω) t
  have hx := norm_integral_noiseVel_le ν hc t
  have hsplit : ∑ k, |W' t.toNNReal ω k| + ∑ k, ∫ s in Icc 0 t, |W' s.toNNReal ω k| =
      noiseMajorant W' t ω := by
    simp [noiseMajorant, Finset.sum_add_distrib]
  have hs0 : 0 ≤ ∑ k, |W' t.toNNReal ω k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hi0 : 0 ≤ ∑ k, ∫ s in Icc 0 t, |W' s.toNNReal ω k| :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _
  have hsq : Real.sqrt (2 * ν) ≤ κ := le_max_left _ _
  have hA : Real.sqrt (2 * ν) * ∑ k, |W' t.toNNReal ω k| ≤ κ * noiseMajorant W' t ω := by
    rw [← hsplit]; exact mul_le_mul hsq (by linarith) hs0 (by positivity)
  have hB : Real.sqrt (2 * ν) * ∑ k, ∫ s in Icc 0 t, |W' s.toNNReal ω k| ≤
      κ * noiseMajorant W' t ω := by
    rw [← hsplit]; exact mul_le_mul hsq (by linarith) hi0 (by positivity)
  have hz2 : ‖z.2‖ ≤ ρ + κ * noiseMajorant W' t ω := by
    calc ‖z.2‖ ≤ ‖z.2 - noiseVel ν (fun s => W' s ω) t‖ + ‖noiseVel ν (fun s => W' s ω) t‖ :=
          norm_le_norm_sub_add _ _
      _ ≤ _ := add_le_add h1 (hv.trans hA)
  have hz1 : ‖z.1‖ ≤ ρ + κ * noiseMajorant W' t ω := by
    calc ‖z.1‖ ≤ ‖z.1 - ∫ s in Icc 0 t, noiseVel ν (fun s => W' s ω) s‖ +
          ‖∫ s in Icc 0 t, noiseVel ν (fun s => W' s ω) s‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := add_le_add h2 (hx.trans hB)
  have hz : ‖z‖ ≤ ρ + κ * noiseMajorant W' t ω := by
    rw [Prod.norm_def]; exact max_le hz1 hz2
  nlinarith

end Radius

section Tonelli

variable {k m : ℕ}

theorem norm_markSplit_snd_le (k m : ℕ) (z : PS (k + m)) : ‖(markSplit k m z).2‖ ≤ ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  simp only [markSplit, MeasurableEquiv.trans_apply, splitEquiv_apply_snd]
  exact norm_labelEquiv_apply_le _ z _

theorem norm_le_norm_markSplit_symm (Zk : Fin k → Phase1) (Z' : Fin m → Phase1) :
    ‖Zk‖ ≤ ‖(markSplit k m).symm (Zk, Z')‖ := by
  have := norm_markSplit_fst_le k m ((markSplit k m).symm (Zk, Z'))
  simpa using this

theorem norm_le_norm_markSplit_symm' (Zk : Fin k → Phase1) (Z' : Fin m → Phase1) :
    ‖Z'‖ ≤ ‖(markSplit k m).symm (Zk, Z')‖ := by
  have := norm_markSplit_snd_le k m ((markSplit k m).symm (Zk, Z'))
  simpa using this

/-- **Omitted-label Tonelli with a polynomial weight**: integrating out the omitted labels does not
increase the weighted mass. -/
theorem lintegral_polyWeight_omitted_le {φ : PS (k + m) → ℝ≥0∞} (hφ : Measurable φ) (p : ℕ) :
    ∫⁻ Zk : Fin k → Phase1, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) *
        ∫⁻ Z' : Fin m → Phase1, φ ((markSplit k m).symm (Zk, Z')) ≤
      ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * φ y := by
  have := sigmaFinite_volume_pi k
  have := sigmaFinite_volume_pi m
  set e := markSplit k m
  have he := measurePreserving_markSplit k m
  have hF : Measurable fun q : (Fin k → Phase1) × (Fin m → Phase1) =>
      ENNReal.ofReal ((1 + ‖q.1‖) ^ p) * φ (e.symm q) :=
    (ENNReal.measurable_ofReal.comp ((measurable_const.add measurable_fst.norm).pow_const p)).mul
      (hφ.comp e.symm.measurable)
  calc ∫⁻ Zk : Fin k → Phase1, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) *
        ∫⁻ Z' : Fin m → Phase1, φ (e.symm (Zk, Z'))
      = ∫⁻ Zk : Fin k → Phase1, ∫⁻ Z' : Fin m → Phase1,
          ENNReal.ofReal ((1 + ‖(Zk, Z').1‖) ^ p) * φ (e.symm (Zk, Z')) := by
        refine lintegral_congr fun Zk => ?_
        exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ q : (Fin k → Phase1) × (Fin m → Phase1),
          ENNReal.ofReal ((1 + ‖q.1‖) ^ p) * φ (e.symm q) ∂(volume.prod volume) :=
        (lintegral_prod _ hF.aemeasurable).symm
    _ = ∫⁻ y, ENNReal.ofReal ((1 + ‖(e y).1‖) ^ p) * φ (e.symm (e y)) := by
        rw [← he.lintegral_comp hF]
    _ ≤ ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * φ y := by
        refine lintegral_mono fun y => ?_
        rw [e.symm_apply_apply]
        gcongr
        exact norm_markSplit_fst_le k m y

end Tonelli

section Box

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : ℕ}

/-- **Box Tonelli with a polynomial weight, nonnegative integrand version**: for a jointly measurable
family `g ω ≥ 0` bounded by `M`, supported in translated boxes of radius `ρ` and in
`{1 + ‖z‖ ≤ r ω}`, `∫⁻ (1+‖z‖)^p E g ≤ E[M r^p] · |B_ρ|`. -/
theorem lintegral_polyWeight_lintegral_le_of_box [SFinite P] {g : Ω → PS N → ℝ}
    (hg : Measurable fun q : Ω × PS N => g q.1 q.2) (hg0 : ∀ ω z, 0 ≤ g ω z) {M ρ : ℝ}
    (hgM : ∀ ω z, g ω z ≤ M)
    (hbox : ∀ ω, ∃ a c : Cfg N, ∀ z, g ω z ≠ 0 → ‖z.2 - a‖ ≤ ρ ∧ ‖z.1 - c‖ ≤ ρ)
    {r : Ω → ℝ} (hrad : ∀ ω z, g ω z ≠ 0 → 1 + ‖z‖ ≤ r ω) (p : ℕ) :
    ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ p) * ∫⁻ ω, ENNReal.ofReal (g ω z) ∂P ≤
      (∫⁻ ω, ENNReal.ofReal (M * r ω ^ p) ∂P) *
        (volume : Measure (PS N)) (closedBall 0 ρ) := by
  have hH : (volume : Measure (PS N)).IsAddHaarMeasure := by
    have h1 : (volume : Measure (Cfg N)).IsAddHaarMeasure :=
      Measure.pi.isAddHaarMeasure (μ := fun _ : Fin N => (volume : Measure Space))
    show ((volume : Measure (Cfg N)).prod (volume : Measure (Cfg N))).IsAddHaarMeasure
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hF : Measurable fun q : PS N × Ω => ENNReal.ofReal ((1 + ‖q.1‖) ^ p) *
      ENNReal.ofReal (g q.2 q.1) :=
    (ENNReal.measurable_ofReal.comp ((measurable_const.add measurable_fst.norm).pow_const p)).mul
      (hg.comp measurable_swap).ennreal_ofReal
  calc ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ p) * ∫⁻ ω, ENNReal.ofReal (g ω z) ∂P
      = ∫⁻ z, ∫⁻ ω, ENNReal.ofReal ((1 + ‖z‖) ^ p) * ENNReal.ofReal (g ω z) ∂P := by
        refine lintegral_congr fun z => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ ω, ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ p) * ENNReal.ofReal (g ω z)
          ∂(volume : Measure (PS N)) ∂P :=
        lintegral_lintegral_swap hF.aemeasurable
    _ ≤ ∫⁻ ω, ENNReal.ofReal (M * r ω ^ p) *
          (volume : Measure (PS N)) (closedBall 0 ρ) ∂P := by
        refine lintegral_mono fun ω => ?_
        obtain ⟨a, c, hac⟩ := hbox ω
        calc ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ p) * ENNReal.ofReal (g ω z)
              ∂(volume : Measure (PS N))
            ≤ ∫⁻ z, (closedBall ((c, a) : PS N) ρ).indicator
                (fun _ => ENNReal.ofReal (M * r ω ^ p)) z ∂(volume : Measure (PS N)) := by
              refine lintegral_mono fun z => ?_
              by_cases hz : g ω z = 0
              · simp [hz]
              obtain ⟨h2, h1⟩ := hac z hz
              have hmem : z ∈ closedBall ((c, a) : PS N) ρ := by
                rw [mem_closedBall, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
                exact max_le h1 h2
              rw [Set.indicator_of_mem hmem, ← ENNReal.ofReal_mul (by positivity), mul_comm M]
              refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ (hgM ω z) (hg0 ω z) ?_)
              · exact pow_le_pow_left₀ (by positivity) (hrad ω z hz) p
              · exact pow_nonneg (le_trans (by positivity) (hrad ω z hz)) p
          _ = ENNReal.ofReal (M * r ω ^ p) * (volume : Measure (PS N)) (closedBall 0 ρ) := by
              rw [lintegral_indicator_const measurableSet_closedBall,
                Measure.addHaar_closedBall_center]
    _ = _ := lintegral_mul_const' _ _ measure_closedBall_lt_top.ne

end Box


/-- Pointwise first and second derivative bounds for a composition with an affine map. -/
theorem norm_fderiv_comp_affine_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ} (hf : ContDiff ℝ 2 f)
    (ℓ : E →L[ℝ] F) (c : F) (x : E) :
    ‖fderiv ℝ (fun x => f (ℓ x + c)) x‖ ≤ ‖fderiv ℝ f (ℓ x + c)‖ * ‖ℓ‖ ∧
      ‖fderiv ℝ (fderiv ℝ (fun x => f (ℓ x + c))) x‖ ≤
        ‖fderiv ℝ (fderiv ℝ f) (ℓ x + c)‖ * ‖ℓ‖ * ‖ℓ‖ := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hf1d : Differentiable ℝ (fderiv ℝ f) := hf1.differentiable (by norm_num)
  have hd : fderiv ℝ (fun x => f (ℓ x + c)) = fun x => (fderiv ℝ f (ℓ x + c)).comp ℓ := by
    funext x
    exact ((hfd (ℓ x + c)).hasFDerivAt.comp x (ℓ.hasFDerivAt.add_const c)).fderiv
  refine ⟨?_, ?_⟩
  · rw [hd]; exact ContinuousLinearMap.opNorm_comp_le _ _
  · set Φ : (F →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ E F ℝ).flip ℓ
    have hΦ : ∀ L : F →L[ℝ] ℝ, Φ L = L.comp ℓ := fun L => rfl
    have hΦn : ‖Φ‖ ≤ ‖ℓ‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun L => ?_
      rw [hΦ, mul_comm]; exact ContinuousLinearMap.opNorm_comp_le _ _
    have hd' : fderiv ℝ (fun x => f (ℓ x + c)) = fun x => Φ (fderiv ℝ f (ℓ x + c)) := hd
    rw [hd']
    have hD : HasFDerivAt (fun x => Φ (fderiv ℝ f (ℓ x + c)))
        (Φ.comp ((fderiv ℝ (fderiv ℝ f) (ℓ x + c)).comp ℓ)) x :=
      Φ.hasFDerivAt.comp x ((hf1d (ℓ x + c)).hasFDerivAt.comp x (ℓ.hasFDerivAt.add_const c))
    rw [hD.fderiv]
    calc ‖Φ.comp ((fderiv ℝ (fderiv ℝ f) (ℓ x + c)).comp ℓ)‖
        ≤ ‖Φ‖ * (‖fderiv ℝ (fderiv ℝ f) (ℓ x + c)‖ * ‖ℓ‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ ‖ℓ‖ * (‖fderiv ℝ (fderiv ℝ f) (ℓ x + c)‖ * ‖ℓ‖) :=
          mul_le_mul_of_nonneg_right hΦn (by positivity)
      _ = _ := by ring


section Rep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {k m : ℕ}

/-- **Weighted mass from a product representation**: if `H(Z_k) = ∫ F(q, Z_k) d(dZ' ⊗ P)` with
`‖F((Z', ω), Z_k)‖ ≤ c · D ω (Z_k, Z')`, then the `(1+‖Z_k‖)^p`-weighted mass of `H` is at most
`c` times the weighted mass of `E D`. -/
theorem lintegral_polyWeight_of_rep [SFinite P] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Hf : (Fin k → Phase1) → V}
    {Fq : (Fin m → Phase1) × Ω → (Fin k → Phase1) → V}
    (hrep : ∀ Zk, Hf Zk = ∫ q, Fq q Zk ∂((volume : Measure (Fin m → Phase1)).prod P))
    {D : Ω → PS (k + m) → ℝ} (hD : Measurable fun q : Ω × PS (k + m) => D q.1 q.2)
    {c : ℝ} (hc : 0 ≤ c) (hFD : ∀ q Zk, ‖Fq q Zk‖ ≤ c * D q.2 ((markSplit k m).symm (Zk, q.1))) (p : ℕ) :
    ∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) * ‖Hf Zk‖ₑ ≤
      ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ∫⁻ ω, ENNReal.ofReal (D ω y) ∂P := by
  have := sigmaFinite_volume_pi m
  set φ : PS (k + m) → ℝ≥0∞ := fun y => ∫⁻ ω, ENNReal.ofReal (D ω y) ∂P with hφ
  have hφm : Measurable φ := hD.ennreal_ofReal.lintegral_prod_left'
  have hpt : ∀ Zk, ‖Hf Zk‖ₑ ≤ ENNReal.ofReal c *
      ∫⁻ Z' : Fin m → Phase1, φ ((markSplit k m).symm (Zk, Z')) := by
    intro Zk
    have hqm : Measurable fun q : (Fin m → Phase1) × Ω =>
        ENNReal.ofReal (D q.2 ((markSplit k m).symm (Zk, q.1))) :=
      (hD.comp (measurable_snd.prodMk ((markSplit k m).symm.measurable.comp
        (measurable_const.prodMk measurable_fst)))).ennreal_ofReal
    rw [hrep]
    calc ‖∫ q, Fq q Zk ∂((volume : Measure (Fin m → Phase1)).prod P)‖ₑ
        ≤ ∫⁻ q, ‖Fq q Zk‖ₑ ∂((volume : Measure (Fin m → Phase1)).prod P) :=
          enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ q, ENNReal.ofReal c * ENNReal.ofReal (D q.2 ((markSplit k m).symm (Zk, q.1)))
            ∂((volume : Measure (Fin m → Phase1)).prod P) := by
          refine lintegral_mono fun q => ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_mul hc]
          exact ENNReal.ofReal_le_ofReal (hFD q Zk)
      _ = ENNReal.ofReal c * ∫⁻ Z' : Fin m → Phase1, φ ((markSplit k m).symm (Zk, Z')) := by
          rw [lintegral_const_mul _ hqm, lintegral_prod _ hqm.aemeasurable]
  calc ∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) * ‖Hf Zk‖ₑ
      ≤ ∫⁻ Zk, ENNReal.ofReal c * (ENNReal.ofReal ((1 + ‖Zk‖) ^ p) *
          ∫⁻ Z' : Fin m → Phase1, φ ((markSplit k m).symm (Zk, Z'))) := by
        refine lintegral_mono fun Zk => ?_
        rw [mul_left_comm]
        gcongr; exact hpt Zk
    _ = ENNReal.ofReal c * ∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) *
          ∫⁻ Z' : Fin m → Phase1, φ ((markSplit k m).symm (Zk, Z')) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by gcongr; exact lintegral_polyWeight_omitted_le hφm p

end Rep


theorem le_mul_weight_factor {d A x r : ℝ} (L : ℕ) (hd0 : 0 ≤ d) (hdA : d ≤ A) (hx : 0 ≤ x)
    (hr : 0 ≤ r) (hxr : d ≠ 0 → 1 + x ≤ r) :
    d ≤ A * ((1 + x) ^ (-(L : ℝ)) * r ^ L) := by
  have hA : 0 ≤ A := hd0.trans hdA
  have hpos : 0 < 1 + x := by linarith
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast]
  by_cases hd : d = 0
  · rw [hd]; positivity
  have h1 := hxr hd
  have h2 : (1 + x) ^ L ≤ r ^ L := pow_le_pow_left₀ hpos.le h1 L
  have h3 : 1 ≤ ((1 + x) ^ L)⁻¹ * r ^ L := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]; exact h2
  calc d ≤ A := hdA
    _ = A * 1 := (mul_one A).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 hA

section MainWeighted

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ}

set_option maxHeartbeats 800000 in
/-- **Polynomial-weight bounds for `H_k`, `DH_k`, `D²H_k`, uniform in `t ∈ [0, T]`** .  Same setting as `zetaAux_markedMarginal_C2`: for every `p` there are
constants such that for every `t ∈ [0, T]`, every family `Ψ` of inverse path maps at time `t` and
every measurable mark `|w| ≤ B`, the `(1 + ‖Z_k‖)^p`-weighted masses of `|H_k|`, `‖DH_k‖` and
`‖D²H_k‖` are bounded by these constants. -/
theorem zetaAux_markedMarginal_polyWeight_unif [IsProbabilityMeasure P] (k m : ℕ)
    {W' : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ} (hW' : HRS.IsBrownianFiltration P ℱ W')
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE : IsC1SpaceField E DE) (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
    (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (ν : ℝ)
    {G₀ : PS (k + m) → ℝ} (hG₀ : ContDiff ℝ 2 G₀) (hG₀s : HasCompactSupport G₀) {T : ℝ}
    (hT : 0 ≤ T) (B : ℝ) (p : ℕ) :
    ∃ c₀ c₁ c₂ : ℝ, ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ (Ψ : Ω → PS (k + m) ≃ₜ PS (k + m)),
      (∀ ω y, Ψ ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E (k + m)) (noiseVec (k + m) ν)
        (fun s => W' s ω) y t) = y) →
      (Measurable fun q : Ω × PS (k + m) => Ψ q.1 q.2) →
      ∀ {w : Phase1 → ℝ}, Measurable w → (∀ z, |w z| ≤ B) →
        (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) *
            ‖markedMarginal k m (fun z => ∫ ω, G₀ (Ψ ω z) ∂P) w Zk‖ₑ ≤ ENNReal.ofReal c₀) ∧
        (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) *
            ‖fderiv ℝ (markedMarginal k m (fun z => ∫ ω, G₀ (Ψ ω z) ∂P) w) Zk‖ₑ ≤
              ENNReal.ofReal c₁) ∧
        (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) *
            ‖fderiv ℝ (fderiv ℝ (markedMarginal k m (fun z => ∫ ω, G₀ (Ψ ω z) ∂P) w)) Zk‖ₑ ≤
              ENNReal.ofReal c₂) := by
  obtain ⟨B₁, B₂, hBΨ⟩ := exists_zetaAux_Psi_C2 hψ hξ hζ ha hb hbpos hE hE2 hD2Ec hBE₁ hBE₂
    (k + m) T
  obtain ⟨a₀, a₁, a₂, h₀, h₁, h₂⟩ := exists_bound_contDiff_two_compactSupport hG₀ hG₀s
  obtain ⟨R, hR0, hRsupp⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R := by
    obtain ⟨R, hR⟩ := hG₀s.isCompact.isBounded.exists_norm_le
    exact ⟨max R 0, le_max_right _ _, fun y hy =>
      (hR y (subset_tsupport _ hy)).trans (le_max_left _ _)⟩
  obtain ⟨ρ, hρ0, hbox⟩ := zetaAux_support_box_unif (N := k + m) hψ hξ hζ ha hb hbpos
    hE.toIsLipSpaceField hEM ν hT hR0
  obtain ⟨Cu, hCu⟩ := integral_pow_noiseMajorant_le_unif hW' (T := T) (c := 1 + ρ)
    (by positivity) p
  set Abar : ℝ := Real.exp (|B₁| * T) with hAbar
  set Lbar : ℝ := |B₂| * T * Real.exp (3 * |B₁| * T) with hLbar
  set A₁ : ℝ := a₁ * Abar with hA₁
  set A₂ : ℝ := a₂ * Abar * Abar + a₁ * Lbar with hA₂
  set ℓ := markEmbed k m with hℓ
  set ℓn : ℝ := ‖ℓ‖ with hℓn
  set cu : ℝ := |B| ^ m with hcu
  set κ : ℝ := noiseKappa ν with hκ
  set V : ℝ := ((volume : Measure (PS (k + m))) (closedBall 0 ρ)).toReal with hV
  have ha₀ : 0 ≤ a₀ := (norm_nonneg (G₀ 0)).trans (h₀ 0)
  have ha₁ : 0 ≤ a₁ := (norm_nonneg (fderiv ℝ G₀ 0)).trans (h₁ 0)
  have ha₂ : 0 ≤ a₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ G₀) 0)).trans (h₂ 0)
  have hAbar0 : 0 ≤ Abar := (Real.exp_pos _).le
  have hLbar0 : 0 ≤ Lbar := by positivity
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  have hcu0 : 0 ≤ cu := by positivity
  have hℓn0 : 0 ≤ ℓn := norm_nonneg _
  have hκ1 : 1 ≤ κ := one_le_noiseKappa ν
  have hκ0 : 0 ≤ κ := by linarith
  refine ⟨cu * (a₀ * κ ^ p * Cu * V), (cu * ℓn) * (A₁ * κ ^ p * Cu * V),
    (cu * ℓn * ℓn) * (A₂ * κ ^ p * Cu * V), ?_⟩
  intro t ht Ψ hΨ hjm w hw hwB
  -- per-noise regularity
  have hexp1 : Real.exp (B₁ * t) ≤ Abar := Real.exp_le_exp.2 (by
    have := ht.1; have := ht.2
    nlinarith [le_abs_self B₁, abs_nonneg B₁])
  have hexp3 : Real.exp (3 * B₁ * t) ≤ Real.exp (3 * |B₁| * T) := Real.exp_le_exp.2 (by
    have := ht.1; have := ht.2
    nlinarith [le_abs_self B₁, abs_nonneg B₁])
  have hLt : B₂ * t * Real.exp (3 * B₁ * t) ≤ Lbar := by
    have h1 : B₂ * t ≤ |B₂| * T := by
      have := ht.1; have := ht.2
      nlinarith [le_abs_self B₂, abs_nonneg B₂]
    calc B₂ * t * Real.exp (3 * B₁ * t) ≤ |B₂| * T * Real.exp (3 * B₁ * t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ Lbar := mul_le_mul_of_nonneg_left hexp3 (by positivity)
  have hper : ∀ ω, ContDiff ℝ 2 (fun z => Ψ ω z) ∧
      (∀ z, ‖fderiv ℝ (fun z => Ψ ω z) z‖ ≤ Abar) ∧
      ∀ z, ‖fderiv ℝ (fderiv ℝ (fun z => Ψ ω z)) z‖ ≤ Lbar := fun ω => by
    obtain ⟨c1, c2, c3⟩ := hBΨ (hW'.cont ω) (hW'.zero ω) ht (Ψ ω) (hΨ ω)
    exact ⟨c1, fun z => (c2 z).trans hexp1, fun z => (c3 z).trans hLt⟩
  set g : Ω → PS (k + m) → ℝ := fun ω z => G₀ (Ψ ω z) with hg
  have hcomp : ∀ ω, ContDiff ℝ 2 (g ω) ∧ (∀ z, ‖fderiv ℝ (g ω) z‖ ≤ A₁) ∧
      ∀ z, ‖fderiv ℝ (fderiv ℝ (g ω)) z‖ ≤ A₂ := fun ω =>
    contDiff_two_comp_bounds (hper ω).1 hG₀ (hper ω).2.1 (hper ω).2.2 h₁ h₂
  -- support sets
  set S : Ω → Set (PS (k + m)) := fun ω => {z | ‖z.2 - noiseVel ν (fun s => W' s ω) t‖ ≤ ρ ∧
    ‖z.1 - ∫ s in Icc 0 t, noiseVel ν (fun s => W' s ω) s‖ ≤ ρ} with hS
  have hSc : ∀ ω, IsClosed (S ω) := fun ω =>
    (isClosed_le (continuous_snd.sub continuous_const).norm continuous_const).inter
      (isClosed_le (continuous_fst.sub continuous_const).norm continuous_const)
  have hsupp0 : ∀ ω, support (g ω) ⊆ S ω := fun ω z hz =>
    hbox ht (hW'.cont ω) (hW'.zero ω) (Ψ ω) (hΨ ω) hRsupp hz
  have hts : ∀ ω, tsupport (g ω) ⊆ S ω := fun ω => closure_minimal (hsupp0 ω) (hSc ω)
  have hsupp1 : ∀ ω, support (fderiv ℝ (g ω)) ⊆ S ω := fun ω =>
    (support_fderiv_subset ℝ).trans (hts ω)
  have hsupp2 : ∀ ω, support (fderiv ℝ (fderiv ℝ (g ω))) ⊆ S ω := fun ω =>
    (support_fderiv_subset ℝ).trans ((tsupport_fderiv_subset ℝ).trans (hts ω))
  set r : Ω → ℝ := fun ω => κ * (1 + ρ + noiseMajorant W' t ω) with hr
  have hr0 : ∀ ω, 0 ≤ r ω := fun ω => by
    have := noiseMajorant_nonneg W' t ω; positivity
  have hrad : ∀ ω z, z ∈ S ω → 1 + ‖z‖ ≤ r ω := fun ω z hz =>
    one_add_norm_le_noiseRadius ν (hW'.cont ω) hz.1 hz.2
  -- measurability
  have hgm : Measurable fun q : Ω × PS (k + m) => g q.1 q.2 :=
    hG₀.continuous.measurable.comp hjm
  have hd1 : ∀ ω z, DifferentiableAt ℝ (g ω) z := fun ω z =>
    ((hcomp ω).1.differentiable (by norm_num)) z
  have hd2 : ∀ ω z, DifferentiableAt ℝ (fderiv ℝ (g ω)) z := fun ω z =>
    (((hcomp ω).1.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) z
  have mj1 : Measurable fun q : Ω × PS (k + m) => fderiv ℝ (g q.1) q.2 :=
    measurable_fderiv_joint hgm hd1
  have mj2 : Measurable fun q : Ω × PS (k + m) => fderiv ℝ (fderiv ℝ (g q.1)) q.2 :=
    measurable_fderiv_joint (Φ := fun ω => fderiv ℝ (g ω)) mj1 hd2
  -- the weighted box bound, uniform in `t`
  have hHaar : (volume : Measure (PS (k + m))).IsAddHaarMeasure := by
    have h1 : (volume : Measure (Cfg (k + m))).IsAddHaarMeasure :=
      Measure.pi.isAddHaarMeasure (μ := fun _ : Fin (k + m) => (volume : Measure Space))
    show ((volume : Measure (Cfg (k + m))).prod (volume : Measure (Cfg (k + m)))).IsAddHaarMeasure
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hCu0 : 0 ≤ Cu := (integral_nonneg fun ω => by
    have := noiseMajorant_nonneg W' t ω; positivity).trans (hCu t ht)
  have key : ∀ (D : Ω → PS (k + m) → ℝ) (A : ℝ), 0 ≤ A → Measurable (fun q : Ω × PS (k + m) => D q.1 q.2) →
      (∀ ω z, 0 ≤ D ω z) → (∀ ω z, D ω z ≤ A) → (∀ ω z, D ω z ≠ 0 → z ∈ S ω) →
      ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ∫⁻ ω, ENNReal.ofReal (D ω y) ∂P ≤
        ENNReal.ofReal (A * κ ^ p * Cu * V) := by
    intro D A hA0 hDm hD0 hDA hDS
    have hint : Integrable (fun ω => A * r ω ^ p) P := by
      refine ((integrable_pow_noiseMajorant hW' t (c := 1 + ρ) (by positivity) p).const_mul
        (A * κ ^ p)).congr (Eventually.of_forall fun ω => ?_)
      simp only [hr, mul_pow]; ring
    have hE1 : ∫⁻ ω, ENNReal.ofReal (A * r ω ^ p) ∂P ≤ ENNReal.ofReal (A * κ ^ p * Cu) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => by
        have := hr0 ω; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : ∫ ω, A * r ω ^ p ∂P = A * κ ^ p * ∫ ω, (1 + ρ + noiseMajorant W' t ω) ^ p ∂P := by
        rw [← integral_const_mul]; congr 1; funext ω; simp only [hr, mul_pow]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (hCu t ht) (by positivity)
    calc ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ∫⁻ ω, ENNReal.ofReal (D ω y) ∂P
        ≤ (∫⁻ ω, ENNReal.ofReal (A * r ω ^ p) ∂P) *
            (volume : Measure (PS (k + m))) (closedBall 0 ρ) :=
          lintegral_polyWeight_lintegral_le_of_box hDm hD0 hDA
            (fun ω => ⟨noiseVel ν (fun s => W' s ω) t,
              ∫ s in Icc 0 t, noiseVel ν (fun s => W' s ω) s, fun z hz => hDS ω z hz⟩)
            (fun ω z hz => hrad ω z (hDS ω z hz)) p
      _ ≤ ENNReal.ofReal (A * κ ^ p * Cu) * ENNReal.ofReal V := by
          rw [hV, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
          gcongr
      _ = ENNReal.ofReal (A * κ ^ p * Cu * V) := (ENNReal.ofReal_mul (by positivity)).symm
  -- the product representation over `(Z', ω)`
  set u : (Fin m → Phase1) → ℝ := fun Z' => ∏ j, w (Z' j) with hu
  have hum : Measurable u := measurable_prod_mark hw
  have hucu : ∀ Z', |u Z'| ≤ cu := fun Z' =>
    (abs_prod_mark_le (m := m) hwB Z').trans
      (pow_le_pow_left₀ ((abs_nonneg _).trans (hwB 0)) (le_abs_self B) m)
  set μ' : Measure ((Fin m → Phase1) × Ω) := (volume : Measure (Fin m → Phase1)).prod P with hμ'
  set F : (Fin m → Phase1) × Ω → (Fin k → Phase1) → ℝ := fun q Zk =>
    g q.2 ((markSplit k m).symm (Zk, q.1)) * u q.1 with hF
  have hFe : ∀ q : (Fin m → Phase1) × Ω, F q = fun Zk => g q.2 (ℓ Zk + (markSplit k m).symm (0, q.1)) * u q.1 :=
    fun q => by funext Zk; simp only [hF]; rw [markSplit_symm_eq k m Zk q.1]
  have hgaff : ∀ q : (Fin m → Phase1) × Ω, ContDiff ℝ 2 (fun Zk => g q.2 (ℓ Zk + (markSplit k m).symm (0, q.1))) :=
    fun q => (hcomp q.2).1.comp (ℓ.contDiff.add contDiff_const)
  have hFC : ∀ q : (Fin m → Phase1) × Ω, ContDiff ℝ 2 (F q) := fun q => by
    rw [hFe]; exact (hgaff q).mul contDiff_const
  have hFd1 : ∀ (q : (Fin m → Phase1) × Ω) (Zk : Fin k → Phase1), fderiv ℝ (F q) Zk =
      u q.1 • fderiv ℝ (fun Zk => g q.2 (ℓ Zk + (markSplit k m).symm (0, q.1))) Zk :=
    fun q Zk => by
      rw [hFe]
      exact fderiv_mul_const (((hgaff q).differentiable (by norm_num)) Zk) _
  have hFd2 : ∀ (q : (Fin m → Phase1) × Ω) (Zk : Fin k → Phase1), fderiv ℝ (fderiv ℝ (F q)) Zk =
      u q.1 • fderiv ℝ (fderiv ℝ (fun Zk => g q.2 (ℓ Zk + (markSplit k m).symm (0, q.1)))) Zk := by
    intro q Zk
    have : fderiv ℝ (F q) = fun Zk =>
        u q.1 • fderiv ℝ (fun Zk => g q.2 (ℓ Zk + (markSplit k m).symm (0, q.1))) Zk :=
      funext (hFd1 q)
    rw [this]
    have hC1 : ContDiff ℝ 1 (fderiv ℝ (fun Zk => g q.2 (ℓ Zk + (markSplit k m).symm (0, q.1)))) :=
      (hgaff q).fderiv_right (m := 1) (by norm_num)
    exact fderiv_const_smul ((hC1.differentiable (by norm_num)) Zk) (u q.1)
  have hFb0 : ∀ (q : (Fin m → Phase1) × Ω) (Zk : Fin k → Phase1), ‖F q Zk‖ ≤ cu * ‖g q.2 ((markSplit k m).symm (Zk, q.1))‖ := by
    intro q Zk
    simp only [hF, norm_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by rw [Real.norm_eq_abs]; exact hucu _) (norm_nonneg _)
  have hFb1 : ∀ (q : (Fin m → Phase1) × Ω) (Zk : Fin k → Phase1), ‖fderiv ℝ (F q) Zk‖ ≤
      cu * ℓn * ‖fderiv ℝ (g q.2) ((markSplit k m).symm (Zk, q.1))‖ := by
    intro q Zk
    rw [hFd1, norm_smul, Real.norm_eq_abs, markSplit_symm_eq k m Zk q.1]
    have := (norm_fderiv_comp_affine_le (hcomp q.2).1 ℓ ((markSplit k m).symm (0, q.1)) Zk).1
    calc |u q.1| * ‖fderiv ℝ (fun Zk => g q.2 (ℓ Zk + (markSplit k m).symm (0, q.1))) Zk‖
        ≤ cu * (‖fderiv ℝ (g q.2) (ℓ Zk + (markSplit k m).symm (0, q.1))‖ * ℓn) :=
          mul_le_mul (hucu _) this (norm_nonneg _) hcu0
      _ = _ := by ring
  have hFb2 : ∀ (q : (Fin m → Phase1) × Ω) (Zk : Fin k → Phase1), ‖fderiv ℝ (fderiv ℝ (F q)) Zk‖ ≤
      cu * ℓn * ℓn * ‖fderiv ℝ (fderiv ℝ (g q.2)) ((markSplit k m).symm (Zk, q.1))‖ := by
    intro q Zk
    rw [hFd2, markSplit_symm_eq k m Zk q.1]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    have := (norm_fderiv_comp_affine_le (hcomp q.2).1 ℓ ((markSplit k m).symm (0, q.1)) Zk).2
    calc |u q.1| * ‖fderiv ℝ (fderiv ℝ (fun Zk => g q.2 (ℓ Zk + (markSplit k m).symm (0, q.1)))) Zk‖
        ≤ cu * (‖fderiv ℝ (fderiv ℝ (g q.2)) (ℓ Zk + (markSplit k m).symm (0, q.1))‖ * ℓn * ℓn) :=
          mul_le_mul (hucu _) this (ContinuousLinearMap.opNorm_nonneg _) hcu0
      _ = _ := by ring
  -- an integrable domination over `(Z', ω)`
  set L : ℕ := Module.finrank ℝ (Fin m → Phase1) + 1 with hL
  have hLr : (Module.finrank ℝ (Fin m → Phase1) : ℝ) < (L : ℝ) := by simp [hL]
  have := isAddHaar_volume_markCarrier m
  have hwint : Integrable (fun Z' : Fin m → Phase1 => (1 + ‖Z'‖) ^ (-(L : ℝ))) volume :=
    integrable_one_add_norm hLr
  have hrint : Integrable (fun ω => r ω ^ L) P :=
    ((integrable_pow_noiseMajorant hW' t (c := 1 + ρ) (by positivity) L).const_mul
      (κ ^ L)).congr (Eventually.of_forall fun ω => by simp only [hr, mul_pow])
  set β : (Fin m → Phase1) × Ω → ℝ := fun q => (1 + ‖q.1‖) ^ (-(L : ℝ)) * r q.2 ^ L with hβ
  have hbint : Integrable β μ' := hwint.mul_prod hrint
  have hdom : ∀ (D : Ω → PS (k + m) → ℝ) (A : ℝ), (∀ ω z, 0 ≤ D ω z) → (∀ ω z, D ω z ≤ A) →
      (∀ ω z, D ω z ≠ 0 → z ∈ S ω) →
      ∀ (q : (Fin m → Phase1) × Ω) (Zk : Fin k → Phase1), D q.2 ((markSplit k m).symm (Zk, q.1)) ≤ A * β q := by
    intro D A hD0 hDA hDS q Zk
    exact le_mul_weight_factor L (hD0 _ _) (hDA _ _) (norm_nonneg _) (hr0 _) fun hd => by
      linarith [norm_le_norm_markSplit_symm' Zk q.1, hrad _ _ (hDS _ _ hd)]
  have hS0 : ∀ ω z, ‖g ω z‖ ≠ 0 → z ∈ S ω := fun ω z h => hsupp0 ω (norm_ne_zero_iff.1 h)
  have hS1 : ∀ ω z, ‖fderiv ℝ (g ω) z‖ ≠ 0 → z ∈ S ω := fun ω z h =>
    hsupp1 ω (norm_ne_zero_iff.1 h)
  have hS2 : ∀ ω z, ‖fderiv ℝ (fderiv ℝ (g ω)) z‖ ≠ 0 → z ∈ S ω := fun ω z h =>
    hsupp2 ω fun h0 => h (by rw [h0]; exact ContinuousLinearMap.opNorm_zero)
  have hg0 : ∀ ω z, ‖g ω z‖ ≤ a₀ := fun ω z => h₀ _
  have hg1 : ∀ ω z, ‖fderiv ℝ (g ω) z‖ ≤ A₁ := fun ω z => (hcomp ω).2.1 z
  have hg2 : ∀ ω z, ‖fderiv ℝ (fderiv ℝ (g ω)) z‖ ≤ A₂ := fun ω z => (hcomp ω).2.2 z
  have hFm : Measurable fun q : ((Fin m → Phase1) × Ω) × (Fin k → Phase1) => F q.1 q.2 :=
    (hgm.comp ((measurable_snd.comp measurable_fst).prodMk ((markSplit k m).symm.measurable.comp
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))).mul
      (hum.comp (measurable_fst.comp measurable_fst))
  have hB0 : ∀ (q : (Fin m → Phase1) × Ω) (Zk : Fin k → Phase1), ‖F q Zk‖ ≤ cu * a₀ * β q := fun q Zk => (hFb0 q Zk).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
      (hdom (fun ω z => ‖g ω z‖) a₀ (fun _ _ => norm_nonneg _) hg0 hS0 q Zk) hcu0)
  have hB1 : ∀ (q : (Fin m → Phase1) × Ω) (Zk : Fin k → Phase1), ‖fderiv ℝ (F q) Zk‖ ≤ cu * ℓn * A₁ * β q := fun q Zk => (hFb1 q Zk).trans (by
    rw [mul_assoc (cu * ℓn)]; exact mul_le_mul_of_nonneg_left
      (hdom (fun ω z => ‖fderiv ℝ (g ω) z‖) A₁ (fun _ _ => norm_nonneg _) hg1 hS1 q Zk)
      (by positivity))
  have hB2 : ∀ (q : (Fin m → Phase1) × Ω) (Zk : Fin k → Phase1), ‖fderiv ℝ (fderiv ℝ (F q)) Zk‖ ≤ cu * ℓn * ℓn * A₂ * β q := fun q Zk =>
    (hFb2 q Zk).trans (by
      rw [mul_assoc (cu * ℓn * ℓn)]; exact mul_le_mul_of_nonneg_left
        (hdom (fun ω z => ‖fderiv ℝ (fderiv ℝ (g ω)) z‖) A₂ (fun _ _ => ContinuousLinearMap.opNorm_nonneg _) hg2 hS2 q Zk)
        (by positivity))
  obtain ⟨-, e2, e3, -, -⟩ := expect_contDiff_two_dom (P := μ') hFm hFC
    (hbint.const_mul (cu * a₀)) (hbint.const_mul (cu * ℓn * A₁))
    (hbint.const_mul (cu * ℓn * ℓn * A₂)) hB0 hB1 hB2
  have hFint : ∀ Zk, Integrable (fun q => F q Zk) μ' := fun Zk =>
    Integrable.mono' (hbint.const_mul (cu * a₀))
      (hFm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun q => hB0 q Zk)
  have hHrep : ∀ Zk, markedMarginal k m (fun z => ∫ ω, G₀ (Ψ ω z) ∂P) w Zk =
      ∫ q, F q Zk ∂μ' := by
    intro Zk
    rw [hμ', integral_prod _ (hFint Zk)]
    unfold markedMarginal
    refine integral_congr_ae (Eventually.of_forall fun Z' => ?_)
    simp only [hF, hg, hu]
    rw [integral_mul_const]
  have hHfun : markedMarginal k m (fun z => ∫ ω, G₀ (Ψ ω z) ∂P) w =
      fun Zk => ∫ q, F q Zk ∂μ' := funext hHrep
  rw [hHfun]
  refine ⟨?_, ?_, ?_⟩
  · calc _ ≤ ENNReal.ofReal cu * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) *
          ∫⁻ ω, ENNReal.ofReal ‖g ω y‖ ∂P :=
          lintegral_polyWeight_of_rep (Fq := F) (fun Zk => rfl)
            (D := fun ω z => ‖g ω z‖) hgm.norm hcu0 hFb0 p
      _ ≤ ENNReal.ofReal cu * ENNReal.ofReal (a₀ * κ ^ p * Cu * V) := by
          gcongr
          exact key (fun ω z => ‖g ω z‖) a₀ ha₀ hgm.norm (fun _ _ => norm_nonneg _) hg0 hS0
      _ = _ := (ENNReal.ofReal_mul hcu0).symm
  · calc _ ≤ ENNReal.ofReal (cu * ℓn) * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) *
          ∫⁻ ω, ENNReal.ofReal ‖fderiv ℝ (g ω) y‖ ∂P :=
          lintegral_polyWeight_of_rep (Fq := fun q Zk => fderiv ℝ (F q) Zk) e2
            (D := fun ω z => ‖fderiv ℝ (g ω) z‖) mj1.norm (by positivity) hFb1 p
      _ ≤ ENNReal.ofReal (cu * ℓn) * ENNReal.ofReal (A₁ * κ ^ p * Cu * V) := by
          gcongr
          exact key (fun ω z => ‖fderiv ℝ (g ω) z‖) A₁ hA₁0 mj1.norm (fun _ _ => norm_nonneg _)
            hg1 hS1
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  · calc _ ≤ ENNReal.ofReal (cu * ℓn * ℓn) * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) *
          ∫⁻ ω, ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (g ω)) y‖ ∂P :=
          lintegral_polyWeight_of_rep (Fq := fun q Zk => fderiv ℝ (fderiv ℝ (F q)) Zk) e3
            (D := fun ω z => ‖fderiv ℝ (fderiv ℝ (g ω)) z‖) mj2.norm (by positivity) hFb2 p
      _ ≤ ENNReal.ofReal (cu * ℓn * ℓn) * ENNReal.ofReal (A₂ * κ ^ p * Cu * V) := by
          gcongr
          exact key (fun ω z => ‖fderiv ℝ (fderiv ℝ (g ω)) z‖) A₂ hA₂0 mj2.norm
            (fun _ _ => ContinuousLinearMap.opNorm_nonneg _) hg2 hS2
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

end MainWeighted

section OmittedMass

variable {k m : ℕ}

theorem lintegral_fin_cons_eq {φ : (Fin (m + 1) → Phase1) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z, ∫⁻ Z'' : Fin m → Phase1, φ (Fin.cons z Z'') = ∫⁻ Z', φ Z' := by
  have := sigmaFinite_volume_pi m
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Phase1) 0
  have he : MeasurePreserving e volume
      ((volume : Measure Phase1).prod (volume : Measure (Fin m → Phase1))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure Phase1)) 0
  have hfe : (fun q => φ (e.symm q)) = fun q : Phase1 × (Fin m → Phase1) => φ (Fin.cons q.1 q.2) := by
    funext q; rw [piFinSuccAbove_zero_symm_apply]
  have hm : Measurable fun q : Phase1 × (Fin m → Phase1) => φ (Fin.cons q.1 q.2) := by
    rw [← hfe]; exact hφ.comp e.symm.measurable
  rw [← (he.symm _).lintegral_comp_emb e.symm.measurableEmbedding, hfe]
  exact (lintegral_prod _ hm.aemeasurable).symm

theorem enorm_mark_le {w : Phase1 → ℝ} {B : ℝ} (hwB : ∀ z, |w z| ≤ B) (n : ℕ)
    (Z : Fin n → Phase1) : ‖∏ j, w (Z j)‖ₑ ≤ ENNReal.ofReal (|B| ^ n) := by
  rw [← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal ((abs_prod_mark_le hwB Z).trans
    (pow_le_pow_left₀ ((abs_nonneg _).trans (hwB 0)) (le_abs_self B) n))

/-- Pointwise: `‖H_k(Z_k)‖ₑ ≤ |B|^m ∫⁻ ‖G(Z_k, Z')‖ₑ dZ'`. -/
theorem enorm_markedMarginal_le (G : PS (k + m) → ℝ) {w : Phase1 → ℝ} {B : ℝ}
    (hwB : ∀ z, |w z| ≤ B) (Zk : Fin k → Phase1) :
    ‖markedMarginal k m G w Zk‖ₑ ≤
      ENNReal.ofReal (|B| ^ m) * ∫⁻ Z', ‖G ((markSplit k m).symm (Zk, Z'))‖ₑ := by
  unfold markedMarginal
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun Z' => ?_
  rw [enorm_mul, mul_comm]
  gcongr
  exact enorm_mark_le hwB m Z'

/-- **Weighted mass of `H_k` from that of `G`.** -/
theorem lintegral_polyWeight_markedMarginal_le {G : PS (k + m) → ℝ} (hGm : Measurable G)
    {w : Phase1 → ℝ} {B : ℝ} (hwB : ∀ z, |w z| ≤ B) (p : ℕ) :
    ∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) * ‖markedMarginal k m G w Zk‖ₑ ≤
      ENNReal.ofReal (|B| ^ m) * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ‖G y‖ₑ := by
  calc _ ≤ ∫⁻ Zk, ENNReal.ofReal (|B| ^ m) * (ENNReal.ofReal ((1 + ‖Zk‖) ^ p) *
        ∫⁻ Z', ‖G ((markSplit k m).symm (Zk, Z'))‖ₑ) := by
        refine lintegral_mono fun Zk => ?_
        rw [mul_left_comm]; gcongr; exact enorm_markedMarginal_le G hwB Zk
    _ = ENNReal.ofReal (|B| ^ m) * ∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) *
        ∫⁻ Z', ‖G ((markSplit k m).symm (Zk, Z'))‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by gcongr; exact lintegral_polyWeight_omitted_le hGm.enorm p

/-- Pointwise: `∫⁻ ‖H_{k+1}(Z_k, z)‖ₑ dz ≤ |B|^m ∫⁻ ‖G(Z_k, Z')‖ₑ dZ'`. -/
theorem lintegral_enorm_markedMarginal1_le {G : PS (k + (m + 1)) → ℝ} (hGm : Measurable G)
    {w : Phase1 → ℝ} {B : ℝ} (hwB : ∀ z, |w z| ≤ B) (Zk : Fin k → Phase1) :
    ∫⁻ z, ‖markedMarginal1 k m G w Zk z‖ₑ ≤
      ENNReal.ofReal (|B| ^ m) * ∫⁻ Z', ‖G ((markSplit k (m + 1)).symm (Zk, Z'))‖ₑ := by
  have hφ : Measurable fun Z' : Fin (m + 1) → Phase1 => ‖G ((markSplit k (m + 1)).symm (Zk, Z'))‖ₑ :=
    (hGm.comp ((markSplit k (m + 1)).symm.measurable.comp
      (measurable_const.prodMk measurable_id))).enorm
  rw [← lintegral_fin_cons_eq hφ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  unfold markedMarginal1
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun Z'' => ?_
  rw [enorm_mul, mul_comm]
  gcongr
  exact enorm_mark_le hwB m Z''

/-- Pointwise: `∫⁻∫⁻ ‖H_{k+2}(Z_k, z, z')‖ₑ ≤ |B|^m ∫⁻ ‖G(Z_k, Z')‖ₑ dZ'`. -/
theorem lintegral_enorm_markedMarginal2_le {G : PS (k + (m + 2)) → ℝ} (hGm : Measurable G)
    {w : Phase1 → ℝ} {B : ℝ} (hwB : ∀ z, |w z| ≤ B) (Zk : Fin k → Phase1) :
    ∫⁻ z, ∫⁻ z', ‖markedMarginal2 k m G w Zk z z'‖ₑ ≤
      ENNReal.ofReal (|B| ^ m) * ∫⁻ Z', ‖G ((markSplit k (m + 2)).symm (Zk, Z'))‖ₑ := by
  have hφ : Measurable fun Z' : Fin (m + 2) → Phase1 => ‖G ((markSplit k (m + 2)).symm (Zk, Z'))‖ₑ :=
    (hGm.comp ((markSplit k (m + 2)).symm.measurable.comp
      (measurable_const.prodMk measurable_id))).enorm
  have hc : ∀ (n : ℕ) (z : Phase1), Measurable fun Z1 : Fin n → Phase1 =>
      (Fin.cons z Z1 : Fin (n + 1) → Phase1) := fun n z => by fun_prop
  have hφ1 : ∀ z, Measurable fun Z1 : Fin (m + 1) → Phase1 =>
      ‖G ((markSplit k (m + 2)).symm (Zk, Fin.cons z Z1))‖ₑ := fun z => hφ.comp (hc _ z)
  rw [← lintegral_fin_cons_eq hφ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [← lintegral_fin_cons_eq (hφ1 z), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z' => ?_
  unfold markedMarginal2
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun Z'' => ?_
  rw [enorm_mul, mul_comm]
  gcongr
  exact enorm_mark_le hwB m Z''


/-- Generic composer: a pointwise bound by the omitted-label mass of `G` transfers the
`(1 + ‖Z_k‖)^p`-weighted mass. -/
theorem lintegral_polyWeight_of_omitted_bound {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    {F : (Fin k → Phase1) → V} {G : PS (k + n) → ℝ} (hGm : Measurable G) {c : ℝ≥0∞}
    (hF : ∀ Zk, ‖F Zk‖ₑ ≤ c * ∫⁻ Z', ‖G ((markSplit k n).symm (Zk, Z'))‖ₑ) (p : ℕ) :
    ∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) * ‖F Zk‖ₑ ≤
      c * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ‖G y‖ₑ := by
  have := sigmaFinite_volume_pi n
  calc _ ≤ ∫⁻ Zk, c * (ENNReal.ofReal ((1 + ‖Zk‖) ^ p) *
        ∫⁻ Z', ‖G ((markSplit k n).symm (Zk, Z'))‖ₑ) := by
        refine lintegral_mono fun Zk => ?_
        rw [mul_left_comm]; gcongr; exact hF Zk
    _ = c * ∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ p) *
        ∫⁻ Z', ‖G ((markSplit k n).symm (Zk, Z'))‖ₑ := lintegral_const_mul'' _ (by
          refine Measurable.aemeasurable ?_
          refine (ENNReal.measurable_ofReal.comp ((measurable_const.add
            (measurable_norm : Measurable fun Zk : Fin k → Phase1 => ‖Zk‖)).pow_const p)).mul ?_
          exact ((hGm.comp (markSplit k n).symm.measurable).enorm.lintegral_prod_right'
            (ν := (volume : Measure (Fin n → Phase1)))))
    _ ≤ _ := by gcongr; exact lintegral_polyWeight_omitted_le hGm.enorm p

theorem enorm_coef_le_one (m k : ℕ) :
    ‖(((m + 1 : ℕ) : ℝ) / ((k + (m + 1) : ℕ) : ℝ))‖ₑ ≤ 1 := by
  rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact ENNReal.ofReal_le_one.2 (div_le_one_of_le₀ (by push_cast; linarith) (by positivity))

variable {ψ : Space → ℝ} {ζ a : ℝ}

/-- Pointwise bound for the interaction flux `J_i` by the `H_{k+1}` mass. -/
theorem enorm_fluxJ_le {K : ℝ} (hK : ∀ x, ‖kLoc ψ ζ a x‖ ≤ K) (G : PS (k + (m + 1)) → ℝ)
    {w : Phase1 → ℝ} {B : ℝ} (hwB : ∀ z, |w z| ≤ B) (Z : Fin k → Phase1) (i : Fin k) :
    ‖fluxJ ψ ζ a k (m + 1) G w Z i‖ₑ ≤
      ENNReal.ofReal (|B| * K) * ∫⁻ z, ‖markedMarginal1 k m G w Z z‖ₑ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  simp only [fluxJ]
  rw [enorm_smul]
  calc _ ≤ 1 * ∫⁻ z, ‖markedMarginal1 k m G w Z z • (w z • kLoc ψ ζ a ((Z i).1 - z.1))‖ₑ :=
        mul_le_mul' (enorm_coef_le_one m k) (enorm_integral_le_lintegral_enorm _)
    _ ≤ _ := by
        rw [one_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun z => ?_
        rw [enorm_smul, enorm_smul, mul_comm]
        gcongr
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul ((hwB z).trans (le_abs_self B)) (hK _)
          (norm_nonneg _) (abs_nonneg _))

theorem norm_fderiv_apply_vel_le {w : Phase1 → ℝ} (z : Phase1) (v : Space) :
    ‖fderiv ℝ w z ((0 : Space), v)‖ ≤ ‖fderiv ℝ w z‖ * ‖v‖ := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]

/-- Pointwise bound for the source `S₁` by the `H_{k+1}` mass. -/
theorem enorm_srcS1_le {K : ℝ} (hK : ∀ x, ‖kLoc ψ ζ a x‖ ≤ K) (G : PS (k + (m + 1)) → ℝ)
    {w : Phase1 → ℝ} {B : ℝ} (hDw : ∀ z, ‖fderiv ℝ w z‖ ≤ B) (Z : Fin k → Phase1) :
    ‖srcS1 ψ ζ a k (m + 1) G w Z‖ₑ ≤
      ENNReal.ofReal (k * (B * K)) * ∫⁻ z, ‖markedMarginal1 k m G w Z z‖ₑ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hDw 0)
  simp only [srcS1]
  rw [enorm_mul]
  calc _ ≤ 1 * ∫⁻ z, ‖markedMarginal1 k m G w Z z *
          ∑ i, fderiv ℝ w z ((0 : Space), kLoc ψ ζ a (z.1 - (Z i).1))‖ₑ :=
        mul_le_mul' (enorm_coef_le_one m k) (enorm_integral_le_lintegral_enorm _)
    _ ≤ _ := by
        rw [one_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun z => ?_
        rw [enorm_mul, mul_comm]
        gcongr
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ((norm_sum_le _ _).trans ?_)
        calc ∑ i, ‖fderiv ℝ w z ((0 : Space), kLoc ψ ζ a (z.1 - (Z i).1))‖
            ≤ ∑ _i : Fin k, B * K := Finset.sum_le_sum fun i _ =>
              (norm_fderiv_apply_vel_le z _).trans (mul_le_mul (hDw z) (hK _) (norm_nonneg _) hB0)
          _ = k * (B * K) := by simp

/-- Pointwise bound for the source `S₂` by the `H_{k+2}` mass. -/
theorem enorm_srcS2_le {K : ℝ} (hK : ∀ x, ‖kLoc ψ ζ a x‖ ≤ K) (G : PS (k + (m + 2)) → ℝ)
    {w : Phase1 → ℝ} {B : ℝ} (hwB : ∀ z, |w z| ≤ B) (hDw : ∀ z, ‖fderiv ℝ w z‖ ≤ B)
    (Z : Fin k → Phase1) :
    ‖srcS2 ψ ζ a k (m + 2) G w Z‖ₑ ≤
      ENNReal.ofReal ((m + 2) * (B * K * B)) * ∫⁻ z, ∫⁻ z', ‖markedMarginal2 k m G w Z z z'‖ₑ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hDw 0)
  simp only [srcS2]
  rw [enorm_mul]
  have hc : ‖(((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / ((k + (m + 2) : ℕ) : ℝ))‖ₑ ≤
      ENNReal.ofReal (m + 2) := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc]
    have : ((m + 1 : ℕ) : ℝ) / ((k + (m + 2) : ℕ) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by push_cast; linarith) (by positivity)
    calc ((m + 2 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / ((k + (m + 2) : ℕ) : ℝ)) ≤ ((m + 2 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = m + 2 := by push_cast; ring
  calc _ ≤ ENNReal.ofReal (m + 2) * ∫⁻ z, ∫⁻ z', ‖markedMarginal2 k m G w Z z z' *
          (fderiv ℝ w z ((0 : Space), kLoc ψ ζ a (z.1 - z'.1)) * w z')‖ₑ := by
        refine mul_le_mul' hc ((enorm_integral_le_lintegral_enorm _).trans ?_)
        exact lintegral_mono fun z => enorm_integral_le_lintegral_enorm _
    _ ≤ ENNReal.ofReal (m + 2) * ∫⁻ z, ∫⁻ z', ENNReal.ofReal (B * K * B) *
          ‖markedMarginal2 k m G w Z z z'‖ₑ := by
        gcongr with z z'
        rw [enorm_mul, mul_comm]
        gcongr
        rw [← ofReal_norm, norm_mul]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul ((norm_fderiv_apply_vel_le z _).trans
          (mul_le_mul (hDw z) (hK _) (norm_nonneg _) hB0)) ?_ (norm_nonneg _) (by positivity))
        rw [Real.norm_eq_abs]; exact hwB z'
    _ = _ := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- Pointwise bound for the `S₃` majorant by the `H_{k+1}` mass. -/
theorem enorm_srcS3Bound_le (bs : ℝ) (G : PS (k + (m + 1)) → ℝ) {w : Phase1 → ℝ} {B : ℝ}
    (hDw : ∀ z, ‖fderiv ℝ w z‖ ≤ B) (Z : Fin k → Phase1) :
    ‖srcS3Bound k bs (m + 1) G w Z‖ₑ ≤
      ENNReal.ofReal (2 * (m + 1) * |bs| * B) * ∫⁻ z, ‖markedMarginal1 k m G w Z z‖ₑ := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hDw 0)
  simp only [srcS3Bound]
  rw [enorm_mul]
  have hc : ‖2 * ((m + 1 : ℕ) : ℝ) * bs‖ₑ = ENNReal.ofReal (2 * (m + 1) * |bs|) := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_mul]; push_cast
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_nonneg (by positivity : (0:ℝ) ≤ m + 1)]
  rw [hc]
  calc _ ≤ ENNReal.ofReal (2 * (m + 1) * |bs|) *
        ∫⁻ z, ENNReal.ofReal B * ‖markedMarginal1 k m G w Z z‖ₑ := by
        refine mul_le_mul' le_rfl ((enorm_integral_le_lintegral_enorm _).trans ?_)
        refine lintegral_mono fun z => ?_
        rw [enorm_mul]
        gcongr
        have h0 : 0 ≤ velDerivNorm w z := norm_nonneg _
        rw [← ofReal_norm, Real.norm_of_nonneg h0]
        exact ENNReal.ofReal_le_ofReal ((velDerivNorm_le w z).trans (hDw z))
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]

end OmittedMass

section DensityUnif

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- **Polynomial-weight mass of the transported density, uniform in `t ∈ [0, T]`** : for a bounded measurable launch density `G₀` vanishing outside a ball,
`∫ (1 + ‖y‖)^p |E G₀(Ψ_ω y)| dy ≤ C` for every `t ∈ [0, T]` and every family `Ψ` of inverse path
maps at time `t`. -/
theorem zetaAux_density_polyWeight_unif [IsProbabilityMeasure P] {N : ℕ}
    {W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hW' : HRS.IsBrownianFiltration P ℱ W')
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    (hE : IsLipSpaceField E) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (ν : ℝ)
    {G₀ : PS N → ℝ} (hG₀m : Measurable G₀) {M₀ : ℝ} (hG₀M : ∀ y, |G₀ y| ≤ M₀) {R : ℝ}
    (hR : 0 ≤ R) (hsupp : ∀ y, G₀ y ≠ 0 → ‖y‖ ≤ R) {T : ℝ} (hT : 0 ≤ T) (p : ℕ) :
    ∃ C : ℝ, ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ (Ψ : Ω → PS N ≃ₜ PS N),
      (∀ ω y, Ψ ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν)
        (fun s => W' s ω) y t) = y) →
      (Measurable fun q : Ω × PS N => Ψ q.1 q.2) →
        ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ‖∫ ω, G₀ (Ψ ω y) ∂P‖ₑ ≤ ENNReal.ofReal C := by
  obtain ⟨ρ, hρ0, hbox⟩ := zetaAux_support_box_unif (N := N) hψ hξ hζ ha hb hbpos hE hEM ν hT hR
  obtain ⟨Cu, hCu⟩ := integral_pow_noiseMajorant_le_unif hW' (T := T) (c := 1 + ρ)
    (by positivity) p
  have hHaar : (volume : Measure (PS N)).IsAddHaarMeasure := by
    have h1 : (volume : Measure (Cfg N)).IsAddHaarMeasure :=
      Measure.pi.isAddHaarMeasure (μ := fun _ : Fin N => (volume : Measure Space))
    show ((volume : Measure (Cfg N)).prod (volume : Measure (Cfg N))).IsAddHaarMeasure
    exact Measure.prod.instIsAddHaarMeasure _ _
  set κ : ℝ := noiseKappa ν with hκ
  have hκ0 : 0 ≤ κ := le_trans zero_le_one (one_le_noiseKappa ν)
  set V : ℝ := ((volume : Measure (PS N)) (closedBall 0 ρ)).toReal with hV
  have hM0 : 0 ≤ M₀ := (abs_nonneg _).trans (hG₀M 0)
  refine ⟨M₀ * κ ^ p * Cu * V, fun {t} ht Ψ hΨ hjm => ?_⟩
  have hCu0 : 0 ≤ Cu := (integral_nonneg fun ω => by
    have := noiseMajorant_nonneg W' t ω; positivity).trans (hCu t ht)
  set r : Ω → ℝ := fun ω => κ * (1 + ρ + noiseMajorant W' t ω) with hr
  have hr0 : ∀ ω, 0 ≤ r ω := fun ω => by
    have := noiseMajorant_nonneg W' t ω; positivity
  have hgm : Measurable fun q : Ω × PS N => ‖G₀ (Ψ q.1 q.2)‖ := (hG₀m.comp hjm).norm
  have hint : Integrable (fun ω => M₀ * r ω ^ p) P := by
    refine ((integrable_pow_noiseMajorant hW' t (c := 1 + ρ) (by positivity) p).const_mul
      (M₀ * κ ^ p)).congr (Eventually.of_forall fun ω => ?_)
    simp only [hr, mul_pow]; ring
  have hE1 : ∫⁻ ω, ENNReal.ofReal (M₀ * r ω ^ p) ∂P ≤ ENNReal.ofReal (M₀ * κ ^ p * Cu) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => by
      have := hr0 ω; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ∫ ω, M₀ * r ω ^ p ∂P = M₀ * κ ^ p * ∫ ω, (1 + ρ + noiseMajorant W' t ω) ^ p ∂P := by
      rw [← integral_const_mul]; congr 1; funext ω; simp only [hr, mul_pow]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (hCu t ht) (by positivity)
  have hS : ∀ ω z, ‖G₀ (Ψ ω z)‖ ≠ 0 →
      ‖z.2 - noiseVel ν (fun s => W' s ω) t‖ ≤ ρ ∧
        ‖z.1 - ∫ s in Icc 0 t, noiseVel ν (fun s => W' s ω) s‖ ≤ ρ := fun ω z h =>
    hbox ht (hW'.cont ω) (hW'.zero ω) (Ψ ω) (hΨ ω) hsupp (norm_ne_zero_iff.1 h)
  calc ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ‖∫ ω, G₀ (Ψ ω y) ∂P‖ₑ
      ≤ ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ p) * ∫⁻ ω, ENNReal.ofReal ‖G₀ (Ψ ω y)‖ ∂P := by
        refine lintegral_mono fun y => ?_
        gcongr
        refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
        exact lintegral_congr fun ω => (ofReal_norm _).symm
    _ ≤ (∫⁻ ω, ENNReal.ofReal (M₀ * r ω ^ p) ∂P) *
          (volume : Measure (PS N)) (closedBall 0 ρ) :=
        lintegral_polyWeight_lintegral_le_of_box hgm (fun _ _ => norm_nonneg _)
          (fun ω z => by rw [Real.norm_eq_abs]; exact hG₀M _)
          (fun ω => ⟨noiseVel ν (fun s => W' s ω) t,
            ∫ s in Icc 0 t, noiseVel ν (fun s => W' s ω) s, fun z hz => hS ω z hz⟩)
          (fun ω z hz => one_add_norm_le_noiseRadius ν (hW'.cont ω) (hS ω z hz).1 (hS ω z hz).2) p
    _ ≤ ENNReal.ofReal (M₀ * κ ^ p * Cu) * ENNReal.ofReal V := by
        rw [hV, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
        gcongr
    _ = ENNReal.ofReal (M₀ * κ ^ p * Cu * V) := (ENNReal.ofReal_mul (by positivity)).symm

end DensityUnif

/-- Conversion: a finite `(1 + ‖Z‖)^p`-weighted lintegral bound gives integrability of the weighted
norm and the corresponding Bochner bound. -/
theorem integrable_polyWeight_of_lintegral_le {X V : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup V] {μ : Measure X}
    {f : X → V} (hf : AEStronglyMeasurable f μ) {p : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ p) * ‖f Z‖ₑ ∂μ ≤ ENNReal.ofReal C) :
    Integrable (fun Z => (1 + ‖Z‖) ^ p * ‖f Z‖) μ ∧ ∫ Z, (1 + ‖Z‖) ^ p * ‖f Z‖ ∂μ ≤ C := by
  have he : ∀ Z, ‖(1 + ‖Z‖) ^ p * ‖f Z‖‖ₑ = ENNReal.ofReal ((1 + ‖Z‖) ^ p) * ‖f Z‖ₑ := by
    intro Z
    rw [enorm_mul, enorm_norm, Real.enorm_of_nonneg (by positivity)]
  have hm : AEStronglyMeasurable (fun Z => (1 + ‖Z‖) ^ p * ‖f Z‖) μ :=
    ((continuous_const.add continuous_norm).pow p).aestronglyMeasurable.mul hf.norm
  have hfin : ∫⁻ Z, ‖(1 + ‖Z‖) ^ p * ‖f Z‖‖ₑ ∂μ ≤ ENNReal.ofReal C := by
    simp_rw [he]; exact h
  have hI : Integrable (fun Z => (1 + ‖Z‖) ^ p * ‖f Z‖) μ :=
    ⟨hm, lt_of_le_of_lt hfin ENNReal.ofReal_lt_top⟩
  refine ⟨hI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun Z => by positivity) hm]
  refine ENNReal.toReal_le_of_le_ofReal hC ?_
  refine le_trans (le_of_eq (lintegral_congr fun Z => ?_)) h
  rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]

end TerminalFieldCoulomb.Hierarchy
