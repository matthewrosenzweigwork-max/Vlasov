import Mathlib
import TerminalFieldCoulomb.Cube.OperatorDet

/-!
# Joint `(s, x)`-measurability of the signed response along a path (for `cube_volterra`, the corresponding source passage)

The Minkowski step `‖∫₀ᵗ T_{s,t}c(s) ds‖_p ≤ ∫₀ᵗ ‖T_{s,t}c(s)‖_p ds` needs the time integrand
`(s, x) ↦ T_{s,t}[c(s)](x)` (`rieszTVec … s t N (Z s) (c s) x`) to be a.e. strongly measurable
for the product of a time measure and Lebesgue measure.  `s` enters through the initial time of
the prescribed flow (inside an `fderiv` of an expectation), the phases `Z s` and the clip `c s`.

Route: along a measurable path version `gp` of the noise,
* `measurable_presFlow_initial_gp`: `(s, z, ω) ↦ Ψ^ω_{s,t}(z)` is jointly measurable
  (Carathéodory: continuous in `(s, z)` by `continuous_presFlow_joint`, measurable in `ω`);
* `measurable_flowVelDeriv_initial_gp`: `(s, z, v, ω) ↦ D_vY_t[v]` is jointly measurable, as the
  pointwise limit of difference quotients of the (jointly measurable) flow;
* `fderiv_presTransition_testH_vel` (RieszIdentity) writes each component of `T_{s,t}c` as an
  expectation of a jointly measurable integrand, so `StronglyMeasurable.integral_prod_right`
  applies (`stronglyMeasurable_rieszT_gp`);
* `aestronglyMeasurable_rieszTVec_time`: for measurable `s ↦ Z s`, `s ↦ c s` and any time
  measure carried by `s ≤ t`, the integrand is a.e. strongly measurable on `μ.prod volume`;
  `aestronglyMeasurable_rieszTVec_Ioc` is the form `(volume.restrict (Ioc 0 t)).prod volume`;
* `measurable_clipTerm_path`: `s ↦ (clipTerm ψ ξ a b E N s (X s) i)ᵢ` is measurable for measurable
  `b`, `X` and a jointly continuous field `E`; `aestronglyMeasurable_rieszTVec_clip_Ioc` combines
  both for `c s = clipTerm (selfConv φ) …` at the positions of `Z s`.

No continuity of the Jacobian in the initial time is needed.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed
  TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Hierarchy

section Flow

variable {Ω : Type*} [MeasurableSpace Ω] {E : ℝ → Space → Space}
  {DE : ℝ → Space → Space →L[ℝ] Space}

/-- `(s, z, ω) ↦ Ψ^ω_{s,t}(z)` is jointly measurable along a measurable path version `gp`. -/
theorem measurable_presFlow_initial_gp (hE : IsLipSpaceField E) {gp : Ω → C(ℝ, Space)}
    (hgp : Measurable gp) (t : ℝ) :
    Measurable fun q : (ℝ × Phase) × Ω => presFlow E (gp q.2) q.1.1 q.1.2 t := by
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := fun (p : ℝ × Phase) (ω : Ω) => presFlow E (gp ω) p.1 p.2 t)
    (fun ω => continuous_presFlow_joint hE (gp ω).continuous t)
    (fun p => (continuous_presFlow_path hE p.1 t p.2).measurable.comp hgp)
  exact h

/-- `(s, z, v, ω) ↦ D_vY_t[v] = posL (D_zΨ^ω_{s,t}(z) (0, v))` is jointly measurable along a
measurable path version `gp` (limit of difference quotients). -/
theorem measurable_flowVelDeriv_initial_gp (hE : IsC1SpaceField E DE)
    {gp : Ω → C(ℝ, Space)} (hgp : Measurable gp) (t : ℝ) :
    Measurable fun q : (ℝ × Phase × Space) × Ω =>
      posL (fderiv ℝ (fun z => presFlow E (gp q.2) q.1.1 z t) q.1.2.1 (velIn q.1.2.2)) := by
  have hF := measurable_presFlow_initial_gp hE.toIsLipSpaceField hgp t
  have h1 : Measurable fun q : (ℝ × Phase × Space) × Ω => presFlow E (gp q.2) q.1.1 q.1.2.1 t :=
    hF.comp (f := fun q : (ℝ × Phase × Space) × Ω => ((q.1.1, q.1.2.1), q.2)) (by fun_prop)
  have hn : ∀ n : ℕ, Measurable fun q : (ℝ × Phase × Space) × Ω => posL (((n : ℝ) + 1) •
      (presFlow E (gp q.2) q.1.1 (q.1.2.1 + ((n : ℝ) + 1)⁻¹ • velIn q.1.2.2) t -
        presFlow E (gp q.2) q.1.1 q.1.2.1 t)) := fun n => by
    have h2 : Measurable fun q : (ℝ × Phase × Space) × Ω =>
        presFlow E (gp q.2) q.1.1 (q.1.2.1 + ((n : ℝ) + 1)⁻¹ • velIn q.1.2.2) t :=
      hF.comp (f := fun q : (ℝ × Phase × Space) × Ω =>
        ((q.1.1, q.1.2.1 + ((n : ℝ) + 1)⁻¹ • velIn q.1.2.2), q.2)) (by fun_prop)
    have h3 := (h2.sub h1).const_smul ((n : ℝ) + 1)
    exact posL.continuous.measurable.comp h3
  have hc : Tendsto (fun n : ℕ => ‖(n : ℝ) + 1‖) atTop atTop := by
    refine (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).congr fun n => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine measurable_of_tendsto_metrizable hn (tendsto_pi_nhds.2 fun q => ?_)
  refine (posL.continuous.tendsto _).comp ?_
  exact (hasFDerivAt_presFlow_jacobian hE (gp q.2).continuous q.1.1 t q.1.2.1
    ).differentiableAt.hasFDerivAt.lim (velIn q.1.2.2) hc

/-- The integrand of `∇_v P_{s,t}[(K∗φ_a)^ℓ(x - ·)](z) · v` (`fderiv_presTransition_testH_vel`) is
jointly measurable in `((s, z, v, x), ω)`. -/
theorem measurable_rieszT_integrand (hE : IsC1SpaceField E DE) {gp : Ω → C(ℝ, Space)}
    (hgp : Measurable gp) {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {a : ℝ} (ha : 0 < a)
    (t : ℝ) (ℓ : Fin 3) :
    Measurable fun q : (ℝ × Phase × Space × Space) × Ω =>
      -∑ j, posL (fderiv ℝ (fun z => presFlow E (gp q.2) q.1.1 z t) q.1.2.1
          (velIn q.1.2.2.1)) j *
        dKconv j ℓ (mollScale φ a) (q.1.2.2.2 - (presFlow E (gp q.2) q.1.1 q.1.2.1 t).pos) := by
  have hD := measurable_flowVelDeriv_initial_gp hE hgp t
  have hF := measurable_presFlow_initial_gp hE.toIsLipSpaceField hgp t
  have m1 : Measurable fun q : (ℝ × Phase × Space × Space) × Ω =>
      ((q.1.1, q.1.2.1, q.1.2.2.1), q.2) :=
    (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
      measurable_fst.snd.snd.fst)).prodMk measurable_snd
  have m2 : Measurable fun q : (ℝ × Phase × Space × Space) × Ω => ((q.1.1, q.1.2.1), q.2) :=
    (measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd
  refine (Finset.measurable_sum _ fun j _ => ?_).neg
  exact ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.measurable.comp (hD.comp m1)).mul
    ((dKconv_mollScale_facts hφ ha j ℓ).1.measurable.comp (measurable_fst.snd.snd.snd.sub
      (posL.continuous.measurable.comp (hF.comp m2))))

/-- The expectation `(s, z, v, x) ↦ 𝔼[-∑_j (D_vY_t[v])^j ((∂_jK^ℓ) ∗ φ_a)(x - Y_t)]` is strongly
measurable (Fubini–Tonelli measurability). -/
theorem stronglyMeasurable_rieszT_gp (hE : IsC1SpaceField E DE) {gp : Ω → C(ℝ, Space)}
    (hgp : Measurable gp) (P : Measure Ω) [SFinite P] {φ : Space → ℝ}
    (hφ : IsRadialMollifier φ) {a : ℝ} (ha : 0 < a) (t : ℝ) (ℓ : Fin 3) :
    StronglyMeasurable fun q : ℝ × Phase × Space × Space => ∫ ω,
      -∑ j, posL (fderiv ℝ (fun z => presFlow E (gp ω) q.1 z t) q.2.1 (velIn q.2.2.1)) j *
        dKconv j ℓ (mollScale φ a) (q.2.2.2 - (presFlow E (gp ω) q.1 q.2.1 t).pos) ∂P :=
  StronglyMeasurable.integral_prod_right
    (f := fun (q : ℝ × Phase × Space × Space) (ω : Ω) =>
      -∑ j, posL (fderiv ℝ (fun z => presFlow E (gp ω) q.1 z t) q.2.1 (velIn q.2.2.1)) j *
        dKconv j ℓ (mollScale φ a) (q.2.2.2 - (presFlow E (gp ω) q.1 q.2.1 t).pos))
    (measurable_rieszT_integrand hE hgp hφ ha t ℓ).stronglyMeasurable

/-- **Joint measurability of the Volterra integrand** (for `cube_volterra`, the corresponding source passage): for
measurable phases `s ↦ Z s` and terms `s ↦ c s`, and any time measure `μ` carried by `s ≤ t`,
`(s, x) ↦ T_{s,t}[c(s)](x)` (with phases `Z s`) is a.e. strongly measurable on `μ.prod volume`. -/
theorem aestronglyMeasurable_rieszTVec_time {P : Measure Ω} [IsProbabilityMeasure P]
    {Bm : ℝ≥0 → Ω → Space} {ν : ℝ} (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hBm : ∀ r, Measurable (Bm r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => Bm r ω) {φ : Space → ℝ} (hφ : IsRadialMollifier φ)
    {a : ℝ} (ha : 0 < a) (t : ℝ) (N : ℕ) {Z : ℝ → Fin N → Phase} (hZ : Measurable Z)
    {c : ℝ → Fin N → Space} (hc : Measurable c) {μ : Measure ℝ} (hμ : ∀ᵐ s ∂μ, s ≤ t) :
    AEStronglyMeasurable
      (fun q : ℝ × Space => rieszTVec P Bm ν E φ a q.1 t N (Z q.1) (c q.1) q.2)
      (μ.prod volume) := by
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path (P := P) hBm hBc ν
  set G : Fin 3 → ℝ × Phase × Space × Space → ℝ := fun ℓ q => ∫ ω,
      -∑ j, posL (fderiv ℝ (fun z => presFlow E (gp ω) q.1 z t) q.2.1 (velIn q.2.2.1)) j *
        dKconv j ℓ (mollScale φ a) (q.2.2.2 - (presFlow E (gp ω) q.1 q.2.1 t).pos) ∂P with hG
  have hGm : ∀ ℓ, Measurable (G ℓ) := fun ℓ =>
    (stronglyMeasurable_rieszT_gp hE hgp P hφ ha t ℓ).measurable
  have hFm : Measurable fun q : ℝ × Space =>
      (WithLp.toLp 2 (fun ℓ => (N : ℝ)⁻¹ * ∑ i, G ℓ (q.1, Z q.1 i, c q.1 i, q.2)) : Space) := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun ℓ => ?_)
    refine (Finset.measurable_sum _ fun i _ => (hGm ℓ).comp ?_).const_mul _
    exact measurable_fst.prodMk ((((measurable_pi_apply i).comp (hZ.comp measurable_fst))).prodMk
      ((((measurable_pi_apply i).comp (hc.comp measurable_fst))).prodMk measurable_snd))
  refine hFm.aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ] with q hq
  show (WithLp.toLp 2 _ : Space) = WithLp.toLp 2 _
  congr 1
  funext ℓ
  unfold rieszT
  simp only [hG, fderiv_presTransition_testH_vel hE hB hDE hgp hgpe hφ ha hq]

/-- The Volterra integrand on `(volume.restrict (Ioc 0 t)).prod volume`, the form consumed by
`eLpNorm_intervalIntegral_le` (Cube/MinkowskiIntegral). -/
theorem aestronglyMeasurable_rieszTVec_Ioc {P : Measure Ω} [IsProbabilityMeasure P]
    {Bm : ℝ≥0 → Ω → Space} {ν : ℝ} (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hBm : ∀ r, Measurable (Bm r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => Bm r ω) {φ : Space → ℝ} (hφ : IsRadialMollifier φ)
    {a : ℝ} (ha : 0 < a) (t : ℝ) (N : ℕ) {Z : ℝ → Fin N → Phase} (hZ : Measurable Z)
    {c : ℝ → Fin N → Space} (hc : Measurable c) :
    AEStronglyMeasurable
      (fun q : ℝ × Space => rieszTVec P Bm ν E φ a q.1 t N (Z q.1) (c q.1) q.2)
      ((volume.restrict (Ioc 0 t)).prod volume) :=
  aestronglyMeasurable_rieszTVec_time hE hB hDE hBm hBc hφ ha t N hZ hc
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hs => hs.2)

end Flow

/-- **The clip along a path is measurable in time**: for measurable `b` and positions `X`, and a
jointly continuous field `E`, `s ↦ (clipTerm ψ ξ a b E N s (X s) i)ᵢ` is measurable. -/
theorem measurable_clipTerm_path {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {ξ : ℝ → ℝ}
    (hξ : IsClipProfile ξ) {a : ℝ} (ha : 0 < a) {b : ℝ → ℝ} (hb : Measurable b)
    {E : ℝ → Space → Space} (hE : Continuous (uncurry E)) (N : ℕ) {X : ℝ → Fin N → Space}
    (hX : Measurable X) :
    Measurable fun s => fun i => clipTerm ψ ξ a b E N s (X s) i := by
  refine measurable_pi_iff.2 fun i => ?_
  have hK := (hψ.contDiff_kernelSmooth ha).continuous
  have hXi : ∀ j, Measurable fun s => X s j := fun j => (measurable_pi_apply j).comp hX
  have hy : Measurable fun s => empSmoothField ψ a N (X s) (X s i) - E s (X s i) := by
    have hs : Measurable fun s => ∑ j, kernelSmooth ψ a (X s i - X s j) :=
      Finset.measurable_fun_sum _ fun j _ => hK.measurable.comp ((hXi i).sub (hXi j))
    have he : Measurable fun s => empSmoothField ψ a N (X s) (X s i) :=
      hs.const_smul ((N : ℝ)⁻¹)
    have hEi : Measurable fun s => E s (X s i) :=
      hE.measurable.comp (measurable_id.prodMk (hXi i))
    exact he.sub hEi
  have hr : Measurable fun s => ‖empSmoothField ψ a N (X s) (X s i) - E s (X s i)‖ ^ 2 / b s ^ 2 :=
    (hy.norm.pow_const 2).div (hb.pow_const 2)
  have hξm : Measurable fun s =>
      ξ (‖empSmoothField ψ a N (X s) (X s i) - E s (X s i)‖ ^ 2 / b s ^ 2) :=
    hξ.smooth.continuous.measurable.comp hr
  exact hξm.smul hy

/-- **The cube_volterra integrand with the clip** (the corresponding source passage): with `cᵢ(s) = clipTerm` at the
positions of `Z s` (same field `E` in the clip and the flow), the integrand is a.e. strongly
measurable on `(volume.restrict (Ioc 0 t)).prod volume`. -/
theorem aestronglyMeasurable_rieszTVec_clip_Ioc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Bm : ℝ≥0 → Ω → Space} {ν : ℝ}
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    {B : ℝ} (hB : 0 ≤ B) (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hBm : ∀ r, Measurable (Bm r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => Bm r ω) {φ : Space → ℝ} (hφ : IsRadialMollifier φ)
    {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ)
    {a : ℝ} (ha : 0 < a) {b : ℝ → ℝ} (hb : Measurable b) (t : ℝ) (N : ℕ)
    {Z : ℝ → Fin N → Phase} (hZ : Measurable Z) :
    AEStronglyMeasurable
      (fun q : ℝ × Space => rieszTVec P Bm ν E φ a q.1 t N (Z q.1)
        (fun i => clipTerm ψ ξ a b E N q.1 (fun j => (Z q.1 j).pos) i) q.2)
      ((volume.restrict (Ioc 0 t)).prod volume) := by
  have hX : Measurable fun s => fun j => (Z s j).pos :=
    measurable_pi_iff.2 fun j => posL.continuous.measurable.comp
      ((measurable_pi_apply j).comp hZ)
  exact aestronglyMeasurable_rieszTVec_Ioc (c := fun s i => clipTerm ψ ξ a b E N s
    (fun j => (Z s j).pos) i) hE hB hDE hBm hBc hφ ha t N hZ
    (measurable_clipTerm_path hψ hξ ha hb hE.continuous N hX)

end TerminalFieldCoulomb.Cube
