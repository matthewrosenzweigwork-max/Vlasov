import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedTimeCont
import TerminalFieldCoulomb.Hierarchy.EnergyAbs
import TerminalFieldCoulomb.Hierarchy.MarkedGenSplit
import TerminalFieldCoulomb.Hierarchy.MarkedPieces
import TerminalFieldCoulomb.Hierarchy.MarkedEqPre

/-!
# Flux form of the marked weak equation and the energy identity (`hier_smooth_regularity`,
the corresponding source passage; A42)

* `integral_diffusion_ibp`: the one integration by parts for `ν Δ_V`;
* `bracket_eq_ell`: for a time-independent `C²_c` test `ψ`, the weak bracket of eq:markedeq
  (`retGen` + fluxes `J_i, C_i` + sources `S_1, S_2, S_3`) equals `ℓ_s(ψ) = ∫ Dψ(A) + ψ B`, with
  `A = H·retField − ν ∑ (DH e_{ic}) e_{ic} + ∑ vIn i (J_i + C_i)` (`fluxA`), `B = S₁ + S₂ + S₃`;
* `energy_identity_flux`: `energy_identity_cut` for such an `H` (continuity only on `[0,T] × X`,
  clamped in time; fluxes jointly measurable and a.e. bounded by a continuous majorant).
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy
open MeasureTheory Set Function Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ X] {μ : Measure X} [μ.IsAddHaarMeasure]

/-- One integration by parts in a fixed direction `e`: `∫ D²ψ(e,e) H = −∫ Dψ(e) DH(e)`. -/
theorem integral_diffusion_ibp {ψ H : X → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψs : HasCompactSupport ψ)
    (hH : ContDiff ℝ 1 H) (e : X) :
    ∫ z, fderiv ℝ (fderiv ℝ ψ) z e e * H z ∂μ = -∫ z, fderiv ℝ ψ z e * fderiv ℝ H z e ∂μ := by
  set f : X → ℝ := fun z => fderiv ℝ ψ z e with hf
  have hψ1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (m := 1) (by norm_num)
  have hfc : ContDiff ℝ 1 f := hψ1.clm_apply contDiff_const
  have hfs : HasCompactSupport f :=
    (hψs.fderiv ℝ).comp_left (g := fun L : X →L[ℝ] ℝ => L e) (by simp)
  have hfd : ∀ z, fderiv ℝ f z e = fderiv ℝ (fderiv ℝ ψ) z e e := by
    intro z
    have h1 : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) z) z :=
      ((hψ1.differentiable (by norm_num)) z).hasFDerivAt
    have := h1.clm_apply (hasFDerivAt_const e z)
    simp only [hf]
    rw [this.fderiv]
    simp
  have hHc : Continuous H := hH.continuous
  have hHd : Continuous fun z => fderiv ℝ H z e :=
    (hH.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hfdc : Continuous fun z => fderiv ℝ f z e :=
    (hfc.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hfdS : HasCompactSupport fun z => fderiv ℝ f z e :=
    (hfs.fderiv ℝ).comp_left (g := fun L : X →L[ℝ] ℝ => L e) (by simp)
  have I1 : Integrable (fun z => fderiv ℝ f z e * H z) μ :=
    (hfdc.mul hHc).integrable_of_hasCompactSupport hfdS.mul_right
  have I2 : Integrable (fun z => f z * fderiv ℝ H z e) μ :=
    (hfc.continuous.mul hHd).integrable_of_hasCompactSupport hfs.mul_right
  have I3 : Integrable (fun z => f z * H z) μ :=
    (hfc.continuous.mul hHc).integrable_of_hasCompactSupport hfs.mul_right
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := f) (g := H)
    (v := e) I1 I2 I3 (fun x _ => (hfc.differentiable (by norm_num)) x)
    (fun x _ => (hH.differentiable (by norm_num)) x)
  have e2 : ∫ x, fderiv ℝ f x e * H x ∂μ = ∫ z, fderiv ℝ (fderiv ℝ ψ) z e e * H z ∂μ :=
    integral_congr_ae (Eventually.of_forall fun z => by simp only [hfd])
  rw [e2] at this
  simp only [hf] at this
  linarith


/-- Integrability of `Dψ(g)` for a locally a.e. bounded measurable `g`. -/
theorem integrable_fderiv_apply_ae {ψ : X → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψs : HasCompactSupport ψ)
    {g : X → X} (hg : Measurable g) {c : ℝ} (hc : ∀ᵐ z ∂μ, z ∈ tsupport ψ → ‖g z‖ ≤ c) :
    Integrable (fun z => fderiv ℝ ψ z (g z)) μ := by
  have hDc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by norm_num)
  obtain ⟨cD, hcD⟩ : ∃ c, ∀ z, ‖fderiv ℝ ψ z‖ ≤ c := by
    obtain ⟨c, hc⟩ := hDc.bounded_above_of_compact_support (hψs.fderiv ℝ)
    exact ⟨c, hc⟩
  have hm : AEStronglyMeasurable (fun z => fderiv ℝ ψ z (g z)) μ :=
    ContinuousLinearMap.aestronglyMeasurable_comp₂ (ContinuousLinearMap.id ℝ (X →L[ℝ] ℝ))
      hDc.aestronglyMeasurable hg.aestronglyMeasurable
  have hK : IsCompact (tsupport ψ) := hψs
  have hb : ∀ᵐ z ∂μ, ‖fderiv ℝ ψ z (g z)‖ ≤ (tsupport ψ).indicator (fun _ => cD * c) z := by
    filter_upwards [hc] with z hz
    by_cases hzK : z ∈ tsupport ψ
    · rw [indicator_of_mem hzK]
      exact ((fderiv ℝ ψ z).le_opNorm _).trans
        (mul_le_mul (hcD z) (hz hzK) (norm_nonneg _) ((norm_nonneg _).trans (hcD z)))
    · rw [indicator_of_notMem hzK, fderiv_of_notMem_tsupport ℝ hzK]; simp
  refine Integrable.mono' ?_ hm hb
  exact (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)

/-- Integrability of `ψ · s` for a locally a.e. bounded measurable `s`. -/
theorem integrable_mul_ae {ψ : X → ℝ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    {s : X → ℝ} (hs : Measurable s) {c : ℝ} (hc : ∀ᵐ z ∂μ, z ∈ tsupport ψ → |s z| ≤ c) :
    Integrable (fun z => ψ z * s z) μ := by
  obtain ⟨c0, h0⟩ := hψ.bounded_above_of_compact_support hψs
  have hK : IsCompact (tsupport ψ) := hψs
  have hb : ∀ᵐ z ∂μ, ‖ψ z * s z‖ ≤ (tsupport ψ).indicator (fun _ => c0 * c) z := by
    filter_upwards [hc] with z hz
    by_cases hzK : z ∈ tsupport ψ
    · rw [indicator_of_mem hzK, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using h0 z) (hz hzK) (abs_nonneg _)
        ((norm_nonneg _).trans (h0 0))
    · rw [indicator_of_notMem hzK, image_eq_zero_of_notMem_tsupport hzK]; simp
  refine Integrable.mono' ?_ (hψ.aestronglyMeasurable.mul hs.aestronglyMeasurable) hb
  exact (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)


section Flux

open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {k : ℕ}

/-- The velocity basis vector `e_{ic}` of `Fin k → Phase1`. -/
noncomputable def velBasis (i : Fin k) (c : Fin 3) : Fin k → Phase1 := Pi.single i (velUnit1 c)

/-- The flux field `A = H · retField − ν ∑ (DH e_{ic}) e_{ic} + ∑ vIn i (J_i + C_i)`. -/
noncomputable def fluxA (ν : ℝ) (H : (Fin k → Phase1) → ℝ) (rf : Fin k → Phase1)
    (Z : Fin k → Phase1) (J C : Fin k → Space) : Fin k → Phase1 :=
  H Z • rf - ν • ∑ i, ∑ c, (fderiv ℝ H Z (velBasis i c)) • velBasis i c +
    ∑ i, vIn i (J i + C i)



theorem fderiv_fluxA (ν : ℝ) (H : (Fin k → Phase1) → ℝ) (rf Z : Fin k → Phase1)
    (J C : Fin k → Space) (g : (Fin k → Phase1) →L[ℝ] ℝ) :
    g (fluxA ν H rf Z J C) = H Z * g rf - ν * ∑ i, ∑ c, fderiv ℝ H Z (velBasis i c) * g (velBasis i c) +
      ∑ i, g (vIn i (J i)) + ∑ i, g (vIn i (C i)) := by
  simp only [fluxA, map_add, map_sub, map_smul, map_sum, smul_eq_mul, Finset.mul_sum,
    Finset.sum_add_distrib]
  ring

variable {ψ : Space → ℝ} {ζ a : ℝ} {N : ℕ} {E : ℝ → Space → Space}

theorem retGen_const (T ν : ℝ) (ψt : (Fin k → Phase1) → ℝ) (s : ℝ) (Z : Fin k → Phase1) :
    retGen T ν (fun _ => ψt) ψ ζ a N E s Z =
      fderiv ℝ ψt Z (retField ψ ζ a N E s Z) +
        ν * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ ψt) Z (velBasis i c) (velBasis i c) := by
  unfold retGen velBasis
  have : derivWithin (fun r : ℝ => ψt Z) (Icc 0 T) s = 0 := by simp
  rw [this, zero_add]

/-- **Pointwise conversion of the weak bracket into `ℓ_s(ψ)`** (one integration by parts for
`νΔ_V`). -/
theorem bracket_eq_ell {T ν : ℝ} (hT : 0 < T) {s : ℝ} (hs : s ∈ Icc 0 T)
    {ψt H : (Fin k → Phase1) → ℝ} (hψ : ContDiff ℝ 2 ψt) (hψs : HasCompactSupport ψt)
    (hH : ContDiff ℝ 1 H) (hrf : Continuous (retField ψ ζ a N E s : (Fin k → Phase1) → _))
    {J C : (Fin k → Phase1) → Fin k → Space} {S1 S2 S3 : (Fin k → Phase1) → ℝ}
    (hJm : ∀ i, Measurable fun Z => J Z i) (hCm : ∀ i, Measurable fun Z => C Z i)
    (hS1 : Measurable S1) (hS2 : Measurable S2) (hS3 : Measurable S3) {c : ℝ}
    (hbd : ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)), Z ∈ tsupport ψt →
      (∀ i, ‖J Z i‖ ≤ c ∧ ‖C Z i‖ ≤ c) ∧ |S1 Z| ≤ c ∧ |S2 Z| ≤ c ∧ |S3 Z| ≤ c) :
    have := isAddHaar_volume_markCarrier k
    (∫ Z, retGen T ν (fun _ => ψt) ψ ζ a N E s Z * H Z) +
        (∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (J Z i))) + (∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (C Z i))) +
        (∫ Z, ψt Z * S1 Z) + (∫ Z, ψt Z * S2 Z) + (∫ Z, ψt Z * S3 Z) =
      ellFun volume (fun _ Z => fluxA ν H (retField ψ ζ a N E s Z) Z (J Z) (C Z))
        (fun _ Z => S1 Z + S2 Z + S3 Z) s ψt := by
  have := isAddHaar_volume_markCarrier k
  set μ : Measure (Fin k → Phase1) := volume
  have hψ1 : ContDiff ℝ 1 ψt := hψ.of_le (by norm_num)
  have hψ1' : ContDiff ℝ 1 (fderiv ℝ ψt) := hψ.fderiv_right (m := 1) (by norm_num)
  have hDψ : Continuous (fderiv ℝ ψt) := hψ1.continuous_fderiv (by norm_num)
  have hDH : Continuous (fderiv ℝ H) := hH.continuous_fderiv (by norm_num)
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ ψt)) := hψ1'.continuous_fderiv (by norm_num)
  have hDψs : HasCompactSupport (fderiv ℝ ψt) := hψs.fderiv ℝ
  have hD2s : HasCompactSupport (fderiv ℝ (fderiv ℝ ψt)) := hDψs.fderiv ℝ
  have hcsA : ∀ g : (Fin k → Phase1) → (Fin k → Phase1),
      HasCompactSupport fun Z => fderiv ℝ ψt Z (g Z) := fun g =>
    HasCompactSupport.intro hDψs fun z hz => by
      simp [image_eq_zero_of_notMem_tsupport hz]
  have hcsB : ∀ (e : Fin k → Phase1) (g : (Fin k → Phase1) → ℝ),
      HasCompactSupport fun Z => fderiv ℝ (fderiv ℝ ψt) Z e e * g Z := fun e g =>
    HasCompactSupport.intro hD2s fun z hz => by
      simp [image_eq_zero_of_notMem_tsupport hz]
  have hcsC : ∀ (e : Fin k → Phase1) (g : (Fin k → Phase1) → ℝ),
      HasCompactSupport fun Z => fderiv ℝ ψt Z e * g Z := fun e g =>
    HasCompactSupport.intro hDψs fun z hz => by
      simp [image_eq_zero_of_notMem_tsupport hz]
  have iA : Integrable (fun Z => H Z * fderiv ℝ ψt Z (retField ψ ζ a N E s Z)) μ :=
    (hH.continuous.mul (hDψ.clm_apply hrf)).integrable_of_hasCompactSupport
      ((hcsA _).mul_left)
  have iD : ∀ i c, Integrable (fun Z => fderiv ℝ (fderiv ℝ ψt) Z (velBasis i c) (velBasis i c) * H Z) μ :=
    fun i c => (((hD2.clm_apply continuous_const).clm_apply continuous_const).mul
      hH.continuous).integrable_of_hasCompactSupport (hcsB _ _)
  have iP : ∀ i c, Integrable (fun Z => fderiv ℝ H Z (velBasis i c) * fderiv ℝ ψt Z (velBasis i c)) μ :=
    fun i c => (((hDH.clm_apply continuous_const).mul (hDψ.clm_apply continuous_const))
      ).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hDψs fun z hz => by
        simp [image_eq_zero_of_notMem_tsupport hz])
  have iJ : ∀ i, Integrable (fun Z => fderiv ℝ ψt Z (vIn i (J Z i))) μ := fun i =>
    integrable_fderiv_apply_ae (g := fun Z => vIn i (J Z i)) hψ1 hψs
      ((vIn i).continuous.measurable.comp (hJm i)) (c := c)
      (by filter_upwards [hbd] with Z hZ hZK; rw [norm_vIn_apply]; exact (hZ hZK).1 i |>.1)
  have iC : ∀ i, Integrable (fun Z => fderiv ℝ ψt Z (vIn i (C Z i))) μ := fun i =>
    integrable_fderiv_apply_ae (g := fun Z => vIn i (C Z i)) hψ1 hψs
      ((vIn i).continuous.measurable.comp (hCm i)) (c := c)
      (by filter_upwards [hbd] with Z hZ hZK; rw [norm_vIn_apply]; exact (hZ hZK).1 i |>.2)
  have i1 : Integrable (fun Z => ψt Z * S1 Z) μ :=
    integrable_mul_ae hψ1.continuous hψs hS1 (c := c)
      (by filter_upwards [hbd] with Z hZ hZK; exact (hZ hZK).2.1)
  have i2 : Integrable (fun Z => ψt Z * S2 Z) μ :=
    integrable_mul_ae hψ1.continuous hψs hS2 (c := c)
      (by filter_upwards [hbd] with Z hZ hZK; exact (hZ hZK).2.2.1)
  have i3 : Integrable (fun Z => ψt Z * S3 Z) μ :=
    integrable_mul_ae hψ1.continuous hψs hS3 (c := c)
      (by filter_upwards [hbd] with Z hZ hZK; exact (hZ hZK).2.2.2)
  have hibp : ∀ i c, ∫ Z, fderiv ℝ (fderiv ℝ ψt) Z (velBasis i c) (velBasis i c) * H Z ∂μ =
      -∫ Z, fderiv ℝ ψt Z (velBasis i c) * fderiv ℝ H Z (velBasis i c) ∂μ :=
    fun i c => integral_diffusion_ibp hψ hψs hH _
  -- left-hand side, first integral
  have L1 : ∫ Z, retGen T ν (fun _ => ψt) ψ ζ a N E s Z * H Z ∂μ =
      (∫ Z, H Z * fderiv ℝ ψt Z (retField ψ ζ a N E s Z) ∂μ) -
        ν * ∑ i, ∑ c, ∫ Z, fderiv ℝ H Z (velBasis i c) * fderiv ℝ ψt Z (velBasis i c) ∂μ := by
    have e1 : ∀ Z, retGen T ν (fun _ => ψt) ψ ζ a N E s Z * H Z =
        H Z * fderiv ℝ ψt Z (retField ψ ζ a N E s Z) +
          ν * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ ψt) Z (velBasis i c) (velBasis i c) * H Z := by
      intro Z
      rw [retGen_const T ν ψt s Z]
      simp only [add_mul, mul_assoc, Finset.sum_mul]
      ring
    simp only [e1]
    rw [integral_add iA (((integrable_finsetSum _ fun i _ => integrable_finsetSum _
      fun c _ => iD i c).const_mul ν)), integral_const_mul,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun c _ => iD i c]
    simp only [integral_finsetSum _ fun c _ => iD _ c, hibp, Finset.sum_neg_distrib,
      mul_neg]
    simp only [mul_comm (fderiv ℝ ψt _ _) _]
    ring
  have hf2 : Integrable (fun Z => ν * ∑ i, ∑ c, fderiv ℝ H Z (velBasis i c) *
      fderiv ℝ ψt Z (velBasis i c)) μ :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun c _ => iP i c).const_mul ν
  have hf3 : Integrable (fun Z => ∑ i, fderiv ℝ ψt Z (vIn i (J Z i))) μ :=
    integrable_finsetSum _ fun i _ => iJ i
  have hf4 : Integrable (fun Z => ∑ i, fderiv ℝ ψt Z (vIn i (C Z i))) μ :=
    integrable_finsetSum _ fun i _ => iC i
  have eR : ∀ Z, fderiv ℝ ψt Z (fluxA ν H (retField ψ ζ a N E s Z) Z (J Z) (C Z)) +
      ψt Z * (S1 Z + S2 Z + S3 Z) =
      H Z * fderiv ℝ ψt Z (retField ψ ζ a N E s Z) -
        ν * ∑ i, ∑ c, fderiv ℝ H Z (velBasis i c) * fderiv ℝ ψt Z (velBasis i c) +
        ∑ i, fderiv ℝ ψt Z (vIn i (J Z i)) + ∑ i, fderiv ℝ ψt Z (vIn i (C Z i)) +
        (ψt Z * S1 Z + ψt Z * S2 Z + ψt Z * S3 Z) := by
    intro Z
    rw [fderiv_fluxA]
    ring
  unfold ellFun
  simp only [eR]
  set f1 : (Fin k → Phase1) → ℝ := fun Z => H Z * fderiv ℝ ψt Z (retField ψ ζ a N E s Z) with hf1
  set f2 : (Fin k → Phase1) → ℝ := fun Z => ν * ∑ i, ∑ c, fderiv ℝ H Z (velBasis i c) *
      fderiv ℝ ψt Z (velBasis i c) with hf2d
  set f3 : (Fin k → Phase1) → ℝ := fun Z => ∑ i, fderiv ℝ ψt Z (vIn i (J Z i)) with hf3d
  set f4 : (Fin k → Phase1) → ℝ := fun Z => ∑ i, fderiv ℝ ψt Z (vIn i (C Z i)) with hf4d
  have a1 : ∫ Z, (f1 Z - f2 Z + f3 Z + f4 Z + (ψt Z * S1 Z + ψt Z * S2 Z + ψt Z * S3 Z)) ∂μ =
      (∫ Z, f1 Z - f2 Z + f3 Z + f4 Z ∂μ) + ∫ Z, (ψt Z * S1 Z + ψt Z * S2 Z + ψt Z * S3 Z) ∂μ :=
    integral_add (((iA.sub hf2).add hf3).add hf4) ((i1.add i2).add i3)
  have a2 : ∫ Z, (f1 Z - f2 Z + f3 Z + f4 Z) ∂μ =
      (∫ Z, f1 Z - f2 Z + f3 Z ∂μ) + ∫ Z, f4 Z ∂μ :=
    integral_add ((iA.sub hf2).add hf3) hf4
  have a3 : ∫ Z, (f1 Z - f2 Z + f3 Z) ∂μ = (∫ Z, f1 Z - f2 Z ∂μ) + ∫ Z, f3 Z ∂μ :=
    integral_add (iA.sub hf2) hf3
  have a4 : ∫ Z, (f1 Z - f2 Z) ∂μ = (∫ Z, f1 Z ∂μ) - ∫ Z, f2 Z ∂μ := integral_sub iA hf2
  have a5 : ∫ Z, (ψt Z * S1 Z + ψt Z * S2 Z + ψt Z * S3 Z) ∂μ =
      (∫ Z, ψt Z * S1 Z ∂μ) + (∫ Z, ψt Z * S2 Z ∂μ) + ∫ Z, ψt Z * S3 Z ∂μ := by
    rw [integral_add (f := fun Z => ψt Z * S1 Z + ψt Z * S2 Z) (g := fun Z => ψt Z * S3 Z)
      (i1.add i2) i3, integral_add i1 i2]
  have a6 : ∫ Z, f3 Z ∂μ = ∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (J Z i)) ∂μ :=
    integral_finsetSum _ fun i _ => iJ i
  have a7 : ∫ Z, f4 Z ∂μ = ∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (C Z i)) ∂μ :=
    integral_finsetSum _ fun i _ => iC i
  have a8 : ∫ Z, f2 Z ∂μ = ν * ∑ i, ∑ c, ∫ Z, fderiv ℝ H Z (velBasis i c) *
      fderiv ℝ ψt Z (velBasis i c) ∂μ := by
    simp only [hf2d]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _
      fun c _ => iP i c]
    simp only [integral_finsetSum _ fun c _ => iP _ c]
  rw [a1, a2, a3, a4, a5, a6, a7, a8, L1]
  ring



/-- The time clamp onto `[0, T]`. -/
noncomputable def tclamp (T s : ℝ) : ℝ := max 0 (min s T)

theorem continuous_tclamp (T : ℝ) : Continuous (tclamp T) := by
  unfold tclamp; fun_prop

theorem tclamp_mem {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : tclamp T s ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

theorem tclamp_eq {T s : ℝ} (hs : s ∈ Icc 0 T) : tclamp T s = s := by
  unfold tclamp; rw [min_eq_left hs.2, max_eq_right hs.1]

theorem ellFun_congr_ae {A A' : ℝ → (Fin k → Phase1) → (Fin k → Phase1)}
    {B B' : ℝ → (Fin k → Phase1) → ℝ} {r : ℝ} {ψt : (Fin k → Phase1) → ℝ}
    (hA : ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)), A r Z = A' r Z)
    (hB : ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)), B r Z = B' r Z) :
    ellFun volume A B r ψt = ellFun volume A' B' r ψt := by
  unfold ellFun
  refine integral_congr_ae ?_
  filter_upwards [hA, hB] with Z h1 h2
  rw [h1, h2]



theorem continuous_retField (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a)
    (hE : Continuous (uncurry E)) :
    Continuous fun p : ℝ × (Fin k → Phase1) => retField ψ ζ a N E p.1 p.2 := by
  have hK := continuous_kLoc hψ hζ ha
  refine continuous_pi fun i => ?_
  unfold retField
  have h1 : Continuous fun p : ℝ × (Fin k → Phase1) => (p.2 i).2 :=
    continuous_snd.comp ((continuous_apply i).comp continuous_snd)
  have h2 : Continuous fun p : ℝ × (Fin k → Phase1) => E p.1 (p.2 i).1 :=
    hE.comp (continuous_fst.prodMk (continuous_fst.comp ((continuous_apply i).comp continuous_snd)))
  have h3 : Continuous fun p : ℝ × (Fin k → Phase1) =>
      ∑ j ∈ Finset.univ.erase i, kLoc ψ ζ a ((p.2 i).1 - (p.2 j).1) :=
    continuous_finsetSum _ fun j _ => hK.comp
      ((continuous_fst.comp ((continuous_apply i).comp continuous_snd)).sub
        (continuous_fst.comp ((continuous_apply j).comp continuous_snd)))
  exact h1.prodMk (h2.add (Continuous.smul (f := fun _ => (N : ℝ)⁻¹) continuous_const h3))

/-- The non-flux part of `A`. -/
noncomputable def fluxA0 (ν : ℝ) (H : (Fin k → Phase1) → ℝ) (rf Z : Fin k → Phase1) :
    Fin k → Phase1 :=
  H Z • rf - ν • ∑ i, ∑ c, (fderiv ℝ H Z (velBasis i c)) • velBasis i c

theorem norm_fluxA_le (ν : ℝ) (H : (Fin k → Phase1) → ℝ) (rf Z : Fin k → Phase1)
    (J C : Fin k → Space) :
    ‖fluxA ν H rf Z J C‖ ≤ ‖fluxA0 ν H rf Z‖ + ∑ i, (‖J i‖ + ‖C i‖) := by
  have : fluxA ν H rf Z J C = fluxA0 ν H rf Z + ∑ i, vIn i (J i + C i) := rfl
  rw [this]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_vIn_apply]; exact norm_add_le _ _

/-- **Energy identity in flux form** (the corresponding source passage; A42): the convexity-sandwich identity
(`energy_identity_cut`) for `H = H_k` whose weak equation is the marked equation
(`retGen` plus the fluxes `J_i, C_i` and the sources `S_1, S_2, S_3`), with the flux field
`A = H·retField − ν ∑ (DH e_{ic}) e_{ic} + ∑ vIn i (J_i + C_i)` and `B = S₁ + S₂ + S₃`.
The fluxes are only required to be jointly measurable and a.e. bounded by a continuous
majorant `M`; `H, DH` need only be continuous on `[0,T] × X` (they are clamped in time). -/
theorem energy_identity_flux {T ν : ℝ} (hT : 0 < T)
    {H : ℝ → (Fin k → Phase1) → ℝ}
    (hHc : ContinuousOn (uncurry H) (Icc 0 T ×ˢ univ))
    (hHd : ContinuousOn (fun p : ℝ × (Fin k → Phase1) => fderiv ℝ (H p.1) p.2) (Icc 0 T ×ˢ univ))
    (hH2 : ∀ s ∈ Icc 0 T, ContDiff ℝ 2 (H s))
    (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a) (hE : Continuous (uncurry E))
    {Jf Cf : ℝ → (Fin k → Phase1) → Fin k → Space} {S1 S2 S3 : ℝ → (Fin k → Phase1) → ℝ}
    (hJm : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Jf p.1 p.2 i)
    (hCm : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Cf p.1 p.2 i)
    (hS1 : Measurable fun p : ℝ × (Fin k → Phase1) => S1 p.1 p.2)
    (hS2 : Measurable fun p : ℝ × (Fin k → Phase1) => S2 p.1 p.2)
    (hS3 : Measurable fun p : ℝ × (Fin k → Phase1) => S3 p.1 p.2)
    {M : ℝ → (Fin k → Phase1) → ℝ} (hMc : ContinuousOn (uncurry M) (Icc 0 T ×ˢ univ))
    (hbd : ∀ r ∈ Icc 0 T, ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
      (∀ i, ‖Jf r Z i‖ ≤ M r Z ∧ ‖Cf r Z i‖ ≤ M r Z) ∧ |S1 r Z| ≤ M r Z ∧ |S2 r Z| ≤ M r Z ∧
        |S3 r Z| ≤ M r Z)
    {e χ : (Fin k → Phase1) → ℝ}
    (he : ContDiff ℝ 2 e) (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hχ0 : ∀ z, 0 ≤ χ z) {Θ : ℝ → ℝ} (hΘ : ContDiff ℝ 3 Θ)
    (hΘc : ∀ a b, Θ a + deriv Θ a * (b - a) ≤ Θ b)
    (hweak : ∀ ψt : (Fin k → Phase1) → ℝ, ContDiff ℝ 2 ψt → HasCompactSupport ψt →
      ∀ t ∈ Icc 0 T, ∫ Z, ψt Z * H t Z = (∫ Z, ψt Z * H 0 Z) +
        ∫ s in Icc 0 t, ((∫ Z, retGen T ν (fun _ => ψt) ψ ζ a N E s Z * H s Z) +
          (∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (Jf s Z i))) +
          (∑ i, ∫ Z, fderiv ℝ ψt Z (vIn i (Cf s Z i))) +
          (∫ Z, ψt Z * S1 s Z) + (∫ Z, ψt Z * S2 s Z) + ∫ Z, ψt Z * S3 s Z)) :
    ∀ t ∈ Icc 0 T, (∫ z, χ z * Θ (e z * H t z)) - ∫ z, χ z * Θ (e z * H 0 z) =
      ∫ r in Ioc 0 t, ellFun volume
        (fun r Z => fluxA ν (H r) (retField ψ ζ a N E r Z) Z (Jf r Z) (Cf r Z))
        (fun r Z => S1 r Z + S2 r Z + S3 r Z) r
        (fun z => e z * deriv Θ (e z * H r z) * χ z) := by
  have := isAddHaar_volume_markCarrier k
  have hT0 : 0 ≤ T := hT.le
  set cl : ℝ → ℝ := tclamp T with hcl
  have hclc : Continuous cl := continuous_tclamp T
  have hclm : ∀ s, cl s ∈ Icc 0 T := tclamp_mem hT0
  have hcm : Continuous fun p : ℝ × (Fin k → Phase1) => (cl p.1, p.2) :=
    (hclc.comp continuous_fst).prodMk continuous_snd
  have hcmem : ∀ p : ℝ × (Fin k → Phase1), (cl p.1, p.2) ∈ Icc 0 T ×ˢ (univ : Set (Fin k → Phase1)) :=
    fun p => ⟨hclm p.1, mem_univ _⟩
  have hHcl : Continuous fun p : ℝ × (Fin k → Phase1) => H (cl p.1) p.2 :=
    hHc.comp_continuous hcm hcmem
  have hHdcl : Continuous fun p : ℝ × (Fin k → Phase1) => fderiv ℝ (H (cl p.1)) p.2 :=
    hHd.comp_continuous hcm hcmem
  have hMcl : Continuous fun p : ℝ × (Fin k → Phase1) => M (cl p.1) p.2 :=
    hMc.comp_continuous hcm hcmem
  have hrfc := continuous_retField (k := k) (N := N) hψ hζ ha hE
  have hrfcl : Continuous fun p : ℝ × (Fin k → Phase1) => retField ψ ζ a N E (cl p.1) p.2 :=
    hrfc.comp hcm
  have hmeasc : Measurable fun p : ℝ × (Fin k → Phase1) => (cl p.1, p.2) := hcm.measurable
  set A1 : ℝ → (Fin k → Phase1) → (Fin k → Phase1) := fun r Z =>
    fluxA ν (H (cl r)) (retField ψ ζ a N E (cl r) Z) Z (Jf (cl r) Z) (Cf (cl r) Z) with hA1
  set B1 : ℝ → (Fin k → Phase1) → ℝ := fun r Z => S1 (cl r) Z + S2 (cl r) Z + S3 (cl r) Z
    with hB1
  set Mt : ℝ → (Fin k → Phase1) → ℝ := fun r Z =>
    ‖fluxA0 ν (H (cl r)) (retField ψ ζ a N E (cl r) Z) Z‖ + 2 * k * |M (cl r) Z| +
      3 * |M (cl r) Z| with hMt
  have hnf : Continuous fun p : ℝ × (Fin k → Phase1) =>
      fluxA0 ν (H (cl p.1)) (retField ψ ζ a N E (cl p.1) p.2) p.2 := by
    simp only [fluxA0]
    have h2 : Continuous fun p : ℝ × (Fin k → Phase1) =>
        ∑ i, ∑ c, (fderiv ℝ (H (cl p.1)) p.2 (velBasis i c)) • velBasis i c :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun c _ =>
        Continuous.smul (f := fun p : ℝ × (Fin k → Phase1) =>
          fderiv ℝ (H (cl p.1)) p.2 (velBasis i c)) (hHdcl.clm_apply continuous_const)
          continuous_const
    have h3 : Continuous fun p : ℝ × (Fin k → Phase1) =>
        H (cl p.1) p.2 • retField ψ ζ a N E (cl p.1) p.2 :=
      Continuous.smul (f := fun p : ℝ × (Fin k → Phase1) => H (cl p.1) p.2) hHcl hrfcl
    exact h3.sub (Continuous.smul (f := fun _ => ν) continuous_const h2)
  have hMtc : Continuous fun p : ℝ × (Fin k → Phase1) => Mt p.1 p.2 := by
    simp only [hMt]
    exact ((hnf.norm).add (continuous_const.mul hMcl.abs)).add (continuous_const.mul hMcl.abs)
  have hMt0 : ∀ r Z, 0 ≤ Mt r Z := fun r Z => by
    simp only [hMt]; positivity
  set Ab : ℝ → (Fin k → Phase1) → (Fin k → Phase1) := fun r Z =>
    if ‖A1 r Z‖ ≤ Mt r Z then A1 r Z else 0 with hAb
  set Bb : ℝ → (Fin k → Phase1) → ℝ := fun r Z => if |B1 r Z| ≤ Mt r Z then B1 r Z else 0
    with hBb
  have hA1m : Measurable fun p : ℝ × (Fin k → Phase1) => A1 p.1 p.2 := by
    have : (fun p : ℝ × (Fin k → Phase1) => A1 p.1 p.2) = fun p =>
        fluxA0 ν (H (cl p.1)) (retField ψ ζ a N E (cl p.1) p.2) p.2 +
          ∑ i, vIn i (Jf (cl p.1) p.2 i + Cf (cl p.1) p.2 i) := rfl
    rw [this]
    refine hnf.measurable.add (Finset.measurable_sum _ fun i _ =>
      (vIn i).continuous.measurable.comp ?_)
    exact ((hJm i).comp hmeasc).add ((hCm i).comp hmeasc)
  have hB1m : Measurable fun p : ℝ × (Fin k → Phase1) => B1 p.1 p.2 :=
    (((hS1.comp hmeasc).add (hS2.comp hmeasc)).add (hS3.comp hmeasc))
  have hAbm : Measurable fun p : ℝ × (Fin k → Phase1) => Ab p.1 p.2 := by
    refine Measurable.ite (measurableSet_le hA1m.norm hMtc.measurable) hA1m measurable_const
  have hBbm : Measurable fun p : ℝ × (Fin k → Phase1) => Bb p.1 p.2 := by
    refine Measurable.ite (measurableSet_le hB1m.abs hMtc.measurable) hB1m measurable_const
  -- bound on `tsupport χ`
  obtain ⟨Cc, hCc⟩ := (isCompact_Icc.prod hχc : IsCompact (Icc 0 T ×ˢ tsupport χ)).exists_bound_of_continuousOn
    hMtc.continuousOn
  have hAbb : ∀ r ∈ Icc 0 T, ∀ z ∈ tsupport χ, ‖Ab r z‖ ≤ Cc := by
    intro r hr z hz
    have h1 := hCc (r, z) ⟨hr, hz⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (hMt0 _ _)] at h1
    by_cases h : ‖A1 r z‖ ≤ Mt r z
    · simp only [hAb, if_pos h]; exact h.trans h1
    · simp only [hAb, if_neg h, norm_zero]; exact (hMt0 r z).trans h1
  have hBbb : ∀ r ∈ Icc 0 T, ∀ z ∈ tsupport χ, |Bb r z| ≤ Cc := by
    intro r hr z hz
    have h1 := hCc (r, z) ⟨hr, hz⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (hMt0 _ _)] at h1
    by_cases h : |B1 r z| ≤ Mt r z
    · simp only [hBb, if_pos h]; exact h.trans h1
    · simp only [hBb, if_neg h, abs_zero]; exact (hMt0 r z).trans h1
  -- a.e. agreement with the untruncated fields at `r ∈ [0, T]`
  have hag : ∀ r ∈ Icc 0 T, ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
      Ab r Z = fluxA ν (H r) (retField ψ ζ a N E r Z) Z (Jf r Z) (Cf r Z) ∧
      Bb r Z = S1 r Z + S2 r Z + S3 r Z := by
    intro r hr
    filter_upwards [hbd r hr] with Z hZ
    have hcr : cl r = r := tclamp_eq hr
    have hM1 : ∀ i, ‖Jf r Z i‖ + ‖Cf r Z i‖ ≤ 2 * |M r Z| := fun i => by
      have := hZ.1 i; have := le_abs_self (M r Z); linarith [this]
    have hA : ‖A1 r Z‖ ≤ Mt r Z := by
      simp only [hA1, hMt, hcr]
      refine (norm_fluxA_le _ _ _ _ _ _).trans ?_
      have hs : ∑ i, (‖Jf r Z i‖ + ‖Cf r Z i‖) ≤ ∑ _i : Fin k, 2 * |M r Z| :=
        Finset.sum_le_sum fun i _ => hM1 i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      have : 0 ≤ |M r Z| := abs_nonneg _
      nlinarith
    have hB : |B1 r Z| ≤ Mt r Z := by
      simp only [hB1, hMt, hcr]
      have h1 := hZ.2.1; have h2 := hZ.2.2.1; have h3 := hZ.2.2.2
      have hMa := le_abs_self (M r Z)
      have hN0 : 0 ≤ ‖fluxA0 ν (H r) (retField ψ ζ a N E r Z) Z‖ := norm_nonneg _
      have hk0 : 0 ≤ (k : ℝ) * |M r Z| := by positivity
      have := abs_add_three (S1 r Z) (S2 r Z) (S3 r Z)
      nlinarith
    refine ⟨?_, ?_⟩
    · refine (if_pos hA).trans ?_
      simp only [hA1, hcr]
    · refine (if_pos hB).trans ?_
      simp only [hB1, hcr]
  have hell : ∀ r ∈ Icc 0 T, ∀ ψt : (Fin k → Phase1) → ℝ,
      ellFun volume Ab Bb r ψt = ellFun volume
        (fun r Z => fluxA ν (H r) (retField ψ ζ a N E r Z) Z (Jf r Z) (Cf r Z))
        (fun r Z => S1 r Z + S2 r Z + S3 r Z) r ψt := fun r hr ψt =>
    ellFun_congr_ae ((hag r hr).mono fun Z h => h.1) ((hag r hr).mono fun Z h => h.2)
  have h0 : cl 0 = 0 := tclamp_eq ⟨le_rfl, hT0⟩
  have key := energy_identity_cut (μ := (volume : Measure (Fin k → Phase1))) (A := Ab) (B := Bb)
    (C := Cc) (H := fun s => H (cl s)) hT0 he hχ hχc hχ0 hΘ hΘc hHcl hHdcl
    (fun s => hH2 _ (hclm s)) hAbm hBbm hAbb hBbb ?_
  · intro t ht
    have hk := key t ht
    have hcrt : cl t = t := tclamp_eq ht
    simp only [hcrt, h0] at hk
    rw [hk]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have hrT : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans ht.2⟩
    have hcrr : cl r = r := tclamp_eq hrT
    simp only [hcrr]
    exact hell r hrT _
  · intro ψt hψt hψs t ht
    have hcrt : cl t = t := tclamp_eq ht
    simp only [hcrt, h0]
    rw [hweak ψt hψt hψs t ht]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
    rw [hell r hrT]
    obtain ⟨c, hc⟩ := (isCompact_Icc.prod hψs : IsCompact (Icc 0 T ×ˢ tsupport ψt)).exists_bound_of_continuousOn
      (hMc.mono (fun p hp => ⟨hp.1, mem_univ _⟩))
    refine (bracket_eq_ell hT hrT hψt hψs ((hH2 r hrT).of_le (by norm_num))
      (hrfc.comp (continuous_const.prodMk continuous_id))
      (J := Jf r) (C := Cf r) (S1 := S1 r) (S2 := S2 r) (S3 := S3 r)
      (fun i => (hJm i).comp measurable_prodMk_left) (fun i => (hCm i).comp measurable_prodMk_left)
      (hS1.comp measurable_prodMk_left) (hS2.comp measurable_prodMk_left)
      (hS3.comp measurable_prodMk_left) (c := c) ?_)
    filter_upwards [hbd r hrT] with Z hZ hZK
    have hcZ := hc (r, Z) ⟨hrT, hZK⟩
    rw [Real.norm_eq_abs] at hcZ
    have hMa := le_abs_self (M r Z)
    refine ⟨fun i => ⟨(hZ.1 i).1.trans (hMa.trans hcZ), (hZ.1 i).2.trans (hMa.trans hcZ)⟩, ?_, ?_, ?_⟩
    · exact hZ.2.1.trans (hMa.trans hcZ)
    · exact hZ.2.2.1.trans (hMa.trans hcZ)
    · exact hZ.2.2.2.trans (hMa.trans hcZ)

end Flux

end TerminalFieldCoulomb.Hierarchy
