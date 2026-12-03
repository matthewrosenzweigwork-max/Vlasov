import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqCastResidualFree
import TerminalFieldCoulomb.Hierarchy.BarrierHdatGL
import TerminalFieldCoulomb.Hierarchy.FixedChiMeas
import TerminalFieldCoulomb.Hierarchy.FixedChiInt
import TerminalFieldCoulomb.Hierarchy.ExhaustionConcrete

/-!
# `ExhaustionData` and `hI1`–`hI4` for a general marked level family with a majorised flux

`cubeExh_of_data`: for a level family `H` with `C²` slices, jointly continuous `H, DH`, sup bounds on
`H, DH`, jointly measurable fluxes `J, C` and sources `S₁, S₂, S₃` majorised a.e. by `Cm · H`, and
`(1 + ‖Z‖)^p`-weighted masses of `H` and `DH`, the weight `φ` with polynomial control (`e^φ`,
`Dφ`, `Δ_V φ`) and exhaustion cutoffs with `‖Dχₙ‖ ≤ Cχ/(n + 1)`, one obtains `ExhaustionData` for the
`L^q` identity and the four integrability statements `hI1`–`hI4`.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential

/-- Weighted mass of an a.e.-majorised quantity: `‖f‖ ≤ C · H` a.e. with `H ≥ 0` and the
`(1 + ‖Z‖)^p`-weighted mass of `H` bounded by `d` gives the same for `f` with `C d`. -/
theorem cubeExh_polyWeight_of_le_mul {X V : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup V] {μ : Measure X} {f : X → V} {H : X → ℝ}
    {p : ℕ} {C d : ℝ} (hC : 0 ≤ C) (hf : AEStronglyMeasurable f μ)
    (hH0 : ∀ Z, 0 ≤ H Z)
    (hH : Integrable (fun Z => (1 + ‖Z‖) ^ p * ‖H Z‖) μ)
    (hHd : ∫ Z, (1 + ‖Z‖) ^ p * ‖H Z‖ ∂μ ≤ d) (hle : ∀ᵐ Z ∂μ, ‖f Z‖ ≤ C * H Z) :
    Integrable (fun Z => (1 + ‖Z‖) ^ p * ‖f Z‖) μ ∧
      ∫ Z, (1 + ‖Z‖) ^ p * ‖f Z‖ ∂μ ≤ C * d := by
  have hm : AEStronglyMeasurable (fun Z => (1 + ‖Z‖) ^ p * ‖f Z‖) μ :=
    ((continuous_const.add continuous_norm).pow p).aestronglyMeasurable.mul hf.norm
  have hdom : ∀ᵐ Z ∂μ, ‖(1 + ‖Z‖) ^ p * ‖f Z‖‖ ≤ C * ((1 + ‖Z‖) ^ p * ‖H Z‖) := by
    filter_upwards [hle] with Z hZ
    have h1 : 0 ≤ (1 + ‖Z‖) ^ p := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (hH0 Z)]
    calc (1 + ‖Z‖) ^ p * ‖f Z‖ ≤ (1 + ‖Z‖) ^ p * (C * H Z) := mul_le_mul_of_nonneg_left hZ h1
      _ = _ := by ring
  have hI : Integrable (fun Z => (1 + ‖Z‖) ^ p * ‖f Z‖) μ :=
    (hH.const_mul C).mono' hm hdom
  refine ⟨hI, ?_⟩
  calc ∫ Z, (1 + ‖Z‖) ^ p * ‖f Z‖ ∂μ ≤ ∫ Z, C * ((1 + ‖Z‖) ^ p * ‖H Z‖) ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun Z => by positivity)
          (hH.const_mul C) ?_
        filter_upwards [hdom] with Z hZ
        exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hZ)
    _ = C * ∫ Z, (1 + ‖Z‖) ^ p * ‖H Z‖ ∂μ := integral_const_mul _ _
    _ ≤ C * d := mul_le_mul_of_nonneg_left hHd hC


section Main

variable {k : ℕ} {ψ : Space → ℝ} {ζ a : ℝ} {N : ℕ} {E : ℝ → Space → Space} {ν : ℝ}

set_option maxHeartbeats 1600000 in
/-- **`ExhaustionData` and `hI1`–`hI4` from the weighted data**: see the module docstring. -/
theorem cubeExh_of_data (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a)
    (hE : Continuous (uncurry E)) {ME K : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME)
    (hK : ∀ x, ‖kLoc ψ ζ a x‖ ≤ K) (hν : 0 ≤ ν) {T : ℝ} (hT : 0 ≤ T) {q : ℝ} (hq : 2 ≤ q)
    {n : ℕ} {A L M c0 c1 dH dD Cm : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hCm : 0 ≤ Cm)
    (hdH : 0 ≤ dH) (hdD : 0 ≤ dD)
    {φ : (Fin k → Phase1) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (he : ∀ Z, Real.exp (φ Z) ≤ A * (1 + ‖Z‖) ^ n)
    (hDφ : ∀ Z, ‖fderiv ℝ φ Z‖ ≤ L * (1 + ‖Z‖))
    (hΔφ : ∀ Z, |∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) Z (velBasis i c) (velBasis i c)| ≤ M)
    {H : ℝ → (Fin k → Phase1) → ℝ} (hH2 : ∀ s, ContDiff ℝ 2 (H s))
    (hHc : Continuous (uncurry H))
    (hHd : Continuous fun p : ℝ × (Fin k → Phase1) => fderiv ℝ (H p.1) p.2)
    (hH0 : ∀ r ∈ Icc 0 T, ∀ Z, 0 ≤ H r Z) (hHB : ∀ r ∈ Icc 0 T, ∀ Z, ‖H r Z‖ ≤ c0)
    (hDHB : ∀ r ∈ Icc 0 T, ∀ Z, ‖fderiv ℝ (H r) Z‖ ≤ c1)
    (hHl : ∀ r ∈ Icc 0 T, ∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2)) *
      ‖H r Z‖ₑ ≤ ENNReal.ofReal dH)
    (hDl : ∀ r ∈ Icc 0 T, ∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2)) *
      ‖fderiv ℝ (H r) Z‖ₑ ≤ ENNReal.ofReal dD)
    {Jc Cc : ℝ → (Fin k → Phase1) → Fin k → Space} {S1 S2 S3 : ℝ → (Fin k → Phase1) → ℝ}
    (hJm : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Jc p.1 p.2 i)
    (hCm' : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Cc p.1 p.2 i)
    (hS1 : Measurable fun p : ℝ × (Fin k → Phase1) => S1 p.1 p.2)
    (hS2 : Measurable fun p : ℝ × (Fin k → Phase1) => S2 p.1 p.2)
    (hS3 : Measurable fun p : ℝ × (Fin k → Phase1) => S3 p.1 p.2)
    (hbd : ∀ r ∈ Icc 0 T, ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
      (∀ i, ‖Jc r Z i‖ ≤ Cm * H r Z ∧ ‖Cc r Z i‖ ≤ Cm * H r Z) ∧ |S1 r Z| ≤ Cm * H r Z ∧
        |S2 r Z| ≤ Cm * H r Z ∧ |S3 r Z| ≤ Cm * H r Z)
    (hiu : ∀ t ∈ Icc 0 T, Integrable (fun z => (Real.exp (φ z) * H t z) ^ q)
      (volume : Measure (Fin k → Phase1)))
    {χ : ℕ → (Fin k → Phase1) → ℝ} (hχ : ∀ n, ContDiff ℝ 2 (χ n))
    (hχc : ∀ n, HasCompactSupport (χ n)) (hχ0 : ∀ n z, 0 ≤ χ n z) (hχ1 : ∀ n z, χ n z ≤ 1)
    (hχt : ∀ z, Tendsto (fun n => χ n z) atTop (𝓝 1)) {Cχ : ℝ} (hCχ : 0 ≤ Cχ)
    (hχD : ∀ (n : ℕ) Z, ‖fderiv ℝ (χ n) Z‖ ≤ Cχ / ((n : ℝ) + 1)) :
    ExhaustionData (volume : Measure (Fin k → Phase1)) T χ
      (fun t z => (Real.exp (φ z) * H t z) ^ q)
      (fun r => lqA' ν φ (H r) (retField ψ ζ a N E r) (Jc r) (Cc r)
        (fun Z => S1 r Z + S2 r Z + S3 r Z)
        (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
        (fun x => (q - 2) * x ^ q))
      (fun n r => lqBd' ν φ (H r) (χ n) (retField ψ ζ a N E r) (Jc r) (Cc r)
        (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q) (fun x => (q - 1) * x ^ q)) ∧
    (∀ r ∈ Icc 0 T, Integrable (fun x => expWt φ (H r) x ^ (q - 2) *
      ∑ i, ‖velSlot (fderiv ℝ (expWt φ (H r)) x) i‖ ^ 2) (volume : Measure (Fin k → Phase1))) ∧
    (∀ r ∈ Icc 0 T, Integrable (fun x => expWt φ (H r) x ^ q *
      (fun x => fderiv ℝ φ x (retField ψ ζ a N E r x) + ν * ∑ i, ‖velSlot (fderiv ℝ φ x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) x (velBasis i c) (velBasis i c)) x)
      (volume : Measure (Fin k → Phase1))) ∧
    (∀ r ∈ Icc 0 T, ∀ i, Integrable (fun x =>
      (q - 1) * expWt φ (H r) x ^ (q - 2) * ⟪velSlot (fderiv ℝ (expWt φ (H r)) x) i,
        Real.exp (φ x) • Jc r x i + Real.exp (φ x) • Cc r x i⟫ +
      expWt φ (H r) x ^ (q - 1) * ⟪velSlot (fderiv ℝ φ x) i,
        Real.exp (φ x) • Jc r x i + Real.exp (φ x) • Cc r x i⟫)
      (volume : Measure (Fin k → Phase1))) ∧
    (∀ r ∈ Icc 0 T, Integrable (fun x => expWt φ (H r) x ^ (q - 1) *
      (Real.exp (φ x) * S1 r x + Real.exp (φ x) * S2 r x + Real.exp (φ x) * S3 r x))
      (volume : Measure (Fin k → Phase1))) := by
  have := isAddHaar_volume_markCarrier k
  have hq0 : 0 ≤ q := by linarith
  have hME : 0 ≤ ME := (norm_nonneg _).trans (hEM 0 0)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hR : 0 ≤ 1 + ME + k * K := by positivity
  have hrfc : Continuous fun p : ℝ × (Fin k → Phase1) => retField ψ ζ a N E p.1 p.2 :=
    continuous_retField hψ hζ ha hE
  have hrfs : ∀ r, Continuous (retField ψ ζ a N E r : (Fin k → Phase1) → Fin k → Phase1) :=
    fun r => hrfc.comp (continuous_const.prodMk continuous_id)
  have hp1 : Measurable fun x : ℝ => q * x ^ (q - 1) :=
    measurable_const.mul (measurable_id.pow_const _)
  have hp2 : Measurable fun x : ℝ => q * (q - 1) * x ^ (q - 2) :=
    measurable_const.mul (measurable_id.pow_const _)
  have hpΦ : Measurable fun x : ℝ => (q - 2) * x ^ q :=
    measurable_const.mul (measurable_id.pow_const _)
  have hpG : Measurable fun x : ℝ => (q - 1) * x ^ q :=
    measurable_const.mul (measurable_id.pow_const _)
  have hp1c : Continuous fun x : ℝ => q * x ^ (q - 1) :=
    continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr (by linarith))
  have hpΦc : Continuous fun x : ℝ => (q - 2) * x ^ q :=
    continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr hq0)
  have hpGc : Continuous fun x : ℝ => (q - 1) * x ^ q :=
    continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr hq0)
  have hBm : Measurable fun p : ℝ × (Fin k → Phase1) => S1 p.1 p.2 + S2 p.1 p.2 + S3 p.1 p.2 :=
    (hS1.add hS2).add hS3
  have hAm := measurable_lqA'_joint (ν := ν) (p₁ := fun x : ℝ => q * x ^ (q - 1))
    (p₂ := fun x : ℝ => q * (q - 1) * x ^ (q - 2)) (pΦ := fun x : ℝ => (q - 2) * x ^ q)
    (Bc := fun r Z => S1 r Z + S2 r Z + S3 r Z) hφ hHc hHd hH2 hrfc hJm hCm' hBm hp1 hp2 hpΦ
  have hBdm := fun n => measurable_lqBd'_joint (ν := ν) (p₁ := fun x : ℝ => q * x ^ (q - 1))
    (pΦ := fun x : ℝ => (q - 2) * x ^ q) (pG := fun x : ℝ => (q - 1) * x ^ q) hφ (hχ n) hHc hHd
    hrfc hJm hCm' hp1 hpΦ hpG
  have hHs : ∀ r, Continuous (H r) := fun r => (hH2 r).continuous
  have hDHs : ∀ r, Continuous (fderiv ℝ (H r)) := fun r =>
    (hH2 r).continuous_fderiv (by norm_num)
  have hJs : ∀ r i, Measurable fun Z => Jc r Z i := fun r i => (hJm i).comp measurable_prodMk_left
  have hCs : ∀ r i, Measurable fun Z => Cc r Z i := fun r i => (hCm' i).comp measurable_prodMk_left
  have hHw : ∀ r ∈ Icc 0 T, Integrable (fun Z => (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖H r Z‖) ∧
      ∫ Z, (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖H r Z‖ ≤ dH := fun r hr =>
    integrable_polyWeight_of_lintegral_le (hHs r).aestronglyMeasurable hdH (hHl r hr)
  have hDw : ∀ r ∈ Icc 0 T, Integrable
      (fun Z => (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖fderiv ℝ (H r) Z‖) ∧
      ∫ Z, (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖fderiv ℝ (H r) Z‖ ≤ dD := fun r hr =>
    integrable_polyWeight_of_lintegral_le (hDHs r).aestronglyMeasurable hdD (hDl r hr)
  have hJw : ∀ r ∈ Icc 0 T, ∀ i, Integrable
      (fun Z => (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖Jc r Z i‖) ∧
      ∫ Z, (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖Jc r Z i‖ ≤ Cm * dH := fun r hr i =>
    cubeExh_polyWeight_of_le_mul hCm (hJs r i).aestronglyMeasurable (hH0 r hr) (hHw r hr).1
      (hHw r hr).2 (by filter_upwards [hbd r hr] with Z hZ; exact (hZ.1 i).1)
  have hCw : ∀ r ∈ Icc 0 T, ∀ i, Integrable
      (fun Z => (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖Cc r Z i‖) ∧
      ∫ Z, (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖Cc r Z i‖ ≤ Cm * dH := fun r hr i =>
    cubeExh_polyWeight_of_le_mul hCm (hCs r i).aestronglyMeasurable (hH0 r hr) (hHw r hr).1
      (hHw r hr).2 (by filter_upwards [hbd r hr] with Z hZ; exact (hZ.1 i).2)
  have hBw : ∀ r ∈ Icc 0 T, Integrable
      (fun Z => (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖S1 r Z + S2 r Z + S3 r Z‖) ∧
      ∫ Z, (1 + ‖Z‖) ^ (n * ⌈q⌉₊ + 2 * n + 2) * ‖S1 r Z + S2 r Z + S3 r Z‖ ≤
        (3 * Cm) * dH := fun r hr =>
    cubeExh_polyWeight_of_le_mul (by positivity)
      ((((hS1.comp measurable_prodMk_left).add (hS2.comp measurable_prodMk_left)).add
        (hS3.comp measurable_prodMk_left)).aestronglyMeasurable) (hH0 r hr) (hHw r hr).1
      (hHw r hr).2 (by
        filter_upwards [hbd r hr] with Z hZ
        obtain ⟨-, h1, h2, h3⟩ := hZ
        rw [Real.norm_eq_abs]
        refine (abs_add_three _ _ _).trans ?_
        linarith)
  have hres := lq_bounds_of_families (k := k) (T := T) (ν := ν) (q := q) hT hν hq (n := n)
    (A := A) (L := L) (R := 1 + ME + k * K) (M := M) (c0 := c0) (c1 := c1) (dH := dH)
    (dD := dD) (dJ := Cm * dH) (dC := Cm * dH) (dB := 3 * Cm * dH) hA hL hR hM
    (φ := φ) (hφ.differentiable two_ne_zero) he hDφ hΔφ
    (H := H) (rf := fun r => retField ψ ζ a N E r) (J := Jc) (C := Cc)
    (Bs := fun r Z => S1 r Z + S2 r Z + S3 r Z)
    (fun r _ => (hH2 r).of_le (by norm_num)) hH0 hHB hDHB
    (fun r _ Z => norm_retField_le hEM hK r Z) hHw hDw hJw hCw
    (fun r hr => by simpa [mul_assoc] using hBw r hr)
    (fun r _ => hAm.of_uncurry_left (x := r) |>.aestronglyMeasurable) hCχ hχD
    (fun j r _ => ((hBdm j).of_uncurry_left (x := r)).aestronglyMeasurable)
  refine ⟨⟨hχ0, hχ1, hχt, fun n => (hχ n).continuous.measurable, hiu, hAm, fun n => hBdm n,
    hres.1, hres.2.1, fun n r hr => ?_, hres.2.2⟩, ?_⟩
  · have hMc : Continuous fun Z => Cm * H r Z := continuous_const.mul (hHs r)
    exact integrable_lqBd'_of_bound hφ (hχc n) (hHs r) (hDHs r) (hrfs r) hp1c hpΦc hpGc hMc
      (by filter_upwards [hbd r hr] with Z hZ; exact fun i => hZ.1 i) (hχ n)
      ((hBdm n).of_uncurry_left (x := r)).aestronglyMeasurable
  · have hpieces : ∀ r ∈ Icc 0 T, _ := fun r hr =>
      integrable_lqRHS_pieces (k := k) (ν := ν) (q := q) hν hq (n := n) (A := A) (L := L)
        (R := 1 + ME + k * K) (M := M) (c0 := c0) (c1 := c1) hA hL hR hM hφ he hDφ hΔφ
        (H := H r) ((hH2 r).of_le (by norm_num)) (hH0 r hr) (hHB r hr) (hDHB r hr)
        (rf := retField ψ ζ a N E r) (hrfs r) (fun Z => norm_retField_le hEM hK r Z)
        (J := Jc r) (C := Cc r) (B := fun Z => S1 r Z + S2 r Z + S3 r Z)
        (fun i => ((Real.continuous_exp.comp hφ.continuous).measurable.smul (hJs r i)).aestronglyMeasurable)
        (fun i => ((Real.continuous_exp.comp hφ.continuous).measurable.smul (hCs r i)).aestronglyMeasurable)
        (((Real.continuous_exp.comp hφ.continuous).measurable.mul
          (((hS1.comp measurable_prodMk_left).add (hS2.comp measurable_prodMk_left)).add
            (hS3.comp measurable_prodMk_left))).aestronglyMeasurable)
        (hHw r hr).1 (hDw r hr).1 (fun i => (hJw r hr i).1) (fun i => (hCw r hr i).1)
        (hBw r hr).1
    refine ⟨fun r hr => (hpieces r hr).1, fun r hr => (hpieces r hr).2.1,
      fun r hr => (hpieces r hr).2.2.1, fun r hr => ?_⟩
    refine (hpieces r hr).2.2.2.congr (Eventually.of_forall fun Z => ?_)
    simp only [mul_add]

end Main

end TerminalFieldCoulomb.Cube
