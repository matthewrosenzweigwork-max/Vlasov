module

public import KineticRiesz.Impl.LaneD.PairLogInverse
public import KineticRiesz.Impl.LaneD.PairLogGibbs
public import KineticRiesz.LaneG.FailureProb

/-!
# th:failure (i), I1-log (Fi5 = G1-G6): the export

Author: worker-D. Reviewer: worker-B. Route: PRD-55 Fi5 addendum (Workers/D/FI5_PRD55_ADDENDUM.txt),
accepted with notes R1-R5 (Workers/B/REVIEW_PRD55_Fi5.md).

* `phiN`: the canonical central phase `pairCentral 0 lam N q 0`; `map_psi_eq`: for every `Ψ` with the a.e.
  spec, the law of `Ψ q 0` is the law of `phiN` (L1 uniqueness, `spec_eq`).
* `core_fixed` (G4, one `N`): `phiN` is continuous on `Q₀` with inverse Lipschitz constant `A e^{BN}` (G3),
  so `exists_map_le_const` and `exists_density_le` give a density `ρ ≤ C₁ c (A e^{BN} + R)^n`, vanishing
  off the box `|x| ≤ C_X e^{-pmin² N/lam}`, `|v| ≤ √κ₁ (|b| + |U|)`.
* `const_le`: `C₁ c (A e^{BN} + R)^n ≤ e^{(nB+1)N}` eventually.
* `i1log_core`: I1-log with `pairParamLaw`; upper bound from `core_fixed` + `const_le`, lower bound from
  `gibbs` (G5) with `-log vol(box) ≥ (d pmin²/(2 lam)) N` eventually; `c, C` chosen before `N`.
* `i1log`: the I1-log text (statement byte-identical to Workers/G/probes/SplitIfaces3.lean 27b4efaa,
  checked by Workers/D/tools/check_I1log_bytes.py).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.PairI1Log

open MeasureTheory Set Filter Metric Topology KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneD.PairDensity
open KineticRiesz.Impl.LaneD.PairInverse KineticRiesz.Impl.LaneD.PairMeas
open KineticRiesz.Impl.LaneD.PairI1M0 KineticRiesz.Impl.LaneD.PairLogScale
open KineticRiesz.Impl.LaneD.PairLogInverse KineticRiesz.Impl.LaneD.PairLogGibbs
open scoped ENNReal

variable {d : ℕ} {lam : ℝ}

/-- The canonical central phase at `(lam, N)`, `s = 0` (member `0`). -/
@[expose] def phiN (d : ℕ) (lam : ℝ) (N : ℕ) (q : ℝ × Pos d × Pos d × ℝ) : Phase d :=
  pairCentral 0 lam N q 0

theorem phiN_qParam (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N) {k : PairParam d}
    (hk : IsPairParamDomain 0 k) : ∃ w, IsPairOrbit 0 lam N k w ∧ phiN d lam N (qParam 0 k) = w 0 0 := by
  obtain ⟨w, hw, hcw⟩ := pairCentral_qParam0 hlam hN hk
  exact ⟨w, hw, by simp only [phiN, hcw]⟩

theorem continuousOn_phiN (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N) {Kp Ku : Set ℝ} (hKp : IsCompact Kp)
    (hKp0 : Kp ⊆ Ioi 0) (hKu : IsCompact Ku) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (phiN d lam N) (qParam 0 '' kSet d Kp Ku a b) := by
  obtain ⟨Lf, hLf⟩ := central_fwd_lip0 (d := d) (lam := lam) (N := N) hlam (by omega) hKp hKp0 hKu
    (b := b) ha
  refine continuousOn_of_qParam0 hKp hKp0 hKu ha (L := Lf) fun k hk k' hk' => ?_
  obtain ⟨w, hw, hcw⟩ := phiN_qParam hlam hN (domain0 hKp0 ha hk)
  obtain ⟨w', hw', hcw'⟩ := phiN_qParam hlam hN (domain0 hKp0 ha hk')
  rw [hcw, hcw']
  exact hLf k hk k' hk' w w' hw hw'

/-- For every `Ψ` with the a.e. spec, the law of `Ψ q 0` is the law of `phiN`. -/
theorem map_psi_eq (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N) {Kp Ku : Set ℝ} (hKp0 : Kp ⊆ Ioi 0)
    {a b : ℝ} (ha : 0 < a) {μ : Measure (ℝ × Pos d × Pos d × ℝ)}
    (hμQ : ∀ᵐ q ∂μ, q ∈ qParam 0 '' kSet d Kp Ku a b) (Ψ : ℝ × Pos d × Pos d × ℝ → Config d 2)
    (hΨ : ∀ᵐ q ∂μ, ∃ k : PairParam d, IsPairParamDomain 0 k ∧ k.1 = q.1 ∧ pairNMinus 0 k = q.2.1 ∧
      pairNPlus 0 k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧ ∃ w, IsPairOrbit 0 lam N k w ∧ w 0 = Ψ q) :
    μ.map (fun q => Ψ q 0) = μ.map (phiN d lam N) := by
  refine Measure.map_congr ?_
  filter_upwards [hμQ, hΨ] with q hq hspec
  obtain ⟨k, hk, rfl⟩ := hq
  obtain ⟨w, hw, hcw⟩ := pairCentral_qParam0 hlam hN (domain0 hKp0 ha hk)
  have h := PairUnique.spec_eq le_rfl hspec
    ⟨k, domain0 hKp0 ha hk, rfl, rfl, rfl, rfl, w, hw, hcw.symm⟩
  simp only [phiN, h]

/-- The central phase lies in the position-velocity box. -/
theorem phiN_mem (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N) {Kp Ku : Set ℝ} (hKp0 : Kp ⊆ Ioi 0)
    {a b pmin pmax U : ℝ} (ha : 0 < a) (hKpI : Kp ⊆ Icc pmin pmax) (hpmin : 0 < pmin)
    (hKuU : ∀ u ∈ Ku, |u| ≤ U) {q : ℝ × Pos d × Pos d × ℝ}
    (hq : q ∈ qParam 0 '' kSet d Kp Ku a b) :
    phiN d lam N q ∈ closedBall (0 : Pos d) ((1 + |U| * |b| + U ^ 2) *
        Real.exp (-(pmin ^ 2 * N / lam))) ×ˢ
      closedBall (0 : Pos d) (Real.sqrt (pairKappa 0 lam 1) * (|b| + |U|)) := by
  obtain ⟨k, hk, rfl⟩ := hq
  have hN0 : 0 < N := by omega
  have hkd := domain0 hKp0 ha hk
  obtain ⟨hpK, he, -, -, hu, -⟩ := mem_kSet.1 hk
  have hp := hKpI hpK
  obtain ⟨w, hw, hcw⟩ := phiN_qParam hlam hN hkd
  rw [hcw, mem_prod, mem_closedBall_zero_iff, mem_closedBall_zero_iff]
  have hU := (hKuU _ hu).trans (le_abs_self U)
  have hU0 : 0 ≤ |U| := abs_nonneg U
  have he0 : 0 ≤ k.2.1 := ha.le.trans he.1
  have heb : k.2.1 ≤ |b| := he.2.trans (le_abs_self b)
  have hr : 0 < pairR0 0 lam N k.1 k.2.1 :=
    pairR0_pos (s := 0) hlam hN0 hkd.1 (fun h => (lt_irrefl _ h).elim) le_rfl
  constructor
  · have h1 := norm_y0_le hlam hN0 hkd hw
    have hCX : 1 + |k.2.2.2.2| * k.2.1 + k.2.2.2.2 ^ 2 ≤ 1 + |U| * |b| + U ^ 2 := by
      have h1 : |k.2.2.2.2| * k.2.1 ≤ |U| * |b| := mul_le_mul hU heb he0 hU0
      have h2 : k.2.2.2.2 ^ 2 ≤ U ^ 2 := by
        rw [← sq_abs k.2.2.2.2, ← sq_abs U]
        exact pow_le_pow_left₀ (abs_nonneg _) hU 2
      linarith
    have hr_le : pairR0 0 lam N k.1 k.2.1 ≤ Real.exp (-(pmin ^ 2 * N / lam)) := by
      rw [pairR0_zero, neg_div, exponent_eq hlam hN0, Real.exp_le_exp, neg_le_neg_iff]
      have hN' : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have : pmin ^ 2 ≤ k.1 ^ 2 := pow_le_pow_left₀ hpmin.le hp.1 2
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this hN') hlam.le
    have hCX0 : 0 ≤ 1 + |k.2.2.2.2| * k.2.1 + k.2.2.2.2 ^ 2 := by positivity
    calc ‖(w 0 0).1‖ ≤ pairR0 0 lam N k.1 k.2.1 * (1 + |k.2.2.2.2| * k.2.1 + k.2.2.2.2 ^ 2) := h1
      _ ≤ Real.exp (-(pmin ^ 2 * N / lam)) * (1 + |U| * |b| + U ^ 2) :=
          mul_le_mul hr_le hCX hCX0 (Real.exp_pos _).le
      _ = _ := mul_comm _ _
  · have h1 := norm_v0_le hlam hN0 hkd hw
    have hκ := Real.sqrt_le_sqrt (pairKappa_le_one hlam hN)
    calc ‖(w 0 0).2‖ ≤ Real.sqrt (pairKappa 0 lam N) * (k.2.1 + |k.2.2.2.2|) := h1
      _ ≤ Real.sqrt (pairKappa 0 lam 1) * (|b| + |U|) :=
          mul_le_mul hκ (by linarith) (by positivity) (Real.sqrt_nonneg _)

/-- **G4** at one `N`. -/
theorem core_fixed (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N) {Kp Ku : Set ℝ} (hKp : IsCompact Kp)
    (hKp0 : Kp ⊆ Ioi 0) (hKu : IsCompact Ku) {a b pmin pmax U : ℝ} (ha : 0 < a) (hpmin : 0 < pmin)
    (hKpI : Kp ⊆ Icc pmin pmax) (hKuU : ∀ u ∈ Ku, |u| ≤ U) {μ : Measure (ℝ × Pos d × Pos d × ℝ)}
    (hμQ : ∀ᵐ q ∂μ, q ∈ qParam 0 '' kSet d Kp Ku a b) {C₁ : ℝ≥0∞} (hC₁ : C₁ ≠ ⊤)
    (hμle : μ ≤ C₁ • ((volume : Measure (ℝ × Pos d × Pos d × ℝ)).restrict (wSet d)).map nrmX)
    {A B : ℝ} (hAB : ∀ k ∈ kSet d Kp Ku a b, ∀ k' ∈ kSet d Kp Ku a b, ∀ w w' : ℝ → Config d 2,
      IsPairOrbit 0 lam N k w → IsPairOrbit 0 lam N k' w' →
      dist (qParam 0 k) (qParam 0 k') ≤ A * Real.exp (B * N) * dist (w 0 0) (w' 0 0))
    {R : ℝ} (hR : ∀ q ∈ qParam 0 '' kSet d Kp Ku a b, ‖q‖ ≤ R) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hcmap : ∀ (μ : Measure (ℝ × Pos d × Pos d × ℝ)) (Φ : ℝ × Pos d × Pos d × ℝ → Phase d)
      (Q : Set (ℝ × Pos d × Pos d × ℝ)) (L R : ℝ) (C : ℝ≥0∞), IsCompact Q → ContinuousOn Φ Q →
      (∀ q ∈ Q, ∀ q' ∈ Q, dist q q' ≤ L * dist (Φ q) (Φ q')) → (∀ q ∈ Q, ‖q‖ ≤ R) →
      (∀ᵐ q ∂μ, q ∈ Q) →
      μ ≤ C • ((volume : Measure (ℝ × Pos d × Pos d × ℝ)).restrict (wSet d)).map nrmX →
      μ.map Φ ≤ (C * (c * ((Real.toNNReal (|L| + |R|) : NNReal) : ℝ≥0∞) ^
        Module.finrank ℝ (ℝ × Pos d × Pos d × ℝ))) • (volume : Measure (Phase d))) :
    ∃ ρ : Phase d → ℝ≥0∞, Measurable ρ ∧
      μ.map (phiN d lam N) = (volume : Measure (Phase d)).withDensity ρ ∧
      (∀ z, ρ z ≤ C₁ * (c * ((Real.toNNReal (|A * Real.exp (B * N)| + |R|) : NNReal) : ℝ≥0∞) ^
        Module.finrank ℝ (ℝ × Pos d × Pos d × ℝ))) ∧
      (∀ z, z ∉ closedBall (0 : Pos d) ((1 + |U| * |b| + U ^ 2) * Real.exp (-(pmin ^ 2 * N / lam))) ×ˢ
        closedBall (0 : Pos d) (Real.sqrt (pairKappa 0 lam 1) * (|b| + |U|)) → ρ z = 0) := by
  have hQ : IsCompact (qParam 0 '' kSet d Kp Ku a b) :=
    (isCompact_kSet hKp hKu a b).image_of_continuousOn (continuousOn_qParam0 ha)
  have hcont := continuousOn_phiN (d := d) hlam hN hKp hKp0 hKu (b := b) ha
  have hΦm : AEMeasurable (phiN d lam N) μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hμQ]
    exact hcont.aemeasurable hQ.isClosed.measurableSet
  have hL : ∀ q ∈ qParam 0 '' kSet d Kp Ku a b, ∀ q' ∈ qParam 0 '' kSet d Kp Ku a b,
      dist q q' ≤ A * Real.exp (B * N) * dist (phiN d lam N q) (phiN d lam N q') := by
    rintro _ ⟨k, hk, rfl⟩ _ ⟨k', hk', rfl⟩
    obtain ⟨w, hw, hcw⟩ := phiN_qParam hlam hN (domain0 hKp0 ha hk)
    obtain ⟨w', hw', hcw'⟩ := phiN_qParam hlam hN (domain0 hKp0 ha hk')
    rw [hcw, hcw']
    exact hAB k hk k' hk' w w' hw hw'
  have hmap := hcmap μ (phiN d lam N) _ (A * Real.exp (B * N)) R C₁ hQ hcont hL hR hμQ hμle
  have hS : MeasurableSet (closedBall (0 : Pos d) ((1 + |U| * |b| + U ^ 2) *
      Real.exp (-(pmin ^ 2 * N / lam))) ×ˢ
      closedBall (0 : Pos d) (Real.sqrt (pairKappa 0 lam 1) * (|b| + |U|))) :=
    (isClosed_closedBall.prod isClosed_closedBall).measurableSet
  have hSv : (volume : Measure (Phase d)) (closedBall (0 : Pos d) ((1 + |U| * |b| + U ^ 2) *
      Real.exp (-(pmin ^ 2 * N / lam))) ×ˢ
      closedBall (0 : Pos d) (Real.sqrt (pairKappa 0 lam 1) * (|b| + |U|))) ≠ ⊤ :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).measure_lt_top.ne
  have hνS : μ.map (phiN d lam N) (closedBall (0 : Pos d) ((1 + |U| * |b| + U ^ 2) *
      Real.exp (-(pmin ^ 2 * N / lam))) ×ˢ
      closedBall (0 : Pos d) (Real.sqrt (pairKappa 0 lam 1) * (|b| + |U|)))ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hΦm hS.compl]
    exact measure_mono_null
      (fun q hq hqQ => hq (phiN_mem hlam hN hKp0 ha hKpI hpmin hKuU hqQ)) (ae_iff.1 hμQ)
  have hCN : C₁ * (c * ((Real.toNNReal (|A * Real.exp (B * N)| + |R|) : NNReal) : ℝ≥0∞) ^
      Module.finrank ℝ (ℝ × Pos d × Pos d × ℝ)) ≠ ⊤ :=
    ENNReal.mul_ne_top hC₁ (ENNReal.mul_ne_top hc (ENNReal.pow_ne_top ENNReal.coe_ne_top))
  obtain ⟨ρ, hρm, hρC, hρS, hρeq⟩ := exists_density_le hS hSv hνS hCN hmap
  exact ⟨ρ, hρm, hρeq, hρC, hρS⟩

/-- `K₀ (A e^{BN} + R)^n ≤ e^{(nB+1)N}` eventually. -/
theorem const_le {K₀ : ℝ≥0∞} (hK₀ : K₀ ≠ ⊤) {A B R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (n : ℕ) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      K₀ * ((Real.toNNReal (|A * Real.exp (B * N)| + |R|) : NNReal) : ℝ≥0∞) ^ n ≤
        ENNReal.ofReal (Real.exp ((n * B + 1) * N)) := by
  set Y := A + |R| with hY
  have hY0 : 0 ≤ Y := by positivity
  refine ⟨⌈K₀.toReal * Y ^ n⌉₊, fun N hN => ?_⟩
  have hN' : K₀.toReal * Y ^ n ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hE : 1 ≤ Real.exp (B * N) := Real.one_le_exp (mul_nonneg hB (Nat.cast_nonneg N))
  have hX : |A * Real.exp (B * N)| + |R| ≤ Y * Real.exp (B * N) := by
    rw [abs_of_nonneg (mul_nonneg hA (Real.exp_pos _).le), hY, add_mul]
    have := mul_le_mul_of_nonneg_left hE (abs_nonneg R)
    linarith
  have hcoe : ((Real.toNNReal (|A * Real.exp (B * N)| + |R|) : NNReal) : ℝ≥0∞) =
      ENNReal.ofReal (|A * Real.exp (B * N)| + |R|) := rfl
  rw [hcoe, ← ENNReal.ofReal_toReal hK₀, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hK0 : 0 ≤ K₀.toReal := ENNReal.toReal_nonneg
  have h1 : (|A * Real.exp (B * N)| + |R|) ^ n ≤ Y ^ n * Real.exp (B * N) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hX n
  have h2 : Real.exp ((n * B + 1) * N) = Real.exp (B * N) ^ n * Real.exp N := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  have h3 : (N : ℝ) ≤ Real.exp N := by
    linarith [Real.add_one_le_exp (N : ℝ)]
  have hEn : 0 ≤ Real.exp (B * N) ^ n := by positivity
  calc K₀.toReal * (|A * Real.exp (B * N)| + |R|) ^ n
      ≤ K₀.toReal * (Y ^ n * Real.exp (B * N) ^ n) := mul_le_mul_of_nonneg_left h1 hK0
    _ = (K₀.toReal * Y ^ n) * Real.exp (B * N) ^ n := by ring
    _ ≤ Real.exp N * Real.exp (B * N) ^ n := mul_le_mul_of_nonneg_right (hN'.trans h3) hEn
    _ = _ := by rw [h2, mul_comm]

/-- `-log vol(box) ≥ (d pmin²/(2 lam)) N` eventually. -/
theorem log_vol_ge {CX K₂ pmin : ℝ} (hCX : 0 < CX) (hK₂ : 0 < K₂) (hpmin : 0 < pmin)
    (hlam : 0 < lam) (hd : 1 ≤ d) :
    ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N →
      d * pmin ^ 2 / (2 * lam) * N ≤
        -Real.log ((CX * Real.exp (-(pmin ^ 2 * N / lam))) ^ d * K₂) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : 0 < d * pmin ^ 2 / (2 * lam) := by positivity
  refine ⟨⌈(d * Real.log CX + Real.log K₂) / (d * pmin ^ 2 / (2 * lam))⌉₊, fun N hN => ?_⟩
  have hN' : (d * Real.log CX + Real.log K₂) / (d * pmin ^ 2 / (2 * lam)) ≤ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hN2 : d * Real.log CX + Real.log K₂ ≤ d * pmin ^ 2 / (2 * lam) * N := by
    rw [div_le_iff₀ hc] at hN'
    linarith
  rw [Real.log_mul (pow_pos (mul_pos hCX (Real.exp_pos _)) d).ne' hK₂.ne', Real.log_pow,
    Real.log_mul hCX.ne' (Real.exp_pos _).ne', Real.log_exp]
  have e : d * pmin ^ 2 / lam * N = 2 * (d * pmin ^ 2 / (2 * lam) * N) := by
    field_simp
  have e2 : -((d : ℝ) * (Real.log CX + -(pmin ^ 2 * N / lam)) + Real.log K₂) =
      d * pmin ^ 2 / lam * N - (d * Real.log CX + Real.log K₂) := by
    field_simp
    ring
  rw [e2, e]
  linarith

/-- **I1-log** with `pairParamLaw` (G4-G6 assembled). -/
theorem i1log_core (hd : 2 ≤ d) {π ϑ : ℝ → ℝ} {g : Pos d → ℝ} {ε : ℝ} {Kp Ku : Set ℝ}
    (hπ : Measurable π) (hϑ : Measurable ϑ) (hπ0 : ∀ x, 0 ≤ π x) (hϑ0 : ∀ x, 0 ≤ ϑ x)
    (hπ1 : ∫ x, π x = 1) (hϑ1 : ∫ x, ϑ x = 1) (hKp : IsCompact Kp) (hKp0 : Kp ⊆ Ioi 0)
    (hKu : IsCompact Ku) (hπK : ∀ x, π x ≠ 0 → x ∈ Kp) (hϑK : ∀ x, ϑ x ≠ 0 → x ∈ Ku)
    (hM : ∃ M, ∀ x, π x ≤ M ∧ ϑ x ≤ M) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hgM : ∃ M, ∀ x, g x ≤ M) (hg1 : ∫ x, g x ∂((volume : Measure (Pos d)).toSphere) = 1)
    (hε : 2 * ε < 1)
    (hcap : ∀ a b : Pos d, ‖a‖ = 1 → ‖b‖ = 1 → g a ≠ 0 → g b ≠ 0 →
      |inner ℝ a (srcS d b)| ≤ 2 * ε)
    (hlam : 0 < lam) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ Ψ : ℝ × Pos d × Pos d × ℝ → Config d 2,
      (∀ᵐ q ∂(pairParamLaw π ϑ g), ∃ k : PairParam d, IsPairParamDomain 0 k ∧ k.1 = q.1 ∧
        pairNMinus 0 k = q.2.1 ∧ pairNPlus 0 k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
        ∃ w, IsPairOrbit 0 lam N k w ∧ w 0 = Ψ q) →
      ∃ ρ : Phase d → ℝ≥0∞, Measurable ρ ∧
        (pairParamLaw π ϑ g).map (fun q => Ψ q 0) = (volume : Measure (Phase d)).withDensity ρ ∧
        (∀ z, ρ z ≤ ENNReal.ofReal (Real.exp (C * N))) ∧
        c * N ≤ ∫ z, Real.log (ρ z).toReal ∂((volume : Measure (Phase d)).withDensity ρ) := by
  obtain ⟨M, hMb⟩ := hM
  obtain ⟨Mg, hMg⟩ := hgM
  obtain ⟨a, b, ha, hab⟩ := PairCompact.exists_Icc_zero hε
  obtain ⟨pmin, pmax, U, hpmin, hKpI, hKuU⟩ := exists_box hKp hKp0 hKu
  have hae := ae_mem_Q0 (d := d) hπ hϑ hKp0 hπK hϑK hg hε hcap hab
  have hP : IsProbabilityMeasure (pairParamLaw π ϑ g) :=
    isProbabilityMeasure_pairParamLaw π ϑ g hπ0 hπ1 hϑ0 hϑ1 hg0 hg1
  have hle := pairParamLaw_le (π := π) (ϑ := ϑ) (g := g) (fun x => (hMb x).1) (fun x => (hMb x).2)
    hMg
  have hC₁ : ENNReal.ofReal M * ((ENNReal.ofReal Mg * Module.finrank ℝ (Pos d)) *
      ((ENNReal.ofReal Mg * Module.finrank ℝ (Pos d)) * ENNReal.ofReal M)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _))
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _))
        ENNReal.ofReal_ne_top))
  obtain ⟨A, B, hA, hB, hAB⟩ := central_inverse_log (d := d) hlam hKp hKp0 hKu (b := b) ha
  obtain ⟨R, hR⟩ := ((isCompact_kSet hKp hKu a b).image_of_continuousOn
    (continuousOn_qParam0 (d := d) ha)).isBounded.exists_norm_le
  obtain ⟨c, hc, hcmap⟩ := exists_map_le_const d
  obtain ⟨N₁, hN₁⟩ := const_le (ENNReal.mul_ne_top hC₁ hc) hA hB
    (Module.finrank ℝ (ℝ × Pos d × Pos d × ℝ))
  have hCX : 0 < 1 + |U| * |b| + U ^ 2 := by positivity
  have hK₂ : 0 < (Real.sqrt (pairKappa 0 lam 1) * (|b| + |U|)) ^ d *
      ((volume : Measure (Pos d)) (ball 0 1)).toReal ^ 2 + 1 := by positivity
  obtain ⟨N₂, hN₂⟩ := log_vol_ge (lam := lam) (d := d) hCX hK₂ hpmin hlam (by omega)
  have hQ : IsCompact (qParam 0 '' kSet d Kp Ku a b) :=
    (isCompact_kSet hKp hKu a b).image_of_continuousOn (continuousOn_qParam0 ha)
  refine ⟨d * pmin ^ 2 / (2 * lam), Module.finrank ℝ (ℝ × Pos d × Pos d × ℝ) * B + 1,
    by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
       positivity, by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max 1 (max N₁ N₂), fun N hN Ψ hΨ => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_left hN
  have hNN₁ : N₁ ≤ N := (le_max_left _ _).trans (le_of_max_le_right hN)
  have hNN₂ : N₂ ≤ N := (le_max_right _ _).trans (le_of_max_le_right hN)
  obtain ⟨ρ, hρm, hρeq, hρC, hρS⟩ := core_fixed hlam hN1 hKp hKp0 hKu ha hpmin hKpI hKuU hae hC₁
    hle (hAB N hN1) hR hc hcmap
  have hρE : ∀ z, ρ z ≤ ENNReal.ofReal
      (Real.exp ((Module.finrank ℝ (ℝ × Pos d × Pos d × ℝ) * B + 1) * N)) := fun z =>
    (hρC z).trans (by rw [← mul_assoc]; exact hN₁ N hNN₁)
  refine ⟨ρ, hρm, (map_psi_eq hlam hN1 hKp0 ha hae Ψ hΨ).trans hρeq, hρE, ?_⟩
  have hΦm : AEMeasurable (phiN d lam N) (pairParamLaw π ϑ g) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    exact (continuousOn_phiN hlam hN1 hKp hKp0 hKu ha).aemeasurable hQ.isClosed.measurableSet
  have hmass : (volume : Measure (Phase d)).withDensity ρ univ = 1 := by
    rw [← hρeq, Measure.map_apply_of_aemeasurable hΦm MeasurableSet.univ, preimage_univ,
      measure_univ]
  have hε0 : 0 ≤ (1 + |U| * |b| + U ^ 2) * Real.exp (-(pmin ^ 2 * N / lam)) :=
    mul_nonneg hCX.le (Real.exp_pos _).le
  have hRv : 0 ≤ Real.sqrt (pairKappa 0 lam 1) * (|b| + |U|) := by positivity
  have hV : 0 < ((1 + |U| * |b| + U ^ 2) * Real.exp (-(pmin ^ 2 * N / lam))) ^ d *
      ((Real.sqrt (pairKappa 0 lam 1) * (|b| + |U|)) ^ d *
        ((volume : Measure (Pos d)) (ball 0 1)).toReal ^ 2 + 1) :=
    mul_pos (pow_pos (mul_pos hCX (Real.exp_pos _)) d) hK₂
  have hG := gibbs hρm ((isClosed_closedBall.prod isClosed_closedBall).measurableSet) hV
    (volume_box_le hε0 hRv) (Real.exp_pos _).le hρE hρS hmass
  exact (hN₂ N hNN₂).trans hG

/-- **I1-log** (statement byte-identical to the I1-log text of Workers/G/probes/SplitIfaces3.lean). -/
theorem i1log (d : ℕ) :
  2 ≤ d →
  ∀ (π ϑ : ℝ → ℝ) (g : Pos d → ℝ) (ε : ℝ) (Kp Ku : Set ℝ),
    Measurable π → Measurable ϑ → (∀ x, 0 ≤ π x) → (∀ x, 0 ≤ ϑ x) →
    (∫ x, π x = 1) → (∫ x, ϑ x = 1) → IsCompact Kp → Kp ⊆ Ioi 0 → IsCompact Ku →
    (∀ x, π x ≠ 0 → x ∈ Kp) → (∀ x, ϑ x ≠ 0 → x ∈ Ku) → (∃ M, ∀ x, π x ≤ M ∧ ϑ x ≤ M) →
    Measurable g → (∀ x, 0 ≤ g x) → (∃ M, ∀ x, g x ≤ M) →
    (∫ x, g x ∂((volume : Measure (Pos d)).toSphere)) = 1 → 0 < ε → 2 * ε < 1 →
    (∀ a b : Pos d, ‖a‖ = 1 → ‖b‖ = 1 → g a ≠ 0 → g b ≠ 0 → |inner ℝ a (srcS d b)| ≤ 2 * ε) →
    ∀ lam : ℝ, 0 < lam →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ Ψ : ℝ × Pos d × Pos d × ℝ → Config d 2,
        (∀ᵐ q ∂(((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x)).prod
            (((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                Subtype.val).prod
              ((((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                  Subtype.val).map (srcS d)).prod
                ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x))))),
          ∃ k : PairParam d, IsPairParamDomain 0 k ∧ k.1 = q.1 ∧ pairNMinus 0 k = q.2.1 ∧
            pairNPlus 0 k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧ ∃ w, IsPairOrbit 0 lam N k w ∧ w 0 = Ψ q) →
        ∃ ρ : Phase d → ℝ≥0∞, Measurable ρ ∧
          (((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x)).prod
            (((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                Subtype.val).prod
              ((((((volume : Measure (Pos d)).toSphere).withDensity fun n => ENNReal.ofReal (g n)).map
                  Subtype.val).map (srcS d)).prod
                ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (ϑ x))))).map
            (fun q => Ψ q 0) = (volume : Measure (Phase d)).withDensity ρ ∧
          (∀ z, ρ z ≤ ENNReal.ofReal (Real.exp (C * N))) ∧
          c * N ≤ ∫ z, Real.log (ρ z).toReal ∂((volume : Measure (Phase d)).withDensity ρ) := by
  intro hd π ϑ g ε Kp Ku hπ hϑ hπ0 hϑ0 hπ1 hϑ1 hKp hKp0 hKu hπK hϑK hM hg hg0 hgM hg1 _ hε hcap lam
    hlam
  exact i1log_core hd hπ hϑ hπ0 hϑ0 hπ1 hϑ1 hKp hKp0 hKu hπK hϑK hM hg hg0 hgM hg1 hε hcap hlam

end KineticRiesz.Impl.LaneD.PairI1Log
