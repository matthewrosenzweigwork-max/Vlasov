import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqExhaustion
import TerminalFieldCoulomb.Hierarchy.LqAbsorbGlue

/-!
# eq:barrier and eq:ordinary from the fixed-cutoff `L^q` identities (nodes `cmp_barrier`,
`lem_comparison`, `hier_smooth_regularity`; the corresponding source passage, the corresponding source passage)

Composition skeleton: the cutoff-exhaustion limit (`exhaustion_limit`) at every level turns the
fixed-cutoff identities into the integrated identities `N_k(s) = N_k(0) + ∫₀ˢ g_k`, which the
registered barrier layer (`eq_barrier_of_absorbed`, `eq_ordinary_of_absorbed`) consumes.

* `FixedChiIdentity`: the fixed-cutoff identity at one level, as a named `Prop` — an intermediate limiting identity (the RHS `ε → 0` limit at fixed `χ`). It is a hypothesis of the
  composition below and is never asserted here.
* `ExhaustionData`, `ExhaustionData.limit`: the assumptions of the exhaustion argument of `exhaustion_limit`.
* `integrated_of_fixedChi`: level-wise `hNc`, `hgi`, `hrep`.
* `barrier_of_fixedChi`, `ordinary_of_fixedChi`: eq:barrier / eq:ordinary for all levels
  `k ≤ N` (resp. `1 ≤ k ≤ N`), with `g_k(r) = ∫ a_k(r)`.
* `lqRHSDens`, `integral_lqRHSDens`, `integral_q_lqRHSDens`, `lqAbsorbedData_congr_g`: the
  pointwise bulk integrand `a = q · lqRHSDens` with `∫ a = q · lqRHS`, so that the conclusion of
  the registered `lqAbsorbedData_level` is the `hdat` input of `barrier_of_fixedChi`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

/-- **The fixed-cutoff `L^q` identity at one level** (the limit at fixed cutoff), in the
form consumed by `exhaustion_limit`: for every cutoff `χₙ` and `t ∈ [0, T]`,
`∫χₙ u(t) − ∫χₙ u(0) = ∫_{(0,t]} ∫ (χₙ a(r) + bₙ(r))`, with `u(s) = F_s^q`, the bulk integrand
`a = q · (R-bracket integrand)` and the boundary integrand `bₙ` (the terms carrying `Dχₙ`). This
is a named `Prop`, not an assumption of truth: it is the single analytic input of
`cmp_barrier_of_fixedChi`. -/
def FixedChiIdentity {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : ℝ)
    (χ : ℕ → X → ℝ) (u a : ℝ → X → ℝ) (bd : ℕ → ℝ → X → ℝ) : Prop :=
  ∀ n, ∀ t ∈ Icc 0 T, ∫ x, χ n x * u t x ∂μ - ∫ x, χ n x * u 0 x ∂μ =
    ∫ r in Ioc 0 t, ∫ x, (χ n x * a r x + bd n r x) ∂μ

/-- The exhaustion data at one level (assumptions of the exhaustion argument of `exhaustion_limit`): cutoffs
`0 ≤ χₙ ≤ 1`, `χₙ → 1`; `u(s)` integrable; `a`, `bₙ` jointly measurable with
`∫|a(r)| ≤ K`, `∫|bₙ(r)| ≤ cₙ → 0` on `[0, T]`. -/
structure ExhaustionData {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : ℝ)
    (χ : ℕ → X → ℝ) (u a : ℝ → X → ℝ) (bd : ℕ → ℝ → X → ℝ) : Prop where
  nonneg : ∀ n x, 0 ≤ χ n x
  le_one : ∀ n x, χ n x ≤ 1
  tendsto : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)
  meas_cut : ∀ n, Measurable (χ n)
  int_u : ∀ t ∈ Icc 0 T, Integrable (u t) μ
  meas_a : Measurable (Function.uncurry a)
  meas_bd : ∀ n, Measurable (Function.uncurry (bd n))
  int_a : ∀ r ∈ Icc 0 T, Integrable (a r) μ
  bound_a : ∃ K : ℝ, ∀ r ∈ Icc 0 T, ∫ x, |a r x| ∂μ ≤ K
  int_bd : ∀ n, ∀ r ∈ Icc 0 T, Integrable (bd n r) μ
  bound_bd : ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ ∀ n, ∀ r ∈ Icc 0 T, ∫ x, |bd n r x| ∂μ ≤ c n

/-- `exhaustion_limit` from the packaged data. -/
theorem ExhaustionData.limit {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {T : ℝ} (hT : 0 ≤ T) {χ : ℕ → X → ℝ} {u a : ℝ → X → ℝ} {bd : ℕ → ℝ → X → ℝ}
    (hE : ExhaustionData μ T χ u a bd) (hid : FixedChiIdentity μ T χ u a bd) :
    IntervalIntegrable (fun r => ∫ x, a r x ∂μ) volume 0 T ∧
      ContinuousOn (fun t => ∫ x, u t x ∂μ) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∫ x, u t x ∂μ = ∫ x, u 0 x ∂μ + ∫ r in (0 : ℝ)..t, ∫ x, a r x ∂μ := by
  obtain ⟨K, hK⟩ := hE.bound_a
  obtain ⟨c, hc, hcK⟩ := hE.bound_bd
  exact exhaustion_limit hT hE.nonneg hE.le_one hE.tendsto hE.meas_cut hE.int_u hE.meas_a
    hE.meas_bd hE.int_a hK hc hE.int_bd hcK hid

/-- From the level-wise exhaustion limits to the hypotheses `hNc`, `hgi`, `hrep` of the barrier
layer, for `N_k(s) = ∫ u_k(s)` on `[0, t]`. -/
theorem integrated_of_fixedChi {X : ℕ → Type*} [∀ k, MeasurableSpace (X k)]
    {μ : ∀ k, Measure (X k)} [∀ k, SFinite (μ k)] {t : ℝ} (ht : 0 ≤ t) {S : Set ℕ}
    {χ : ∀ k, ℕ → X k → ℝ} {u a : ∀ k, ℝ → X k → ℝ} {bd : ∀ k, ℕ → ℝ → X k → ℝ}
    (hE : ∀ k ∈ S, ExhaustionData (μ k) t (χ k) (u k) (a k) (bd k))
    (hid : ∀ k ∈ S, FixedChiIdentity (μ k) t (χ k) (u k) (a k) (bd k))
    {Nf : ℕ → ℝ → ℝ} (hNf : ∀ k ∈ S, ∀ s ∈ Icc 0 t, Nf k s = ∫ x, u k s x ∂μ k) :
    (∀ k ∈ S, ContinuousOn (Nf k) (Icc 0 t)) ∧
      (∀ k ∈ S, IntervalIntegrable (fun r => ∫ x, a k r x ∂μ k) volume 0 t) ∧
      ∀ k ∈ S, ∀ s ∈ Icc 0 t, Nf k s = Nf k 0 + ∫ r in (0 : ℝ)..s, ∫ x, a k r x ∂μ k := by
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  refine ⟨fun k hk => ?_, fun k hk => ((hE k hk).limit ht (hid k hk)).1, fun k hk s hs => ?_⟩
  · exact ((hE k hk).limit ht (hid k hk)).2.1.congr fun s hs => hNf k hk s hs
  · rw [hNf k hk s hs, hNf k hk 0 h0]
    exact ((hE k hk).limit ht (hid k hk)).2.2 s hs

/-- **eq:barrier from the fixed-cutoff `L^q` identities** (the corresponding source passage, the corresponding source passage; nodes `cmp_barrier`,
`lem_comparison`). At every level `k ≤ N`, `N_k(s) = ∫ u_k(s)` (`u_k(s) = F_s^q`); the
exhaustion data are assumptions of the exhaustion argument; `hid` is the fixed-cutoff identity
(`FixedChiIdentity`); `hdat` is the absorbed bound with `g_k(r) = ∫ a_k(r)` (supplied by
`lqAbsorbedData_level`). Conclusion: `M_k(s) ≤ 2e^{16R} B_*^k exp(C_* N ∫₀ˢ D(κ + b))`. -/
theorem barrier_of_fixedChi {X : ℕ → Type*} [∀ k, MeasurableSpace (X k)]
    {μ : ∀ k, Measure (X k)} [∀ k, SFinite (μ k)]
    {q ν t T κ Cs C0 R Cd CJ CS1 CS2 : ℝ} {N : ℕ} {Nf : ℕ → ℝ → ℝ}
    {D A1 b : ℝ → ℝ} {χ : ∀ k, ℕ → X k → ℝ} {u a : ∀ k, ℝ → X k → ℝ}
    {bd : ∀ k, ℕ → ℝ → X k → ℝ}
    (hq : 2 ≤ q) (hν : 0 < ν) (hν1 : ν ≤ 1) (hκ : 0 ≤ κ) (hC0 : 0 ≤ C0)
    (hCs0 : 0 ≤ Cs) (ht : 0 ≤ t) (htT : t ≤ T)
    (hDi : IntervalIntegrable D volume 0 t) (hb : Continuous b) (hD0 : ∀ s, 0 ≤ D s)
    (hb0 : ∀ s, 0 ≤ b s) (hqb : ∀ s ∈ Icc 0 t, q * b s ^ 2 ≤ ν)
    (hA0 : ∀ s ∈ Icc 0 t, 0 ≤ A1 s)
    (hnn : ∀ j, ∀ s ∈ Icc 0 t, 0 ≤ Nf j s) (htop : ∀ j, N < j → ∀ s ∈ Icc 0 t, Nf j s = 0)
    (hNf : ∀ k ≤ N, ∀ s ∈ Icc 0 t, Nf k s = ∫ x, u k s x ∂μ k)
    (hE : ∀ k ≤ N, ExhaustionData (μ k) t (χ k) (u k) (a k) (bd k))
    (hid : ∀ k ≤ N, FixedChiIdentity (μ k) t (χ k) (u k) (a k) (bd k))
    (hdat : ∀ k ≤ N, ∀ᵐ r, r ∈ Ioc 0 t → 0 < Nf k r →
      LqAbsorbedData k N q ν κ Cd CJ CS1 CS2 (b r) (A1 r) (D r) (∫ x, a k r x ∂μ k)
        (Nf k r ^ (1 / q)) (Nf (k + 1) r ^ (1 / q)) (Nf (k + 2) r ^ (1 / q)))
    (hinit : ∀ k ≤ N, Nf k 0 ^ (1 / q) ≤ 2 * C0 ^ k * Real.exp (16 * R))
    (hsmall : ∀ s ∈ Icc 0 t,
      normineq_const Cd CJ CS1 CS2 * (q / ν) * κ ^ 2 *
          barB C0 (normineq_const Cd CJ CS1 CS2) T ^ 2 +
        normineq_const Cd CJ CS1 CS2 * κ * A1 s * barB C0 (normineq_const Cd CJ CS1 CS2) T ≤ 1)
    (hCs : normineq_const Cd CJ CS1 CS2 * (barB C0 (normineq_const Cd CJ CS1 CS2) T +
      barB C0 (normineq_const Cd CJ CS1 CS2) T ^ 2) ≤ Cs) :
    ∀ k ≤ N, ∀ s ∈ Icc 0 t, Nf k s ^ (1 / q) ≤
      2 * Real.exp (16 * R) * barB C0 (normineq_const Cd CJ CS1 CS2) T ^ k *
        Real.exp (Cs * N * ∫ u in (0 : ℝ)..s, D u * (κ + b u)) := by
  obtain ⟨hNc, hgi, hrep⟩ := integrated_of_fixedChi (S := {k | k ≤ N}) ht hE hid hNf
  exact eq_barrier_of_absorbed (g := fun k r => ∫ x, a k r x ∂μ k) hq hν hν1 hκ hC0 hCs0 ht htT
    hDi hb hD0 hb0 hqb hA0 hnn htop hNc hgi hrep hdat hinit hsmall hCs

/-- **eq:ordinary from the fixed-cutoff `L^q` identities** (`w = 1`, the corresponding source passage). -/
theorem ordinary_of_fixedChi {X : ℕ → Type*} [∀ k, MeasurableSpace (X k)]
    {μ : ∀ k, Measure (X k)} [∀ k, SFinite (μ k)]
    {q ν t T κ C0 R Cd CJ : ℝ} {N : ℕ} {Nf : ℕ → ℝ → ℝ} {b : ℝ → ℝ}
    {χ : ∀ k, ℕ → X k → ℝ} {u a : ∀ k, ℝ → X k → ℝ} {bd : ∀ k, ℕ → ℝ → X k → ℝ}
    (hq : 2 ≤ q) (hν : 0 < ν) (hν1 : ν ≤ 1) (hκ : 0 ≤ κ) (hC0 : 0 ≤ C0)
    (hR : 0 ≤ R) (ht : 0 ≤ t) (htT : t ≤ T) (hb0 : ∀ s, 0 ≤ b s)
    (hqb : ∀ s ∈ Icc 0 t, q * b s ^ 2 ≤ ν)
    (hnn : ∀ j, ∀ s ∈ Icc 0 t, 0 ≤ Nf j s) (htop : ∀ j, N < j → ∀ s ∈ Icc 0 t, Nf j s = 0)
    (hNf : ∀ k, 1 ≤ k → k ≤ N → ∀ s ∈ Icc 0 t, Nf k s = ∫ x, u k s x ∂μ k)
    (hE : ∀ k, 1 ≤ k → k ≤ N → ExhaustionData (μ k) t (χ k) (u k) (a k) (bd k))
    (hid : ∀ k, 1 ≤ k → k ≤ N → FixedChiIdentity (μ k) t (χ k) (u k) (a k) (bd k))
    (hdat : ∀ k, 1 ≤ k → k ≤ N → ∀ᵐ r, r ∈ Ioc 0 t → 0 < Nf k r →
      LqAbsorbedData k N q ν κ Cd CJ 0 0 (b r) 0 0 (∫ x, a k r x ∂μ k) (Nf k r ^ (1 / q))
        (Nf (k + 1) r ^ (1 / q)) (Nf (k + 2) r ^ (1 / q)))
    (hinit : ∀ k, 1 ≤ k → k ≤ N → Nf k 0 ^ (1 / q) ≤ 2 * C0 ^ k * ordWeight R k)
    (hsmall : normineq_const Cd CJ 0 0 * (q / ν) * κ ^ 2 *
      (barB C0 (normineq_const Cd CJ 0 0) T * (1 + 2 * R) ^ 8) ^ 2 ≤ 1) :
    ∀ k, 1 ≤ k → k ≤ N → ∀ s ∈ Icc 0 t,
      Nf k s ^ (1 / q) ≤ 2 * barB C0 (normineq_const Cd CJ 0 0) T ^ k * ordWeight R k := by
  obtain ⟨hNc, hgi, hrep⟩ := integrated_of_fixedChi (S := {k | 1 ≤ k ∧ k ≤ N}) ht
    (fun k hk => hE k hk.1 hk.2) (fun k hk => hid k hk.1 hk.2) (fun k hk => hNf k hk.1 hk.2)
  exact eq_ordinary_of_absorbed (g := fun k r => ∫ x, a k r x ∂μ k) hq hν hν1 hκ hC0 hR ht htT
    hb0 hqb hnn htop (fun k h1 h2 => hNc k ⟨h1, h2⟩) (fun k h1 h2 => hgi k ⟨h1, h2⟩)
    (fun k h1 h2 => hrep k ⟨h1, h2⟩) hdat hinit hsmall

/-- The pointwise integrand of `lqRHS` (so that `∫ lqRHSDens = lqRHS`, `integral_lqRHSDens`): the
bulk integrand `a = q · lqRHSDens` of the fixed-cutoff identity. -/
noncomputable def lqRHSDens {α V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ}
    (ν q : ℝ) (F : α → ℝ) (gF p PJ PC : Fin k → α → V) (β S1 S2 S3 : α → ℝ) (x : α) : ℝ :=
  -(ν * (q - 1)) * (F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2) + F x ^ q * β x +
    ∑ i, ((q - 1) * F x ^ (q - 2) * ⟪gF i x, PJ i x + PC i x⟫ +
      F x ^ (q - 1) * ⟪p i x, PJ i x + PC i x⟫) +
    F x ^ (q - 1) * (S1 x + S2 x + S3 x)

/-- `∫ lqRHSDens = lqRHS` when the four integrands of `lqRHS` are integrable (the hypotheses
`hI1`–`hI4` of `lqAbsorbedData_level`). -/
theorem integral_lqRHSDens {α V : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ} {ν q : ℝ} {F : α → ℝ}
    {gF p PJ PC : Fin k → α → V} {β S1 S2 S3 : α → ℝ}
    (hI1 : Integrable (fun x => F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2) μ)
    (hI2 : Integrable (fun x => F x ^ q * β x) μ)
    (hI3 : ∀ i, Integrable (fun x => (q - 1) * F x ^ (q - 2) * ⟪gF i x, PJ i x + PC i x⟫ +
      F x ^ (q - 1) * ⟪p i x, PJ i x + PC i x⟫) μ)
    (hI4 : Integrable (fun x => F x ^ (q - 1) * (S1 x + S2 x + S3 x)) μ) :
    ∫ x, lqRHSDens ν q F gF p PJ PC β S1 S2 S3 x ∂μ = lqRHS μ ν q F gF p PJ PC β S1 S2 S3 := by
  have h3 : Integrable (fun x => ∑ i, ((q - 1) * F x ^ (q - 2) * ⟪gF i x, PJ i x + PC i x⟫ +
      F x ^ (q - 1) * ⟪p i x, PJ i x + PC i x⟫)) μ := integrable_finsetSum _ fun i _ => hI3 i
  unfold lqRHSDens lqRHS
  have h1 : Integrable (fun x => -(ν * (q - 1)) * (F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2)) μ :=
    hI1.const_mul _
  have h12 : Integrable (fun x => -(ν * (q - 1)) * (F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2) +
      F x ^ q * β x) μ := h1.add hI2
  have h123 : Integrable (fun x => -(ν * (q - 1)) * (F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2) +
      F x ^ q * β x + ∑ i, ((q - 1) * F x ^ (q - 2) * ⟪gF i x, PJ i x + PC i x⟫ +
        F x ^ (q - 1) * ⟪p i x, PJ i x + PC i x⟫)) μ := h12.add h3
  rw [integral_add h123 hI4, integral_add h12 h3,
    integral_add h1 hI2, integral_const_mul, integral_finsetSum _ fun i _ => hI3 i]

/-- `LqAbsorbedData` is stated for a value `g`; transport along `g = g'`. -/
theorem lqAbsorbedData_congr_g {k N : ℕ} {q ν κ Cd CJ CS1 CS2 bu A1u Du gu gu' Mk Mk1 Mk2 : ℝ}
    (h : LqAbsorbedData k N q ν κ Cd CJ CS1 CS2 bu A1u Du gu Mk Mk1 Mk2) (he : gu = gu') :
    LqAbsorbedData k N q ν κ Cd CJ CS1 CS2 bu A1u Du gu' Mk Mk1 Mk2 := he ▸ h

/-- The bulk integrand `q · lqRHSDens` integrates to `q · lqRHS` (the `g_k = qR_k` of
`LqAbsorbedData`). -/
theorem integral_q_lqRHSDens {α V : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ} {ν q : ℝ} {F : α → ℝ}
    {gF p PJ PC : Fin k → α → V} {β S1 S2 S3 : α → ℝ}
    (hI1 : Integrable (fun x => F x ^ (q - 2) * ∑ i, ‖gF i x‖ ^ 2) μ)
    (hI2 : Integrable (fun x => F x ^ q * β x) μ)
    (hI3 : ∀ i, Integrable (fun x => (q - 1) * F x ^ (q - 2) * ⟪gF i x, PJ i x + PC i x⟫ +
      F x ^ (q - 1) * ⟪p i x, PJ i x + PC i x⟫) μ)
    (hI4 : Integrable (fun x => F x ^ (q - 1) * (S1 x + S2 x + S3 x)) μ) :
    ∫ x, q * lqRHSDens ν q F gF p PJ PC β S1 S2 S3 x ∂μ =
      q * lqRHS μ ν q F gF p PJ PC β S1 S2 S3 := by
  rw [integral_const_mul, integral_lqRHSDens hI1 hI2 hI3 hI4]

end TerminalFieldCoulomb.Hierarchy
