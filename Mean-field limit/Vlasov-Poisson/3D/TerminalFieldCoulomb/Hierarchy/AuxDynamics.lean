import Mathlib
import HRS.Stochastic.SDE
import TerminalFieldCoulomb.Existence.Smooth
import TerminalFieldCoulomb.Potential.KernelSplit
import TerminalFieldCoulomb.Glassey.Classical.Characteristics

/-!
# The auxiliary clipped dynamics `eq:aux` (supporting estimate `aux_dynamics_def`, manuscript the corresponding source passage)

Source (the corresponding source passage). For `b > 0` let `c_b(y) = y ξ(|y|²/b²)` with `0 ≤ ξ ≤ 1` smooth, equal to one
on `[0,1]` and zero on `[4,∞)`. In auxiliary variables
`dXᵢ = Vᵢ ds`, `dVᵢ = (N⁻¹ ∑_{j≠i} K_L(Xᵢ - Xⱼ) + E(s,Xᵢ) + cᵢ) ds + √(2ν) dWᵢ`,
`cᵢ = c_{b(s)}((K_a * μ_s^x)(Xᵢ) - E(s,Xᵢ))`, `μ_s^x = N⁻¹ ∑ᵢ δ_{Xᵢ(s)}`.
"We have `|cᵢ| ≤ 2b(s)` and `K_a(0) = 0`. The original and auxiliary drifts agree whenever every
argument of `c_{b(s)}` is in its identity ball."

Formal content.
* `IsClipProfile ξ`: the source's hypotheses on `ξ` (exactly); `isClipProfile_smoothTransition`
  shows they are satisfiable.
* `clip ξ b y = ξ(‖y‖²/b²) • y` (`= c_b(y)`); `empSmoothField ψ a N x z = N⁻¹ ∑ⱼ K_a(z - xⱼ)`
  (`= (K_a * μ^x)(z)`); `localPairForce`, `clipTerm`, `auxForce`, `auxDrift` (phase-space drift,
  noise `Existence.noiseVec N ν`, the same additive noise as `eq:system`).
* `norm_clipTerm_le` (`|cᵢ| ≤ 2b(s)`), `kernelSmooth_zero` (`K_a(0) = 0`),
  `auxForce_eq_pairForce` (agreement with the original drift `pairForce` in the identity ball).
* `exists_lipschitzWith_clip`: `c_b` is Lipschitz with a constant independent of `b > 0`;
  `isLocLipschitzDrift_auxDrift`: the auxiliary drift is a locally Lipschitz drift on the
  collision-free set (input to the general HRS maximal-solution theorem).

Here `ψ = φ * φ` is an `IsRadialMollifier`, `a > 0`, the threshold `b : ℝ → ℝ` is any continuous
positive function (the source's `b(s) = R a m³ e^{A s √m}` and constant thresholds, the corresponding source passage), and
the prescribed field `E` is any `IsLipSpaceField`; the VP field is instantiated as
`clampField 1 f T` (advisory A4, `Prescribed.vpField_isC1SpaceField`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology
open scoped ContDiff NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

/-! ### The clip `c_b` -/

/-- The source's cutoff profile: `ξ` smooth, `0 ≤ ξ ≤ 1`, `ξ = 1` on `[0,1]`, `ξ = 0` on
`[4, ∞)` (the corresponding source passage). -/
structure IsClipProfile (ξ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ξ
  nonneg : ∀ s, 0 ≤ ξ s
  le_one : ∀ s, ξ s ≤ 1
  eq_one : ∀ s ∈ Icc (0 : ℝ) 1, ξ s = 1
  eq_zero : ∀ s, 4 ≤ s → ξ s = 0

/-- Such profiles exist. -/
theorem isClipProfile_smoothTransition :
    IsClipProfile (fun s => Real.smoothTransition ((4 - s) / 3)) where
  smooth := Real.smoothTransition.contDiff.comp (by fun_prop)
  nonneg := fun _ => Real.smoothTransition.nonneg _
  le_one := fun _ => Real.smoothTransition.le_one _
  eq_one := fun s hs => Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by norm_num)]; linarith [hs.2])
  eq_zero := fun s hs => Real.smoothTransition.zero_of_nonpos (by
    apply div_nonpos_of_nonpos_of_nonneg <;> linarith)

/-- `c_b(y) = y ξ(|y|²/b²)` (the corresponding source passage). -/
noncomputable def clip (ξ : ℝ → ℝ) (b : ℝ) (y : Space) : Space := ξ (‖y‖ ^ 2 / b ^ 2) • y

variable {ξ : ℝ → ℝ}

theorem norm_clip_le (hξ : IsClipProfile ξ) (b : ℝ) (y : Space) : ‖clip ξ b y‖ ≤ ‖y‖ := by
  unfold clip
  rw [norm_smul, Real.norm_of_nonneg (hξ.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (hξ.le_one _)

/-- `|c_b(y)| ≤ 2b` (the corresponding source passage). -/
theorem norm_clip_le_two_mul (hξ : IsClipProfile ξ) {b : ℝ} (hb : 0 < b) (y : Space) :
    ‖clip ξ b y‖ ≤ 2 * b := by
  by_cases hy : ‖y‖ ≤ 2 * b
  · exact (norm_clip_le hξ b y).trans hy
  · push Not at hy
    have h4 : 4 ≤ ‖y‖ ^ 2 / b ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    simp only [clip, hξ.eq_zero _ h4, zero_smul, norm_zero]
    positivity

/-- `c_b` is the identity on its identity ball `|y| ≤ b`. -/
theorem clip_eq_self (hξ : IsClipProfile ξ) {b : ℝ} (hb : 0 < b) {y : Space} (hy : ‖y‖ ≤ b) :
    clip ξ b y = y := by
  have h1 : ‖y‖ ^ 2 / b ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by
      rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) hy 2⟩
  simp [clip, hξ.eq_one _ h1]

theorem clip_scale (b : ℝ) (hb : 0 < b) (y : Space) : clip ξ b y = b • clip ξ 1 (b⁻¹ • y) := by
  unfold clip
  rw [smul_comm b, smul_smul b, mul_inv_cancel₀ hb.ne', one_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hb.le)]
  congr 2
  field_simp

theorem contDiff_clip_one (hξ : IsClipProfile ξ) : ContDiff ℝ ∞ (clip ξ 1) := by
  unfold clip
  simp only [one_pow, div_one]
  exact (hξ.smooth.comp (contDiff_norm_sq ℝ)).smul contDiff_id

theorem hasCompactSupport_clip_one (hξ : IsClipProfile ξ) : HasCompactSupport (clip ξ 1) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 2) ?_
  intro y hy
  by_contra h
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at h
  apply hy
  have h4 : 4 ≤ ‖y‖ ^ 2 / 1 ^ 2 := by rw [one_pow, div_one]; nlinarith
  simp only [clip, hξ.eq_zero _ h4, zero_smul]

/-- `c_b` is Lipschitz, with a constant independent of `b > 0`. -/
theorem exists_lipschitzWith_clip (hξ : IsClipProfile ξ) :
    ∃ L : ℝ≥0, ∀ b : ℝ, 0 < b → LipschitzWith L (clip ξ b) := by
  obtain ⟨L, hL⟩ := (contDiff_clip_one hξ).lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_clip_one hξ) (by simp)
  refine ⟨L, fun b hb => LipschitzWith.of_dist_le_mul fun y z => ?_⟩
  rw [clip_scale b hb, clip_scale b hb, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hb.le, ← dist_eq_norm]
  have := hL.dist_le_mul (b⁻¹ • y) (b⁻¹ • z)
  rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hb.le)] at this
  calc b * dist (clip ξ 1 (b⁻¹ • y)) (clip ξ 1 (b⁻¹ • z)) ≤ b * (L * (b⁻¹ * dist y z)) :=
        mul_le_mul_of_nonneg_left this hb.le
    _ = L * dist y z := by field_simp

theorem continuous_clip (hξ : IsClipProfile ξ) {b : ℝ → ℝ} (hb : Continuous b)
    (hbpos : ∀ s, 0 < b s) {α : Type*} [TopologicalSpace α] {t : α → ℝ} {y : α → Space}
    (ht : Continuous t) (hy : Continuous y) : Continuous fun p => clip ξ (b (t p)) (y p) := by
  unfold clip
  refine (hξ.smooth.continuous.comp ?_).smul hy
  exact (hy.norm.pow 2).div ((hb.comp ht).pow 2) fun p => pow_ne_zero 2 (hbpos _).ne'

/-! ### Kernel facts -/

variable {ψ : Space → ℝ}

theorem kernelSmooth_neg_arg (hψ : IsRadialMollifier ψ) (a : ℝ) (z : Space) :
    kernelSmooth ψ a (-z) = -kernelSmooth ψ a z := by
  unfold kernelSmooth
  have h := MeasureTheory.integral_neg_eq_self
    (fun y : Space => mollScale ψ a y • coulombForce (-z - y)) MeasureTheory.volume
  rw [← h, ← MeasureTheory.integral_neg]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  have hK : ∀ w : Space, coulombForce (-w) = -coulombForce w := fun w => by
    simp [coulombForce, norm_neg]
  rw [hψ.mollScale_radial (-y) y (norm_neg y), show -z - -y = -(z - y) by abel, hK, smul_neg]

/-- `K_a(0) = 0` (the corresponding source passage). -/
theorem kernelSmooth_zero (hψ : IsRadialMollifier ψ) (a : ℝ) : kernelSmooth ψ a 0 = 0 := by
  have h := kernelSmooth_neg_arg hψ a 0
  rw [neg_zero] at h
  have h2 : (2 : ℝ) • kernelSmooth ψ a 0 = 0 := by
    rw [two_smul]; nth_rewrite 2 [h]; simp
  simpa using h2

theorem contDiffAt_kernelLocal (hψ : IsRadialMollifier ψ) {a : ℝ} (ha : 0 < a) {n : ℕ∞}
    {x : Space} (hx : x ≠ 0) : ContDiffAt ℝ n (kernelLocal ψ a) x :=
  (contDiffAt_coulombForce hx).sub ((hψ.contDiff_kernelSmooth ha).contDiffAt.of_le
    (WithTop.coe_le_coe.2 le_top))

/-! ### The auxiliary drift -/

/-- `(K_a * μ^x)(z) = N⁻¹ ∑ⱼ K_a(z - xⱼ)` for the empirical measure `μ^x = N⁻¹ ∑ⱼ δ_{xⱼ}`. -/
noncomputable def empSmoothField (ψ : Space → ℝ) (a : ℝ) (N : ℕ) (x : Cfg N) (z : Space) :
    Space :=
  (N : ℝ)⁻¹ • ∑ j, kernelSmooth ψ a (z - x j)

/-- The local pair force `N⁻¹ ∑_{j ≠ i} K_L(xᵢ - xⱼ)`. -/
noncomputable def localPairForce (ψ : Space → ℝ) (a : ℝ) (N : ℕ) (x : Cfg N) (i : Fin N) :
    Space :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, kernelLocal ψ a (x i - x j)

/-- `cᵢ = c_{b(s)}((K_a * μ_s^x)(xᵢ) - E(s, xᵢ))`. -/
noncomputable def clipTerm (ψ : Space → ℝ) (ξ : ℝ → ℝ) (a : ℝ) (b : ℝ → ℝ)
    (E : ℝ → Space → Space) (N : ℕ) (s : ℝ) (x : Cfg N) (i : Fin N) : Space :=
  clip ξ (b s) (empSmoothField ψ a N x (x i) - E s (x i))

/-- The velocity drift of `eq:aux`: `N⁻¹ ∑_{j≠i} K_L(xᵢ - xⱼ) + E(s, xᵢ) + cᵢ`. -/
noncomputable def auxForce (ψ : Space → ℝ) (ξ : ℝ → ℝ) (a : ℝ) (b : ℝ → ℝ)
    (E : ℝ → Space → Space) (N : ℕ) (s : ℝ) (x : Cfg N) (i : Fin N) : Space :=
  localPairForce ψ a N x i + E s (x i) + clipTerm ψ ξ a b E N s x i

/-- The phase-space drift of `eq:aux`: `(x, v) ↦ (v, auxForce)`. The noise is
`Existence.noiseVec N ν` (`√(2ν) dWᵢ` in the velocity coordinates). -/
noncomputable def auxDrift (ψ : Space → ℝ) (ξ : ℝ → ℝ) (a : ℝ) (b : ℝ → ℝ)
    (E : ℝ → Space → Space) (N : ℕ) : ℝ → PS N → PS N :=
  fun s y => (y.2, auxForce ψ ξ a b E N s y.1)

/-- `|cᵢ| ≤ 2b(s)` (the corresponding source passage). -/
theorem norm_clipTerm_le (hξ : IsClipProfile ξ) {b : ℝ → ℝ} {s : ℝ} (hb : 0 < b s)
    (E : ℝ → Space → Space) (a : ℝ) (N : ℕ) (x : Cfg N) (i : Fin N) :
    ‖clipTerm ψ ξ a b E N s x i‖ ≤ 2 * b s :=
  norm_clip_le_two_mul hξ hb _

/-- **Agreement of drifts** (the corresponding source passage): if the argument of `c_{b(s)}` for particle `i` lies in the
identity ball, the auxiliary velocity drift of particle `i` is the original pair force. -/
theorem auxForce_eq_pairForce (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {a : ℝ}
    {b : ℝ → ℝ} {E : ℝ → Space → Space} {N : ℕ} {s : ℝ} {x : Cfg N} {i : Fin N}
    (hb : 0 < b s) (h : ‖empSmoothField ψ a N x (x i) - E s (x i)‖ ≤ b s) :
    auxForce ψ ξ a b E N s x i = pairForce N x i := by
  unfold auxForce clipTerm
  rw [clip_eq_self hξ hb h, add_add_sub_cancel]
  unfold localPairForce empSmoothField pairForce
  rw [← smul_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self,
    kernelSmooth_zero hψ, zero_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold kernelLocal
  abel

/-- The drifts agree as phase-space maps when every argument is in its identity ball. -/
theorem auxDrift_eq_drift (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {a : ℝ}
    {b : ℝ → ℝ} {E : ℝ → Space → Space} {N : ℕ} {s : ℝ} {y : PS N} (hb : 0 < b s)
    (h : ∀ i, ‖empSmoothField ψ a N y.1 (y.1 i) - E s (y.1 i)‖ ≤ b s) :
    auxDrift ψ ξ a b E N s y = drift N s y := by
  simp only [auxDrift, drift]
  congr 1
  funext i
  exact auxForce_eq_pairForce hψ hξ hb (h i)

/-! ### Local Lipschitz property -/

theorem lipschitzOnWith_pi {α ι : Type*} [PseudoMetricSpace α] [Fintype ι] {F : ι → Type*}
    [∀ i, PseudoMetricSpace (F i)] {g : ∀ i, α → F i} {L : ℝ≥0} {s : Set α}
    (h : ∀ i, LipschitzOnWith L (g i) s) : LipschitzOnWith L (fun a i => g i a) s :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
    (dist_pi_le_iff (by positivity)).2 fun i => (h i).dist_le_mul x hx y hy

theorem contDiffAt_localPairForce (hψ : IsRadialMollifier ψ) {a : ℝ} (ha : 0 < a) {n : ℕ∞}
    {N : ℕ} {x : Cfg N} (hx : ∀ i j, i ≠ j → x i ≠ x j) :
    ContDiffAt ℝ n (fun z : Cfg N => fun i => localPairForce ψ a N z i) x := by
  refine contDiffAt_pi' fun i => ?_
  unfold localPairForce
  refine ContDiffAt.const_smul _ (ContDiffAt.sum fun j hj => ?_)
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  have hne : x i - x j ≠ 0 := sub_ne_zero.2 (hx i j (Ne.symm hji))
  have hl : ContDiffAt ℝ n (fun z : Cfg N => z i - z j) x :=
    (contDiffAt_apply ℝ Space i x).sub (contDiffAt_apply ℝ Space j x)
  exact ContDiffAt.comp (g := kernelLocal ψ a) (f := fun z : Cfg N => z i - z j) x
    (contDiffAt_kernelLocal hψ ha hne) hl

theorem contDiff_empSmoothField (hψ : IsRadialMollifier ψ) {a : ℝ} (ha : 0 < a) {n : ℕ∞}
    (N : ℕ) : ContDiff ℝ n (fun z : Cfg N => fun i => empSmoothField ψ a N z (z i)) := by
  refine contDiff_pi.2 fun i => ?_
  unfold empSmoothField
  refine ContDiff.const_smul _ (ContDiff.sum fun j _ => ?_)
  exact ((hψ.contDiff_kernelSmooth ha).of_le (WithTop.coe_le_coe.2 le_top)).comp
    ((contDiff_apply ℝ Space i).sub (contDiff_apply ℝ Space j))

theorem exists_lipschitzOnWith_of_contDiffAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {N : ℕ} {g : PS N → F} {K : Set (PS N)} (hK : IsCompact K)
    (hg : ∀ y ∈ K, ContDiffAt ℝ 1 g y) : ∃ L, LipschitzOnWith L g K := by
  have hloc : LocallyLipschitzOn K g := by
    intro y hy
    obtain ⟨L, t, ht, hL⟩ := (hg y hy).exists_lipschitzOnWith
    exact ⟨L, t, nhdsWithin_le_nhds ht, hL⟩
  exact hloc.exists_lipschitzOnWith_of_compact hK

/-- **The auxiliary drift is a locally Lipschitz drift on the collision-free set**, for
`a > 0`, a continuous positive threshold `b` and an `IsLipSpaceField` `E`. -/
theorem isLocLipschitzDrift_auxDrift (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ)
    {a : ℝ} (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} (hE : IsLipSpaceField E) (N : ℕ) :
    HRS.IsLocLipschitzDrift (noColl N) (auxDrift ψ ξ a b E N) := by
  have hEc : Continuous (uncurry E) := hE.continuous
  have hEm : ∀ i : Fin N, Continuous fun p : ℝ × PS N => E p.1 (p.2.1 i) := fun i =>
    hEc.comp (continuous_fst.prodMk ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))
  have hAc : ∀ i : Fin N, Continuous fun p : ℝ × PS N => empSmoothField ψ a N p.2.1 (p.2.1 i) :=
    fun i => (continuous_apply i).comp
      ((contDiff_empSmoothField hψ ha (n := 0) N).continuous.comp (continuous_fst.comp continuous_snd))
  refine ⟨?_, ?_⟩
  · intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuous_snd.comp continuous_snd).continuousAt.prodMk (continuousAt_pi.2 fun i => ?_)
    have h1 : ContinuousAt (fun q : ℝ × PS N => localPairForce ψ a N q.2.1 i) p := by
      have := (contDiffAt_localPairForce hψ ha (n := 0) hp.2).continuousAt
      have h0 : ContinuousAt (fun q : ℝ × PS N => fun i => localPairForce ψ a N q.2.1 i) p :=
        ContinuousAt.comp (g := fun z : Cfg N => fun i => localPairForce ψ a N z i)
          (f := fun q : ℝ × PS N => q.2.1) this (by fun_prop)
      exact (continuous_apply i).continuousAt.comp h0
    have h3 : Continuous fun q : ℝ × PS N => clipTerm ψ ξ a b E N q.1 q.2.1 i :=
      continuous_clip hξ hb hbpos continuous_fst ((hAc i).sub (hEm i))
    exact (h1.add (hEm i).continuousAt).add h3.continuousAt
  · intro K hK hKU T
    obtain ⟨L₀, hL₀⟩ := exists_lipschitzOnWith_of_contDiffAt (g := fun y : PS N =>
      ((y.2, fun i => localPairForce ψ a N y.1 i) : PS N)) hK fun y hy =>
        contDiffAt_snd.prodMk ((contDiffAt_localPairForce hψ ha (hKU hy)).comp y contDiffAt_fst)
    obtain ⟨L₁, hL₁⟩ := exists_lipschitzOnWith_of_contDiffAt
      (g := fun y : PS N => fun i => empSmoothField ψ a N y.1 (y.1 i)) hK fun y _ =>
        ((contDiff_empSmoothField hψ ha N).comp contDiff_fst).contDiffAt
    obtain ⟨KE, hKE⟩ := hE.lipschitz T
    obtain ⟨Lc, hLc⟩ := exists_lipschitzWith_clip hξ
    refine ⟨L₀ + (KE + Lc * (L₁ + KE)), fun t ht => ?_⟩
    have htT : t ∈ Icc (-T) T := ⟨by linarith [ht.1, ht.2, show (0:ℝ) ≤ T from ht.1.trans ht.2],
      ht.2⟩
    have hproj : ∀ i : Fin N, LipschitzWith 1 fun y : PS N => y.1 i := fun i =>
      (LipschitzWith.eval i).comp LipschitzWith.prod_fst |>.weaken (by simp)
    have hEi : ∀ i : Fin N, LipschitzOnWith KE (fun y : PS N => E t (y.1 i)) K := fun i =>
      ((hKE t htT).comp (hproj i)).lipschitzOnWith.weaken (by simp)
    have hAi : ∀ i : Fin N, LipschitzOnWith L₁
        (fun y : PS N => empSmoothField ψ a N y.1 (y.1 i)) K := fun i =>
      (LipschitzWith.eval i).comp_lipschitzOnWith hL₁ |>.weaken (by simp)
    have hCi : ∀ i : Fin N, LipschitzOnWith (Lc * (L₁ + KE))
        (fun y : PS N => clipTerm ψ ξ a b E N t y.1 i) K := fun i =>
      (hLc (b t) (hbpos t)).comp_lipschitzOnWith ((hAi i).sub (hEi i))
    have hG : LipschitzOnWith (KE + Lc * (L₁ + KE))
        (fun y : PS N => ((0 : Cfg N), fun i => E t (y.1 i) + clipTerm ψ ξ a b E N t y.1 i)) K := by
      refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
      rw [Prod.dist_eq, dist_self]
      refine max_le (by positivity) ?_
      exact (lipschitzOnWith_pi fun i => (hEi i).add (hCi i)).dist_le_mul y hy z hz
    have e : auxDrift ψ ξ a b E N t = fun y : PS N =>
        ((y.2, fun i => localPairForce ψ a N y.1 i) : PS N) +
          ((0 : Cfg N), fun i => E t (y.1 i) + clipTerm ψ ξ a b E N t y.1 i) := by
      funext y
      simp only [auxDrift, Prod.mk_add_mk, add_zero]
      congr 1
      funext i
      simp only [Pi.add_apply, auxForce, add_assoc]
    rw [e]
    exact hL₀.add hG

end TerminalFieldCoulomb.Hierarchy
