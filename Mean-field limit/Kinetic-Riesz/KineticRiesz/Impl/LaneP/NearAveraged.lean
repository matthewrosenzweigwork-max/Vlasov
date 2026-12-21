module

public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Impl.LaneN.Packet.Section0
public import KineticRiesz.Impl.LaneN.Packet.Section0b
public import KineticRiesz.Impl.LaneN.Packet.TL1BoundS0
public import KineticRiesz.Impl.LaneM.Packet.NearSup
public import KineticRiesz.Impl.LaneP.IbpCompS0
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # lem:packet S-B4 `near_averaged` (lane P, Sonnet 5.5), source l.7540-7559
Statement of record: Workers/H/notes/P12_P16_SPLIT.txt (current), item S-B4, section-0 conventions (`CkB`, `Bent`, `Tmap`, `pdList`, `nearPart`).
For `H := g₁ ⋆ b`, i.e. `H x = ∫ y, nearPart s r y * b (x - y)` with `g₁ = cut r * g_s` and `b` of class `C^k` (qualitative smoothness only) bounded by `β`, and
`Z`, `A`, `B` as in S-B2 (`Z` of class `C^(k+1)`, `B x` the two-sided inverse of `fderiv ℝ Z x`, `A` of class `C^k` vanishing off `closedBall 0 R0`,
`CkB k K A`, every entry `Bent B l i` in `CkB k (K / r)`), `k ∈ {1,2}`:
  `|∫ A ξ * (∂_{i_1} ⋯ ∂_{i_k} H)(Z ξ) dξ| ≤ C (1 + K)^(k+1) β r^(d - s - k)`, with `C` depending only on `(d, s, k, R0)`,
and the integrand is integrable (so the Bochner integral is genuine).
Proof: `H` is `C^k` (`contDiff_nearConv`: localise `b` with a bump, then `HasCompactSupport.contDiff_convolution_right`); integrate by parts (S-B2, `IbpCompS0.ibp_composition`);
`‖H‖_∞ ≤ K₁ β r^(d-s)` (S-A1, `LaneM.Packet.near_sup`); `‖T_{i_k}⋯T_{i_1} A‖_{L¹} ≤ C (1+K)^(k+1) r^(-k)` (S-B3, `LaneN.Packet.T_L1_bound`, S0 form).
No quantitative smoothness of `b` enters; no hypothesis beyond the plan's. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneP.NearAveraged

open MeasureTheory Metric Set Filter Topology KineticRiesz KineticRiesz.Impl.LaneN.Packet
  KineticRiesz.Impl.LaneD.RegularAvg
open scoped Convolution

variable {d : ℕ}

theorem nearPart_nonneg {s r : ℝ} (hs : 0 < s) (y : Pos d) : 0 ≤ nearPart s r y :=
  mul_nonneg (cut_nonneg r y) (KineticRiesz.Impl.LaneM.Packet.rieszPotential_nonneg hs y)

theorem nearPart_eq_zero {s r : ℝ} (hr : 0 < r) {y : Pos d} (hy : 2 * r ≤ ‖y‖) :
    nearPart s r y = 0 := by
  unfold nearPart
  rw [cut_eq_zero hr hy, zero_mul]

theorem integrable_nearPart {s r : ℝ} (hs : 0 < s) (hsd : s < d) (hr : 0 < r) :
    Integrable (nearPart s r : Pos d → ℝ) := by
  obtain ⟨K, -, hK⟩ := KineticRiesz.Impl.LaneM.Packet.near_sup (d := d) hs hsd
  have h0 := (hK r hr 1 (fun _ => (1 : ℝ)) measurable_const (fun _ => by simp) 0).1
  have h : Integrable (fun y : Pos d => cut r y * rieszPotential s y) := by simpa using h0
  exact h

/-- `H = g₁ ⋆ b` is `C^n` whenever `b` is `C^n` (no bound on `b` enters). -/
theorem contDiff_nearConv {s r : ℝ} (hs : 0 < s) (hsd : s < d) (hr : 0 < r) {n : ℕ} {b : Pos d → ℝ}
    (hb : ContDiff ℝ n b) :
    ContDiff ℝ n (fun x : Pos d => ∫ y, nearPart s r y * b (x - y)) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  have hloc : LocallyIntegrable (nearPart s r : Pos d → ℝ) volume :=
    (integrable_nearPart hs hsd hr).locallyIntegrable
  let χ : ContDiffBump (0 : Pos d) :=
    ⟨‖x₀‖ + 2 * r + 1, ‖x₀‖ + 2 * r + 2, by positivity, by linarith⟩
  have hb' : ContDiff ℝ (n : ℕ∞) (fun t => χ t * b t) :=
    χ.contDiff.mul (by exact_mod_cast hb)
  have hc' : HasCompactSupport (fun t => χ t * b t) := χ.hasCompactSupport.mul_right
  have hconv := hc'.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hloc hb'
  have hconv' : ContDiffAt ℝ n (nearPart s r ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      (fun t => χ t * b t)) x₀ := by
    exact_mod_cast hconv.contDiffAt
  refine hconv'.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
  rw [convolution_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [ContinuousLinearMap.mul_apply']
  by_cases hy : 2 * r ≤ ‖y‖
  · rw [nearPart_eq_zero hr hy]; simp
  · have hy := not_le.1 hy
    have hxx : ‖x‖ < ‖x₀‖ + 1 := by
      have h1 := norm_sub_norm_le x x₀
      rw [mem_ball_iff_norm] at hx
      linarith
    have hone : χ (x - y) = 1 := by
      refine χ.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff]
      have := norm_sub_le x y
      show ‖x - y‖ ≤ ‖x₀‖ + 2 * r + 1
      linarith
    rw [hone, one_mul]

/-- `‖H‖_∞ ≤ K₁ β r^(d-s)` pointwise (S-A1). -/
theorem abs_nearConv_le {s r : ℝ} (hs : 0 < s) {K₁ β : ℝ} {b : Pos d → ℝ}
    (hnear : ∀ x : Pos d,
      Integrable (fun y => cut r y * rieszPotential s y * |b (x - y)|) ∧
        ∫ y, cut r y * rieszPotential s y * |b (x - y)| ≤ K₁ * β * r ^ ((d : ℝ) - s))
    (x : Pos d) :
    |∫ y, nearPart s r y * b (x - y)| ≤ K₁ * β * r ^ ((d : ℝ) - s) := by
  have e : (fun y : Pos d => ‖nearPart s r y * b (x - y)‖) =
      fun y => cut r y * rieszPotential s y * |b (x - y)| := by
    funext y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (nearPart_nonneg hs y)]
    rfl
  have h1 := norm_integral_le_integral_norm (μ := (volume : Measure (Pos d)))
    (fun y => nearPart s r y * b (x - y))
  rw [e, Real.norm_eq_abs] at h1
  exact h1.trans (hnear x).2


/-- **S-B4 `near_averaged`** (source l.7540-7559).  `C` depends only on `(d, s, k, R0)`. -/
theorem near_averaged {s : ℝ} (hs : 0 < s) (hsd : s < d) {k : ℕ} (hk : k = 1 ∨ k = 2)
    (R0 : ℝ) (hR0 : 0 ≤ R0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ K β : ℝ, ∀ b : Pos d → ℝ,
      ContDiff ℝ k b → (∀ x, |b x| ≤ β) →
      ∀ (Z : Pos d → Pos d) (B : Pos d → Pos d →L[ℝ] Pos d),
        ContDiff ℝ ((k : WithTop ℕ∞) + 1) Z →
        (∀ x, (fderiv ℝ Z x).comp (B x) = 1) → (∀ x, (B x).comp (fderiv ℝ Z x) = 1) →
        ∀ A : Pos d → ℝ, CkB k K A → (∀ ξ : Pos d, R0 < ‖ξ‖ → A ξ = 0) →
        (∀ l i : Fin d, CkB k (K / r) (Bent B l i)) →
        ∀ i : Fin k → Fin d,
          Integrable (fun ξ => A ξ *
            pdList (List.ofFn i) (fun x => ∫ y, nearPart s r y * b (x - y)) (Z ξ)) ∧
          |∫ ξ, A ξ * pdList (List.ofFn i) (fun x => ∫ y, nearPart s r y * b (x - y)) (Z ξ)| ≤
            C * (1 + K) ^ (k + 1) * β * r ^ ((d : ℝ) - s - k) := by
  obtain ⟨K₁, hK₁, hnear⟩ := KineticRiesz.Impl.LaneM.Packet.near_sup (d := d) hs hsd
  have hT := KineticRiesz.Impl.LaneN.Packet.T_L1_bound (d := d) k hk R0 hR0
  obtain ⟨-, -, hT⟩ := hT
  set Ce : ℝ := ((d : ℝ) * 2 ^ k) ^ k * (volume (closedBall (0 : Pos d) R0)).toReal with hCe
  have hCe0 : 0 ≤ Ce :=
    mul_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg d) (pow_nonneg (by norm_num) k)) k)
      ENNReal.toReal_nonneg
  refine ⟨K₁ * Ce, mul_nonneg hK₁ hCe0, ?_⟩
  intro r hr K β b hb hbβ Z B hZ hB1 hB2 A hA hAs hBk i
  have hK : 0 ≤ K := le_trans (norm_nonneg _) (hA.2 0 (Nat.zero_le k) 0)
  set H : Pos d → ℝ := fun x => ∫ y, nearPart s r y * b (x - y) with hHdef
  have hH : ContDiff ℝ k H := contDiff_nearConv hs hsd hr hb
  have hAc : HasCompactSupport A :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) R0) (fun x hx =>
      hAs x (not_le.1 (fun h => hx (mem_closedBall_zero_iff.2 h))))
  obtain ⟨I1, -, E⟩ := KineticRiesz.Impl.LaneP.IbpCompS0.ibp_composition (k := k) hZ hB1 hB2
    hA.1 hAc hH i
  refine ⟨I1, ?_⟩
  obtain ⟨hFint, hFl⟩ := hT r hr K A B hA hAs hBk (List.ofFn i) (List.length_ofFn)
  set F : Pos d → ℝ := (List.ofFn i).foldl (fun F j => Tmap B j F) A with hF
  -- pointwise bound on `H`
  have hHb : ∀ x, |H x| ≤ K₁ * β * r ^ ((d : ℝ) - s) := fun x =>
    abs_nearConv_le hs (fun x => hnear r hr β b hb.continuous.measurable hbβ x) x
  -- the L¹ norm of `F`
  have hL1 : ∫ ξ, ‖F ξ‖ ≤ Ce * (1 + K) ^ (k + 1) * r ^ (-(k : ℤ)) := by
    rw [integral_norm_eq_lintegral_enorm hFint.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (mul_nonneg hCe0 (pow_nonneg (by linarith) _)) (zpow_nonneg hr.le _)) hFl
  have hM0 : 0 ≤ K₁ * β * r ^ ((d : ℝ) - s) := by
    have hβ : 0 ≤ β := (abs_nonneg _).trans (hbβ 0)
    exact mul_nonneg (mul_nonneg hK₁ hβ) (Real.rpow_nonneg hr.le _)
  rw [E]
  have hJ : |∫ ξ, F ξ * H (Z ξ)| ≤ K₁ * β * r ^ ((d : ℝ) - s) * ∫ ξ, ‖F ξ‖ := by
    calc |∫ ξ, F ξ * H (Z ξ)| = ‖∫ ξ, F ξ * H (Z ξ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ξ, ‖F ξ * H (Z ξ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ, ‖F ξ‖ * (K₁ * β * r ^ ((d : ℝ) - s)) :=
          integral_mono_of_nonneg (ae_of_all _ fun ξ => norm_nonneg _)
            (hFint.norm.mul_const _) (ae_of_all _ fun ξ => by
              show ‖F ξ * H (Z ξ)‖ ≤ ‖F ξ‖ * (K₁ * β * r ^ ((d : ℝ) - s))
              rw [norm_mul, Real.norm_eq_abs (H (Z ξ))]
              exact mul_le_mul_of_nonneg_left (hHb _) (norm_nonneg _))
      _ = K₁ * β * r ^ ((d : ℝ) - s) * ∫ ξ, ‖F ξ‖ := by
          rw [integral_mul_const, mul_comm]
  have hrp : r ^ (-(k : ℤ)) * r ^ ((d : ℝ) - s) = r ^ ((d : ℝ) - s - k) := by
    rw [← Real.rpow_intCast, ← Real.rpow_add hr]
    congr 1
    push_cast
    ring
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  calc |∫ ξ, F ξ * H (Z ξ)| ≤ K₁ * β * r ^ ((d : ℝ) - s) * ∫ ξ, ‖F ξ‖ := hJ
    _ ≤ K₁ * β * r ^ ((d : ℝ) - s) * (Ce * (1 + K) ^ (k + 1) * r ^ (-(k : ℤ))) :=
        mul_le_mul_of_nonneg_left hL1 hM0
    _ = K₁ * Ce * (1 + K) ^ (k + 1) * β * (r ^ (-(k : ℤ)) * r ^ ((d : ℝ) - s)) := by ring
    _ = K₁ * Ce * (1 + K) ^ (k + 1) * β * r ^ ((d : ℝ) - s - k) := by rw [hrp]

end KineticRiesz.Impl.LaneP.NearAveraged

end
