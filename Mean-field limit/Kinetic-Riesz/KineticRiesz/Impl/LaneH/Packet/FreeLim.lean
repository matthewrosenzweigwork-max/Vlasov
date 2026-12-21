module

public import KineticRiesz.Impl.LaneH.Packet.Datum
public import KineticRiesz.Frozen.Shared.rieszForce
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Lane H checked helper: lem:packet P28 (part 1: the deterministic core of the free computation)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (lem:packet).
Node plan: Workers/H/notes/LEMPACKET_NODES.txt (e8dd0c12…), node P28. Source l.7634-7646: "For opposite signs, up to
simultaneous change of sign, `z = 2((1+t)e₁+(1-t)e₂) + O(r(1+t))`, `v = 2(e₁-e₂) + O(r)`, `v₁z₁ - v₂z₂ = 4(1+t)+4(1-t)+O(r(1+t))`.
Hence `|z| ≥ c(1+t)` for small `r` and the integrand is dominated by `C(1+t)^{-1-s}`. ... the free integral tends, as
`r → 0`, to `(1/4)∫_0^∞ 8 (8(1+t²))^{-(s+2)/2} dt > 0`."
* `packetB hd`: the bilinear form `B(v,w) = v₁w₁ - v₂w₂` (`= ⟪D v, w⟫`, `D = diag(1,-1,0,…)`);
* `packetB_limit`: at zero noise `B(2q, F_s(2p + 2t q)) = 8 / (8(1+t²))^{(s+2)/2}` (`p = e₁+e₂`, `q = e₁-e₂`);
* `integrableOn_packetLimit`, `packetConst_pos`: the limit integrand is integrable on `(0,∞)` with positive integral;
* `one_add_le_norm_block`, `abs_packetB_block_le`: for noise `a, b` of size `≤ 2r ≤ 1`, `|z| ≥ 1+t` and
  `|B(2q+b, F_s(z))| ≤ 8(1+t)^{-(1+s)}` (domination);
* `continuousAt_packetB_block`: continuity of the block integrand in the noise at zero (for the `r → 0` limit).
No frozen statement. -/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.Packet

open MeasureTheory Set Filter Topology KineticRiesz
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- `D = diag(1,-1,0,…)`. -/
@[expose] def packetD (hd : 2 ≤ d) : Pos d →L[ℝ] Pos d :=
  (EuclideanSpace.proj (⟨0, by omega⟩ : Fin d)).smulRight (EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) -
    (EuclideanSpace.proj (⟨1, by omega⟩ : Fin d)).smulRight (EuclideanSpace.single (⟨1, by omega⟩ : Fin d) (1 : ℝ))

/-- The bilinear form `B(v,w) = v₁w₁ - v₂w₂` of eq:anis's second moments. -/
@[expose] def packetB (hd : 2 ≤ d) : Pos d →L[ℝ] Pos d →L[ℝ] ℝ :=
  (innerSL ℝ).comp (packetD hd)

theorem fin01_ne (hd : 2 ≤ d) : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by
  simp [Fin.ext_iff]

theorem packetB_apply (hd : 2 ≤ d) (v w : Pos d) :
    packetB hd v w = v ⟨0, by omega⟩ * w ⟨0, by omega⟩ - v ⟨1, by omega⟩ * w ⟨1, by omega⟩ := by
  simp [packetB, packetD, EuclideanSpace.inner_single_left]

theorem packetD_qVec (hd : 2 ≤ d) : packetD hd (qVec hd) = pVec hd := by
  have h := fin01_ne hd
  ext j
  rcases eq_or_ne j ⟨0, by omega⟩ with rfl | h0
  · simp [packetD, qVec, pVec, h, h.symm]
  · rcases eq_or_ne j ⟨1, by omega⟩ with rfl | h1
    · simp [packetD, qVec, pVec, h, h.symm]
    · simp [packetD, qVec, pVec, h0, h1]

theorem inner_pVec_pVec (hd : 2 ≤ d) : ⟪pVec hd, pVec hd⟫ = 2 := by
  have h := fin01_ne hd
  rw [pVec, inner_add_left, inner_add_right, inner_add_right]
  simp only [EuclideanSpace.inner_single_left, PiLp.single_apply, h, h.symm, ite_true, ite_false, map_one]
  norm_num

theorem inner_qVec_qVec (hd : 2 ≤ d) : ⟪qVec hd, qVec hd⟫ = 2 := by
  have h := fin01_ne hd
  rw [qVec, inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [EuclideanSpace.inner_single_left, PiLp.single_apply, h, h.symm, ite_true, ite_false, map_one]
  norm_num

theorem inner_pVec_qVec (hd : 2 ≤ d) : ⟪pVec hd, qVec hd⟫ = 0 := by
  have h := fin01_ne hd
  rw [pVec, qVec, inner_add_left, inner_sub_right, inner_sub_right]
  simp only [EuclideanSpace.inner_single_left, PiLp.single_apply, h, h.symm, ite_true, ite_false, map_one]
  norm_num

/-- `‖α p + β q‖² = 2α² + 2β²`. -/
theorem norm_sq_pq (hd : 2 ≤ d) (α β : ℝ) : ‖α • pVec hd + β • qVec hd‖ ^ 2 = 2 * α ^ 2 + 2 * β ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_pVec_pVec,
    inner_qVec_qVec, inner_pVec_qVec, real_inner_comm (pVec hd) (qVec hd), RCLike.conj_to_real]
  ring

/-- The free relative position at zero noise, `z₀(t) = 2p + 2t q = 2((1+t)e₁ + (1-t)e₂)`. -/
@[expose] def zFree (hd : 2 ≤ d) (t : ℝ) : Pos d := (2 : ℝ) • pVec hd + (2 * t) • qVec hd

theorem norm_zFree_sq (hd : 2 ≤ d) (t : ℝ) : ‖zFree hd t‖ ^ 2 = 8 * (1 + t ^ 2) := by
  rw [zFree, norm_sq_pq]; ring

theorem norm_zFree (hd : 2 ≤ d) (t : ℝ) : ‖zFree hd t‖ = Real.sqrt (8 * (1 + t ^ 2)) := by
  rw [← norm_zFree_sq, Real.sqrt_sq (norm_nonneg _)]

theorem two_mul_one_add_le_norm_zFree (hd : 2 ≤ d) {t : ℝ} (ht : 0 ≤ t) : 2 * (1 + t) ≤ ‖zFree hd t‖ := by
  have h2 : (2 * (1 + t)) ^ 2 ≤ ‖zFree hd t‖ ^ 2 := by
    rw [norm_zFree_sq]; nlinarith [sq_nonneg (1 - t)]
  exact (pow_le_pow_iff_left₀ (by linarith) (norm_nonneg _) (by norm_num)).1 h2

theorem norm_rieszForce_eq {s : ℝ} {z : Pos d} (hz : z ≠ 0) : ‖rieszForce s z‖ = ‖z‖ ^ (-(s + 1)) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [rieszForce, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn _),
    show s + 2 = (s + 1) + 1 by ring, Real.rpow_add_one hn.ne', Real.rpow_neg hn.le]
  have : ‖z‖ ^ (s + 1) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
  field_simp

/-- The limit integrand (source l.7644-7646): `B(2q, F_s(z₀(t))) = 8 / (8(1+t²))^{(s+2)/2}`. -/
theorem packetB_limit (hd : 2 ≤ d) (s t : ℝ) :
    packetB hd ((2 : ℝ) • qVec hd) (rieszForce s (zFree hd t)) = 8 / (8 * (1 + t ^ 2)) ^ ((s + 2) / 2) := by
  have hpos : 0 < 8 * (1 + t ^ 2) := by positivity
  have hnorm : ‖zFree hd t‖ ^ (s + 2) = (8 * (1 + t ^ 2)) ^ ((s + 2) / 2) := by
    rw [norm_zFree, Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le]; ring_nf
  have hin : ⟪pVec hd, zFree hd t⟫ = 4 := by
    rw [zFree, inner_add_right, inner_smul_right, inner_smul_right, inner_pVec_pVec, inner_pVec_qVec]; ring
  rw [packetB, ContinuousLinearMap.comp_apply, map_smul, packetD_qVec, rieszForce, hnorm]
  simp only [innerSL_apply_apply, inner_smul_right, inner_smul_left, hin, RCLike.conj_to_real]
  field_simp
  ring

/-- The limit integrand `8 / (8(1+t²))^{(s+2)/2}`. -/
@[expose] def packetLimit (s t : ℝ) : ℝ := 8 / (8 * (1 + t ^ 2)) ^ ((s + 2) / 2)

theorem packetLimit_pos (s t : ℝ) : 0 < packetLimit s t := by
  unfold packetLimit
  exact div_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)

theorem packetLimit_le {s : ℝ} (hs : 0 < s) (t : ℝ) : packetLimit s t ≤ 8 * (1 + t ^ 2)⁻¹ := by
  unfold packetLimit
  have h1 : 1 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have h8 : (1 + t ^ 2) ≤ (8 * (1 + t ^ 2)) ^ ((s + 2) / 2) := by
    calc (1 + t ^ 2) = (1 + t ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 + t ^ 2) ^ ((s + 2) / 2) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ ≤ (8 * (1 + t ^ 2)) ^ ((s + 2) / 2) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) (by linarith)).2 h8) (by norm_num)

theorem continuous_packetLimit (s : ℝ) : Continuous (packetLimit s) := by
  unfold packetLimit
  refine continuous_const.div ?_ fun t => (Real.rpow_pos_of_pos (by positivity) _).ne'
  exact (continuous_const.mul (continuous_const.add (continuous_pow 2))).rpow_const
    fun t => Or.inl (ne_of_gt (by show (0 : ℝ) < 8 * (1 + t ^ 2); positivity))

theorem integrable_packetLimit {s : ℝ} (hs : 0 < s) : Integrable (packetLimit s) := by
  refine (integrable_inv_one_add_sq.const_mul 8).mono' (continuous_packetLimit s).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (packetLimit_pos s t)]
  exact packetLimit_le hs t

/-- The constant `c_* = (1/4) ∫_0^∞ 8 (8(1+t²))^{-(s+2)/2} dt` is positive (source l.7645-7646). -/
theorem packetConst_pos {s : ℝ} (hs : 0 < s) : 0 < (1 / 4) * ∫ t in Ioi (0 : ℝ), packetLimit s t := by
  refine mul_pos (by norm_num) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun t => (packetLimit_pos s t).le)
    (integrable_packetLimit hs).integrableOn]
  have : Function.support (packetLimit s) = univ :=
    Function.support_eq_univ fun t => (packetLimit_pos s t).ne'
  rw [this, univ_inter, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- The opposite-sign block: relative position `z₀(t) + a + t b` with noise differences `a, b`. -/
@[expose] def zBlock (hd : 2 ≤ d) (t : ℝ) (a b : Pos d) : Pos d := zFree hd t + (a + t • b)

theorem one_add_le_norm_block (hd : 2 ≤ d) {t r : ℝ} (ht : 0 ≤ t) (hr : r ≤ 1 / 2) {a b : Pos d}
    (ha : ‖a‖ ≤ 2 * r) (hb : ‖b‖ ≤ 2 * r) : 1 + t ≤ ‖zBlock hd t a b‖ := by
  have h1 := two_mul_one_add_le_norm_zFree hd ht
  have h2 : ‖a + t • b‖ ≤ 1 + t := by
    calc ‖a + t • b‖ ≤ ‖a‖ + ‖t • b‖ := norm_add_le _ _
      _ = ‖a‖ + t * ‖b‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
      _ ≤ 1 + t * 1 := by gcongr <;> linarith
      _ = 1 + t := by ring
  have h3 : ‖zFree hd t‖ - ‖a + t • b‖ ≤ ‖zBlock hd t a b‖ := by
    have := norm_sub_norm_le (zFree hd t) (-(a + t • b))
    rw [norm_neg, sub_neg_eq_add] at this
    exact this
  linarith

theorem abs_apply_le_norm (v : Pos d) (i : Fin d) : |v i| ≤ ‖v‖ := by
  have h := PiLp.norm_apply_le v i
  rwa [Real.norm_eq_abs] at h

theorem abs_packetB_le (hd : 2 ≤ d) (v w : Pos d) : |packetB hd v w| ≤ 2 * (‖v‖ * ‖w‖) := by
  rw [packetB_apply]
  have h0 := abs_apply_le_norm v ⟨0, by omega⟩
  have h1 := abs_apply_le_norm v ⟨1, by omega⟩
  have h0' := abs_apply_le_norm w ⟨0, by omega⟩
  have h1' := abs_apply_le_norm w ⟨1, by omega⟩
  calc |v ⟨0, by omega⟩ * w ⟨0, by omega⟩ - v ⟨1, by omega⟩ * w ⟨1, by omega⟩|
      ≤ |v ⟨0, by omega⟩| * |w ⟨0, by omega⟩| + |v ⟨1, by omega⟩| * |w ⟨1, by omega⟩| := by
        rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    _ ≤ ‖v‖ * ‖w‖ + ‖v‖ * ‖w‖ := by
        gcongr
    _ = 2 * (‖v‖ * ‖w‖) := by ring

theorem norm_two_qVec_le (hd : 2 ≤ d) : ‖(2 : ℝ) • qVec hd‖ ≤ 3 := by
  have h : ‖(2 : ℝ) • qVec hd‖ ^ 2 ≤ 3 ^ 2 := by
    have := norm_sq_pq hd 0 2
    rw [zero_smul, zero_add] at this
    rw [this]; norm_num
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 h

/-- Domination of the opposite-sign block integrand (source l.7642-7643): `|B(2q+b, F_s(z))| ≤ 8(1+t)^{-(1+s)}`. -/
theorem abs_packetB_block_le (hd : 2 ≤ d) {s t r : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hr : r ≤ 1 / 2)
    {a b : Pos d} (ha : ‖a‖ ≤ 2 * r) (hb : ‖b‖ ≤ 2 * r) :
    |packetB hd ((2 : ℝ) • qVec hd + b) (rieszForce s (zBlock hd t a b))| ≤ 8 * (1 + t) ^ (-(1 + s)) := by
  have hz := one_add_le_norm_block hd ht hr ha hb
  have h1t : 0 < 1 + t := by linarith
  have hz0 : zBlock hd t a b ≠ 0 := norm_pos_iff.1 (h1t.trans_le hz)
  have hv : ‖(2 : ℝ) • qVec hd + b‖ ≤ 4 := by
    calc ‖(2 : ℝ) • qVec hd + b‖ ≤ ‖(2 : ℝ) • qVec hd‖ + ‖b‖ := norm_add_le _ _
      _ ≤ 3 + 1 := by gcongr; exacts [norm_two_qVec_le hd, by linarith]
      _ = 4 := by norm_num
  have hF : ‖rieszForce s (zBlock hd t a b)‖ ≤ (1 + t) ^ (-(1 + s)) := by
    rw [norm_rieszForce_eq hz0, show -(s + 1) = -(1 + s) by ring]
    exact Real.rpow_le_rpow_of_nonpos h1t hz (by linarith)
  calc |packetB hd ((2 : ℝ) • qVec hd + b) (rieszForce s (zBlock hd t a b))|
      ≤ 2 * (‖(2 : ℝ) • qVec hd + b‖ * ‖rieszForce s (zBlock hd t a b)‖) := abs_packetB_le hd _ _
    _ ≤ 2 * (4 * (1 + t) ^ (-(1 + s))) := by
        gcongr
    _ = 8 * (1 + t) ^ (-(1 + s)) := by ring

theorem continuousAt_rieszForce {s : ℝ} {z : Pos d} (hz : z ≠ 0) : ContinuousAt (rieszForce s) z := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  show ContinuousAt (fun x : Pos d => (‖x‖ ^ (s + 2))⁻¹ • x) z
  refine ContinuousAt.smul (f := fun x : Pos d => (‖x‖ ^ (s + 2))⁻¹) (g := fun x : Pos d => x) ?_
    continuousAt_id
  refine ContinuousAt.inv₀ ?_ (Real.rpow_pos_of_pos (norm_pos_iff.2 hz) _).ne'
  exact continuous_norm.continuousAt.rpow_const (Or.inl hn)

/-- Continuity of the block integrand in the noise `(a,b)` at `0` (for the `r → 0` limit). -/
theorem continuousAt_packetB_block (hd : 2 ≤ d) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousAt (fun ab : Pos d × Pos d =>
      packetB hd ((2 : ℝ) • qVec hd + ab.2) (rieszForce s (zBlock hd t ab.1 ab.2))) (0, 0) := by
  have hz0 : zBlock hd t 0 0 ≠ 0 := by
    have := one_add_le_norm_block hd ht (r := 0) (by norm_num) (a := 0) (b := 0) (by simp) (by simp)
    exact norm_pos_iff.1 (by linarith)
  have hzc : Continuous (fun ab : Pos d × Pos d => zBlock hd t ab.1 ab.2) := by
    unfold zBlock; fun_prop
  have hF : ContinuousAt (fun ab : Pos d × Pos d => rieszForce s (zBlock hd t ab.1 ab.2)) (0, 0) :=
    ContinuousAt.comp (f := fun ab : Pos d × Pos d => zBlock hd t ab.1 ab.2) (x := ((0 : Pos d), (0 : Pos d)))
      (continuousAt_rieszForce hz0) hzc.continuousAt
  have hv : Continuous (fun ab : Pos d × Pos d => (2 : ℝ) • qVec hd + ab.2) := by fun_prop
  have hB : Continuous (fun p : Pos d × Pos d => packetB hd p.1 p.2) := (packetB hd).continuous₂
  exact ContinuousAt.comp (g := fun p : Pos d × Pos d => packetB hd p.1 p.2)
    (f := fun ab : Pos d × Pos d => ((2 : ℝ) • qVec hd + ab.2, rieszForce s (zBlock hd t ab.1 ab.2)))
    (x := ((0 : Pos d), (0 : Pos d))) hB.continuousAt (hv.continuousAt.prodMk hF)

theorem packetB_block_zero (hd : 2 ≤ d) (s t : ℝ) :
    packetB hd ((2 : ℝ) • qVec hd + 0) (rieszForce s (zBlock hd t 0 0)) = packetLimit s t := by
  rw [add_zero, zBlock, smul_zero, add_zero, add_zero, packetB_limit]; rfl

end KineticRiesz.Impl.LaneH.Packet
