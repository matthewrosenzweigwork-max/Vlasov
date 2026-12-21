module

public import KineticRiesz.Impl.LaneD.PairUnique

/-!
# th:failure (i), I1-pos step L2 (part of Fi4): `N`-scaling of the central pair phase (`s > 0`)

Author: worker-D. Reviewer: worker-B. Plan: Workers/D/I1POS_PLAN.txt (L2); route PRD-55 (L2 is
route-independent). Consumer: the I1-pos assembly (Fi4, L6): the law of
`(N^{1/s} y(0), y'(0))` does not depend on `N` (source l.5978-5979, 6012-6013: "in the variables
`(N^{1/s} y, y')`"), and equals the law of one fixed map `centralOne`.

Scaling (`κ = 2^{-s-1} λ / N`, l.5838): if `w` is the `N = 1` pair orbit then
`t ↦ (N^{-1/s} x(N^{1/s} t), v(N^{1/s} t))` is the pair orbit at `N` with the same parameters
(`r₀ ∝ N^{-1/s}`, `v₀` and `η` are `N`-free, `τ ∝ N^{-1/s}`; l.5852-5853).

* `rieszForce_smul`: `K_s(a x) = a^{-(s+1)} K_s(x)` for `a > 0`;
* `isGroupOrbit_scale`, `isPairOrbit_scale`: the scaled orbit;
* `scaled_eq`: the scaled central phase at `N` is the central phase at `N = 1`;
* `centralOne`, `centralScaled_ae_eq`, `map_centralScaled_eq`: for every `Ψ` with the a.e. spec of
  I1-pos, the scaled central phase is a.e. `centralOne`, so its law is `μ.map centralOne`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.PairScale

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneD.PairUnique

/-- Homogeneity of the Riesz force: `K_s(a x) = a^{-(s+1)} K_s(x)` for `a > 0`. -/
theorem rieszForce_smul {d : ℕ} {s a : ℝ} (ha : 0 < a) (x : Pos d) :
    rieszForce s (a • x) = a ^ (-(s + 1)) • rieszForce s x := by
  unfold rieszForce
  rw [norm_smul, Real.norm_of_nonneg ha.le, Real.mul_rpow ha.le (norm_nonneg _), mul_inv,
    smul_smul, smul_smul]
  congr 1
  have h : a ^ (-(s + 1)) = (a ^ (s + 2))⁻¹ * a := by
    rw [show -(s + 1) = (1 : ℝ) - (s + 2) by ring, Real.rpow_sub ha, Real.rpow_one]
    field_simp
  rw [h]
  ring

/-- The scaled group motion: positions `σ⁻¹ x(σ t)`, velocities `v(σ t)`. -/
@[expose] def pairScale {d m : ℕ} (σ : ℝ) (w : ℝ → Config d m) : ℝ → Config d m :=
  fun t i => (σ⁻¹ • (w (σ * t) i).1, (w (σ * t) i).2)

theorem scale_const {s σ c : ℝ} (hσ : 0 < σ) :
    c * σ ^ (-s) * σ⁻¹ ^ (-(s + 1)) = σ * c := by
  rw [Real.inv_rpow hσ.le, Real.rpow_neg hσ.le (s + 1), inv_inv, mul_assoc,
    ← Real.rpow_add hσ, show -s + (s + 1) = (1 : ℝ) by ring, Real.rpow_one, mul_comm]

/-- The scaled motion of a group orbit with coupling `c` is a group orbit with coupling
`c σ^{-s}`. -/
theorem isGroupOrbit_scale {d m : ℕ} {s c σ : ℝ} (hσ : 0 < σ) {w : ℝ → Config d m}
    (hw : IsGroupOrbit s c w) : IsGroupOrbit s (c * σ ^ (-s)) (pairScale σ w) := by
  refine ⟨fun t i j hij h => hw.1 (σ * t) i j hij
    (smul_right_injective (Pos d) (inv_ne_zero hσ.ne') h), fun t => ?_⟩
  rw [hasDerivAt_pi]
  intro i
  have hi : HasDerivAt (fun u => w (σ * u) i) (σ • pairField c (rieszForce s) (w (σ * t)) i) t := by
    have h1 := hasDerivAt_pi.1 (hw.2 (σ * t)) i
    have h2 : HasDerivAt (fun u : ℝ => σ * u) σ t := by
      simpa using (hasDerivAt_id t).const_mul σ
    exact h1.scomp t h2
  have hx := ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt t hi).const_smul
    σ⁻¹
  have hv := (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivAt t hi
  refine HasDerivAt.congr_deriv (hx.prodMk hv) ?_
  simp only [pairField, pairScale, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Prod.smul_fst, Prod.smul_snd]
  refine Prod.ext ?_ ?_
  · simp [smul_smul, inv_mul_cancel₀ hσ.ne']
  · simp only [← smul_sub, rieszForce_smul (inv_pos.2 hσ), ← Finset.smul_sum, smul_smul]
    rw [scale_const hσ]

/-- `r₀` at `N` is `N^{-1/s}` times `r₀` at `N = 1` (`s > 0`). -/
theorem pairR0_scale {s lam : ℝ} {N : ℕ} (hs : 0 < s) (hlam : 0 ≤ lam) (hN : 1 ≤ N) {p e : ℝ}
    (he : 0 ≤ e) :
    pairR0 s lam N p e = ((N : ℝ) ^ (1 / s))⁻¹ * pairR0 s lam 1 p e := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hx : 0 ≤ 2 * pairKappa s lam 1 / (s * p ^ 2 * e) := by
    unfold pairKappa
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (-s - 1) := (Real.rpow_pos_of_pos two_pos _).le
    positivity
  have hk : 2 * pairKappa s lam N / (s * p ^ 2 * e) = 2 * pairKappa s lam 1 / (s * p ^ 2 * e) / N := by
    unfold pairKappa
    push_cast
    ring
  simp only [pairR0, hs.ne', ↓reduceIte]
  rw [hk, Real.div_rpow hx hN'.le]
  ring

/-- The scaled `N = 1` pair orbit is the pair orbit at `N` with the same parameters (`s > 0`). -/
theorem isPairOrbit_scale {d : ℕ} {s lam : ℝ} {N : ℕ} (hs : 0 < s) (hlam : 0 ≤ lam) (hN : 1 ≤ N)
    {k : PairParam d} (hk : IsPairParamDomain s k) {w : ℝ → Config d 2}
    (hw : IsPairOrbit s lam 1 k w) : IsPairOrbit s lam N k (pairScale ((N : ℝ) ^ (1 / s)) w) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hσ : 0 < (N : ℝ) ^ (1 / s) := Real.rpow_pos_of_pos hN' _
  have hc : lam / ((1 : ℕ) : ℝ) * ((N : ℝ) ^ (1 / s)) ^ (-s) = lam / N := by
    rw [← Real.rpow_mul hN'.le, show 1 / s * -s = (-1 : ℝ) by field_simp, Real.rpow_neg_one]
    push_cast
    ring
  have he : 0 ≤ k.2.1 := (hk.2.1 hs).1.le
  refine ⟨hc ▸ isGroupOrbit_scale hσ hw.1, ?_⟩
  have hτ : (N : ℝ) ^ (1 / s) * pairTau s lam N k.1 k.2.1 k.2.2.2.2 =
      pairTau s lam 1 k.1 k.2.1 k.2.2.2.2 := by
    simp only [pairTau, hs.ne', ↓reduceIte]
    rw [pairR0_scale hs hlam hN he]
    field_simp
  have hv : pairV0 s lam N k.1 k.2.1 = pairV0 s lam 1 k.1 k.2.1 := by
    simp [pairV0, hs.ne']
  funext i
  simp only [pairScale, hτ, hw.2, pairConfig, hv, pairR0_scale hs hlam hN he]
  fin_cases i <;> simp [smul_smul, smul_neg]

/-- The scaled central phase at `N` equals the central phase at `N = 1` (same `q`; `s > 0`). -/
theorem scaled_eq {d : ℕ} {s lam : ℝ} {N : ℕ} (hs : 0 < s) (hlam : 0 ≤ lam) (hN : 1 ≤ N)
    {q : ℝ × Pos d × Pos d × ℝ} {z z₁ : Config d 2}
    (h : ∃ k : PairParam d, IsPairParamDomain s k ∧ k.1 = q.1 ∧ pairNMinus s k = q.2.1 ∧
      pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧ ∃ w, IsPairOrbit s lam N k w ∧ w 0 = z)
    (h₁ : ∃ k : PairParam d, IsPairParamDomain s k ∧ k.1 = q.1 ∧ pairNMinus s k = q.2.1 ∧
      pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧ ∃ w, IsPairOrbit s lam 1 k w ∧ w 0 = z₁) :
    (((N : ℝ) ^ (1 / s)) • (z 0).1, (z 0).2) = z₁ 0 := by
  obtain ⟨k, hk, h1, hm, hp, hu, w, hw, rfl⟩ := h₁
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hσ : 0 < (N : ℝ) ^ (1 / s) := Real.rpow_pos_of_pos hN' _
  have hz : z = pairScale ((N : ℝ) ^ (1 / s)) w 0 :=
    spec_eq hs.le h ⟨k, hk, h1, hm, hp, hu, _, isPairOrbit_scale hs hlam hN hk hw, rfl⟩
  subst hz
  simp [pairScale, smul_smul, mul_inv_cancel₀ (Real.rpow_pos_of_pos hN' s⁻¹).ne']

open Classical in
/-- The central phase at `N = 1` (member `0`), chosen from the spec when it holds. -/
@[expose] def centralOne (d : ℕ) (s lam : ℝ) (q : ℝ × Pos d × Pos d × ℝ) : Phase d :=
  if h : ∃ z : Config d 2, ∃ k : PairParam d, IsPairParamDomain s k ∧ k.1 = q.1 ∧
      pairNMinus s k = q.2.1 ∧ pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
      ∃ w, IsPairOrbit s lam 1 k w ∧ w 0 = z then (Classical.choose h) 0 else 0

/-- For every `Ψ` with the a.e. spec of I1-pos at `N`, the scaled central phase
`(N^{1/s} y(0), y'(0))` is a.e. equal to `centralOne` (`s > 0`). -/
theorem centralScaled_ae_eq {d : ℕ} {s lam : ℝ} {N : ℕ} (hs : 0 < s) (hlam : 0 < lam) (hN : 1 ≤ N)
    (μ : Measure (ℝ × Pos d × Pos d × ℝ)) (Ψ : ℝ × Pos d × Pos d × ℝ → Config d 2)
    (h : ∀ᵐ q ∂μ, ∃ k : PairParam d, IsPairParamDomain s k ∧ k.1 = q.1 ∧ pairNMinus s k = q.2.1 ∧
      pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧ ∃ w, IsPairOrbit s lam N k w ∧ w 0 = Ψ q) :
    (fun q => (((N : ℝ) ^ (1 / s)) • (Ψ q 0).1, (Ψ q 0).2)) =ᵐ[μ] centralOne d s lam := by
  filter_upwards [h] with q hq
  obtain ⟨k, hk, h1, hm, hp, hu, -⟩ := id hq
  obtain ⟨w, hw⟩ := exists_isPairOrbit hs.le hlam one_pos k hk
  have hex : ∃ z : Config d 2, ∃ k : PairParam d, IsPairParamDomain s k ∧ k.1 = q.1 ∧
      pairNMinus s k = q.2.1 ∧ pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
      ∃ w, IsPairOrbit s lam 1 k w ∧ w 0 = z :=
    ⟨w 0, k, hk, h1, hm, hp, hu, w, hw, rfl⟩
  simp only [centralOne, hex, ↓reduceDIte]
  exact scaled_eq hs hlam.le hN hq (Classical.choose_spec hex)

/-- The law of the scaled central phase is the law of `centralOne`, for every `N ≥ 1` and every
`Ψ` with the a.e. spec (`s > 0`). -/
theorem map_centralScaled_eq {d : ℕ} {s lam : ℝ} {N : ℕ} (hs : 0 < s) (hlam : 0 < lam)
    (hN : 1 ≤ N) (μ : Measure (ℝ × Pos d × Pos d × ℝ)) (Ψ : ℝ × Pos d × Pos d × ℝ → Config d 2)
    (h : ∀ᵐ q ∂μ, ∃ k : PairParam d, IsPairParamDomain s k ∧ k.1 = q.1 ∧ pairNMinus s k = q.2.1 ∧
      pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧ ∃ w, IsPairOrbit s lam N k w ∧ w 0 = Ψ q) :
    μ.map (fun q => (((N : ℝ) ^ (1 / s)) • (Ψ q 0).1, (Ψ q 0).2)) = μ.map (centralOne d s lam) :=
  Measure.map_congr (centralScaled_ae_eq hs hlam hN μ Ψ h)

end KineticRiesz.Impl.LaneD.PairScale
