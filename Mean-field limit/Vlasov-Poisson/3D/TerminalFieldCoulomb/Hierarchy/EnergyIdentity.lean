import Mathlib
import HRS.Stochastic.Ito
import TerminalFieldCoulomb.Existence.EnergyCalc
import TerminalFieldCoulomb.Hierarchy.AuxDynamics
import TerminalFieldCoulomb.Potential.ZetaRegularized

/-!
# The energy identity up to exit (supporting estimate `energy_identity`, manuscript the corresponding source passage)

Source (the corresponding source passage). "For either local or full potential `G` put
`H = N⁻¹ ∑ᵢ |Vᵢ|²/2 + N⁻² ∑_{i<j} G(Xᵢ - Xⱼ)`. Up to the first exit from an energy sublevel, Itô's
formula and oddness give
`dH = (3ν + N⁻¹ ∑ᵢ Vᵢ · Fᵢ) ds + dM`, `d⟨M⟩ = 2ν N⁻² ∑ᵢ |Vᵢ|² ds ≤ 4ν H ds / N`,
where `Fᵢ = E(s,Xᵢ) + cᵢ` in `eq:aux` and `Fᵢ = 0` in `eq:system`."

Formal content (exact source normalization `H`, not `N H`).
* `IsPairPotential G KG`: `G` is `C²` off `0` with `DG(x) = -⟪KG(x), ·⟫` and `KG` odd. Instances:
  the local pair `(g_L, K_L)` (`isPairPotential_local`) and the full pair `(g, K)`
  (`isPairPotential_full`).
* `pairEnergy G N y` = the source `H`; `forceDrift KG N F` = the drift
  `(v, N⁻¹ ∑_{j≠i} KG(xᵢ - xⱼ) + Fᵢ)`; `auxDrift_eq_forceDrift` (`F = E + c`) and
  `drift_eq_forceDrift` (`F = 0`, `eq:system`).
* `generator_pairEnergy`: `DH[drift] + ½ ∑ₖ D²H[σₖ, σₖ] = 3ν + N⁻¹ ∑ᵢ ⟪vᵢ, Fᵢ⟫` on the
  collision-free set (Itô drift; oddness of `KG`).
* `sum_sq_fderiv_pairEnergy_noise`: `∑ₖ (DH[σₖ])² = 2ν N⁻² ∑ᵢ |vᵢ|²` (quadratic-variation
  density), and `qv_le` : `≤ 4ν H / N` when `G ≥ 0` off `0`.
* `energy_identity`: Itô's formula for `H` along any Itô process with the additive noise of
  `eq:system`/`eq:aux` whose drift equals `forceDrift` while it stays in a compact subset of the
  collision-free set up to a stopping time (e.g. the exit time from an energy sublevel):
  `H(X_t) = H(X_0) + ∫₀ᵗ (3ν + N⁻¹ ∑ᵢ ⟪Vᵢ, Fᵢ⟫) ds + M_t`, with `M` the stopped local Itô integral
  of `k ↦ DH(X_s)[σₖ]`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence

/-- `G` is a pair potential with force `KG`: `C²` off the origin, `DG(x) = -⟪KG(x), ·⟫` there,
and `KG` odd. -/
structure IsPairPotential (G : Space → ℝ) (KG : Space → Space) : Prop where
  contDiffAt : ∀ x : Space, x ≠ 0 → ContDiffAt ℝ 2 G x
  hasFDerivAt : ∀ x : Space, x ≠ 0 → HasFDerivAt G (-(innerSL ℝ (KG x))) x
  odd : ∀ x, KG (-x) = -KG x

/-- The source energy `H = N⁻¹ ∑ᵢ |vᵢ|²/2 + N⁻² ∑_{i<j} G(xᵢ - xⱼ)` (the corresponding source passage). -/
noncomputable def pairEnergy (G : Space → ℝ) (N : ℕ) (y : PS N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, ‖y.2 i‖ ^ 2 / 2 + ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, G (y.1 i - y.1 j)

/-- The drift `(v, N⁻¹ ∑_{j≠i} KG(xᵢ - xⱼ) + F(s, y)ᵢ)`. -/
noncomputable def forceDrift (KG : Space → Space) (N : ℕ) (F : ℝ → PS N → Cfg N) :
    ℝ → PS N → PS N :=
  fun s y => (y.2, fun i => (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, KG (y.1 i - y.1 j) + F s y i)

variable {G : Space → ℝ} {KG : Space → Space} {N : ℕ}

/-! ### Instances -/

variable {ψ : Space → ℝ}

theorem isPairPotential_local (hψ : IsRadialMollifier ψ) {a : ℝ} (ha : 0 < a) :
    IsPairPotential (potentialLocal ψ a) (kernelLocal ψ a) where
  contDiffAt := fun x hx => by
    unfold potentialLocal coulombPotential
    exact ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).sub
      ((hψ.contDiff_potentialSmooth ha).contDiffAt.of_le
        (WithTop.coe_le_coe.2 le_top))
  hasFDerivAt := fun x hx => hψ.hasFDerivAt_potentialLocal ha hx
  odd := fun x => by
    unfold kernelLocal
    rw [kernelSmooth_neg_arg hψ]
    simp [coulombForce, norm_neg]
    abel

theorem isPairPotential_full : IsPairPotential coulombPotential coulombForce where
  contDiffAt := fun x hx => by
    unfold coulombPotential
    exact (contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)
  hasFDerivAt := fun x hx => hasFDerivAt_coulombPotential hx
  odd := fun x => by simp [coulombForce, norm_neg]

/-- `eq:aux` is the force drift with `KG = K_L` and `Fᵢ = E(s, xᵢ) + cᵢ`. -/
theorem auxDrift_eq_forceDrift (ξ : ℝ → ℝ) (a : ℝ) (b : ℝ → ℝ) (E : ℝ → Space → Space) :
    auxDrift ψ ξ a b E N = forceDrift (kernelLocal ψ a) N
      (fun s y i => E s (y.1 i) + clipTerm ψ ξ a b E N s y.1 i) := by
  funext s y
  simp only [auxDrift, forceDrift]
  congr 1
  funext i
  simp only [auxForce, localPairForce, add_assoc]

/-- `eq:system` is the force drift with `KG = K` and `F = 0`. -/
theorem drift_eq_forceDrift : drift N = forceDrift coulombForce N (fun _ _ _ => 0) := by
  funext s y
  simp only [drift, forceDrift, add_zero]
  rfl

/-! ### First derivative -/

/-- The explicit derivative of `H`. -/
noncomputable def dPairEnergy (KG : Space → Space) (N : ℕ) (y d : PS N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, ⟪y.2 i, d.2 i⟫ -
    ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, ⟪KG (y.1 i - y.1 j), d.1 i - d.1 j⟫

theorem contDiffAt_pairEnergy (hG : IsPairPotential G KG) {y : PS N} (hy : y ∈ noColl N) :
    ContDiffAt ℝ 2 (pairEnergy G N) y := by
  unfold pairEnergy
  refine ContDiffAt.add (ContDiffAt.mul contDiffAt_const ?_) (ContDiffAt.mul contDiffAt_const ?_)
  · refine ContDiffAt.sum fun i _ => ?_
    have : ContDiffAt ℝ 2 (fun y : PS N => y.2 i) y :=
      (contDiffAt_apply ℝ Space i y.2).comp y contDiffAt_snd
    exact (this.norm_sq ℝ).div_const 2
  · refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_Ioi.1 hj).ne
    have hl : ContDiffAt ℝ 2 (fun y : PS N => y.1 i - y.1 j) y :=
      ((contDiffAt_apply ℝ Space i y.1).comp y contDiffAt_fst).sub
        ((contDiffAt_apply ℝ Space j y.1).comp y contDiffAt_fst)
    exact ContDiffAt.comp (g := G) y (hG.contDiffAt _ (sub_ne_zero.2 (hy i j hij))) hl

theorem hasDerivAt_pairEnergy_line (hG : IsPairPotential G KG) {y : PS N} (hy : y ∈ noColl N)
    (d : PS N) :
    HasDerivAt (fun r : ℝ => pairEnergy G N (y + r • d)) (dPairEnergy KG N y d) 0 := by
  unfold pairEnergy dPairEnergy
  rw [sub_eq_add_neg, ← mul_neg, ← Finset.sum_neg_distrib]
  refine HasDerivAt.add (HasDerivAt.const_mul _ ?_) (HasDerivAt.const_mul _ ?_)
  · refine HasDerivAt.fun_sum fun i _ => ?_
    have h1 : HasDerivAt (fun r : ℝ => y.2 i + r • d.2 i) (d.2 i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (d.2 i)).const_add (y.2 i)
    have := h1.norm_sq.div_const 2
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
    convert this using 1
    simp
  · refine HasDerivAt.fun_sum fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_Ioi.1 hj).ne
    have hne : y.1 i - y.1 j ≠ 0 := sub_ne_zero.2 (hy i j hij)
    have e : (fun r : ℝ => G ((y + r • d).1 i - (y + r • d).1 j)) =
        fun r : ℝ => G ((y.1 i - y.1 j) + r • (d.1 i - d.1 j)) := by
      funext r
      congr 1
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_sub]
      abel
    rw [e]
    have h1 : HasDerivAt (fun r : ℝ => (y.1 i - y.1 j) + r • (d.1 i - d.1 j)) (d.1 i - d.1 j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (d.1 i - d.1 j)).const_add (y.1 i - y.1 j)
    have hG' : HasFDerivAt G (-(innerSL ℝ (KG (y.1 i - y.1 j))))
        ((y.1 i - y.1 j) + (0 : ℝ) • (d.1 i - d.1 j)) := by
      simpa using hG.hasFDerivAt _ hne
    exact (hG'.comp_hasDerivAt (0 : ℝ) h1).congr_deriv (by rw [neg_apply, innerSL_apply_apply])

theorem fderiv_pairEnergy_apply (hG : IsPairPotential G KG) {y : PS N} (hy : y ∈ noColl N)
    (d : PS N) : fderiv ℝ (pairEnergy G N) y d = dPairEnergy KG N y d :=
  fderiv_apply_of_line ((contDiffAt_pairEnergy hG hy).differentiableAt (by norm_num))
    (hasDerivAt_pairEnergy_line hG hy d)

/-! ### Oddness: the pair force does not change the energy -/

theorem sum_erase_eq_sum_Ioi (h : Fin N → Fin N → ℝ) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, h i j = ∑ i, ∑ j ∈ Finset.Ioi i, (h i j + h j i) := by
  have hsplit : ∀ i : Fin N, ∑ j ∈ Finset.univ.erase i, h i j =
      ∑ j ∈ Finset.Ioi i, h i j + ∑ j ∈ Finset.Iio i, h i j := by
    intro i
    rw [← Finset.sum_union (Finset.disjoint_left.2 fun j h1 h2 =>
      lt_asymm (Finset.mem_Ioi.1 h1) (Finset.mem_Iio.1 h2))]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Ioi,
      Finset.mem_Iio]
    exact ⟨fun hj => (lt_or_gt_of_ne hj).symm, fun hj => hj.elim (fun h => h.ne') (fun h => h.ne)⟩
  have hcomm : ∑ i, ∑ j ∈ Finset.Iio i, h i j = ∑ j, ∑ i ∈ Finset.Ioi j, h i j :=
    Finset.sum_comm' fun i j => by simp
  simp only [hsplit, Finset.sum_add_distrib, hcomm]

/-- The drift derivative of `H`: `DH[forceDrift] = N⁻¹ ∑ᵢ ⟪vᵢ, Fᵢ⟫` (oddness of `KG`). -/
theorem dPairEnergy_forceDrift (hG : IsPairPotential G KG) (F : ℝ → PS N → Cfg N) (s : ℝ)
    (y : PS N) :
    dPairEnergy KG N y (forceDrift KG N F s y) = (N : ℝ)⁻¹ * ∑ i, ⟪y.2 i, F s y i⟫ := by
  unfold dPairEnergy forceDrift
  simp only [inner_add_right, inner_smul_right, inner_sum, Finset.sum_add_distrib, mul_add]
  have hsym : ∑ i, ∑ j ∈ Finset.univ.erase i, ⟪y.2 i, KG (y.1 i - y.1 j)⟫ =
      ∑ i, ∑ j ∈ Finset.Ioi i, ⟪KG (y.1 i - y.1 j), y.2 i - y.2 j⟫ := by
    rw [sum_erase_eq_sum_Ioi (fun i j => ⟪y.2 i, KG (y.1 i - y.1 j)⟫)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← neg_sub (y.1 i) (y.1 j), hG.odd, inner_neg_right, inner_sub_right,
      real_inner_comm (y.2 i), real_inner_comm (y.2 j)]
    ring
  have hN : ((N : ℝ) ^ 2)⁻¹ = (N : ℝ)⁻¹ * (N : ℝ)⁻¹ := by rw [sq, mul_inv]
  rw [← Finset.mul_sum, hsym, hN]
  ring

/-! ### Second derivative in the noise directions -/

theorem dPairEnergy_of_fst_zero (y d : PS N) (hd : d.1 = 0) :
    dPairEnergy KG N y d = (N : ℝ)⁻¹ * ∑ i, ⟪y.2 i, d.2 i⟫ := by
  simp [dPairEnergy, hd]

theorem fderiv_fderiv_pairEnergy_noise (hG : IsPairPotential G KG) {ν : ℝ} (hν : 0 ≤ ν)
    {y : PS N} (hy : y ∈ noColl N) (k : Fin N × Fin 3) :
    fderiv ℝ (fderiv ℝ (pairEnergy G N)) y (noiseVec N ν k) (noiseVec N ν k) =
      (N : ℝ)⁻¹ * (2 * ν) := by
  set σ := noiseVec N ν k with hσ
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (pairEnergy G N)) y :=
    ((contDiffAt_pairEnergy hG hy).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  have hD : HasFDerivAt (fun y' => fderiv ℝ (pairEnergy G N) y' σ)
      ((fderiv ℝ (pairEnergy G N) y).comp (0 : PS N →L[ℝ] PS N) +
        (fderiv ℝ (fderiv ℝ (pairEnergy G N)) y).flip σ) y :=
    hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const σ y)
  have hmem : ∀ r : ℝ, y + r • σ ∈ noColl N := by
    intro r i j hij
    simpa [hσ, noiseVec] using hy i j hij
  have hline : HasDerivAt (fun r : ℝ => fderiv ℝ (pairEnergy G N) (y + r • σ) σ)
      ((N : ℝ)⁻¹ * (2 * ν)) 0 := by
    have e : (fun r : ℝ => fderiv ℝ (pairEnergy G N) (y + r • σ) σ) =
        fun r => (N : ℝ)⁻¹ * (∑ i, ⟪y.2 i, σ.2 i⟫) + r * ((N : ℝ)⁻¹ * (2 * ν)) := by
      funext r
      rw [fderiv_pairEnergy_apply hG (hmem r), dPairEnergy_of_fst_zero _ _ (noiseVec_fst N ν k),
        ← sum_norm_sq_noiseVec hν k, ← hσ]
      have hi : ∀ i, ⟪(y + r • σ).2 i, σ.2 i⟫ = ⟪y.2 i, σ.2 i⟫ + r * ‖σ.2 i‖ ^ 2 := by
        intro i
        simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, inner_add_left,
          inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
      simp only [hi, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((N : ℝ)⁻¹ * (2 * ν))).const_add
      ((N : ℝ)⁻¹ * ∑ i, ⟪y.2 i, σ.2 i⟫)
  have := fderiv_apply_of_line hD.differentiableAt hline
  rw [hD.fderiv] at this
  simpa using this

/-- The Itô correction `½ ∑ₖ D²H[σₖ, σₖ] = 3ν` (for `N ≥ 1`). -/
theorem itoCorrection_pairEnergy (hG : IsPairPotential G KG) (hN : N ≠ 0) {ν : ℝ} (hν : 0 ≤ ν)
    {y : PS N} (hy : y ∈ noColl N) :
    (1 / 2 : ℝ) * ∑ k, fderiv ℝ (fderiv ℝ (pairEnergy G N)) y (noiseVec N ν k) (noiseVec N ν k) =
      3 * ν := by
  simp only [fderiv_fderiv_pairEnergy_noise hG hν hy, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  push_cast
  field_simp

/-- **Generator identity** (`eq:energy`, drift part): on the collision-free set,
`DH[forceDrift] + ½ ∑ₖ D²H[σₖ, σₖ] = 3ν + N⁻¹ ∑ᵢ ⟪vᵢ, Fᵢ⟫`. -/
theorem generator_pairEnergy (hG : IsPairPotential G KG) (hN : N ≠ 0) {ν : ℝ} (hν : 0 ≤ ν)
    (F : ℝ → PS N → Cfg N) (s : ℝ) {y : PS N} (hy : y ∈ noColl N) :
    fderiv ℝ (pairEnergy G N) y (forceDrift KG N F s y) +
      (1 / 2 : ℝ) * ∑ k, fderiv ℝ (fderiv ℝ (pairEnergy G N)) y (noiseVec N ν k) (noiseVec N ν k) =
      3 * ν + (N : ℝ)⁻¹ * ∑ i, ⟪y.2 i, F s y i⟫ := by
  rw [fderiv_pairEnergy_apply hG hy, dPairEnergy_forceDrift hG, itoCorrection_pairEnergy hG hN hν hy]
  ring

/-! ### Quadratic variation -/

theorem fderiv_pairEnergy_noise (hG : IsPairPotential G KG) {ν : ℝ} {y : PS N}
    (hy : y ∈ noColl N) (k : Fin N × Fin 3) :
    fderiv ℝ (pairEnergy G N) y (noiseVec N ν k) =
      (N : ℝ)⁻¹ * (Real.sqrt (2 * ν) * y.2 k.1 k.2) := by
  rw [fderiv_pairEnergy_apply hG hy, dPairEnergy_of_fst_zero _ _ (noiseVec_fst N ν k)]
  congr 1
  rw [Finset.sum_eq_single k.1]
  · simp [noiseVec, inner_smul_right, EuclideanSpace.inner_single_right]
  · intro j _ hj
    simp [noiseVec, hj]
  · simp

/-- **Quadratic-variation density** (`eq:energy`): `∑ₖ (DH[σₖ])² = 2ν N⁻² ∑ᵢ |vᵢ|²`. -/
theorem sum_sq_fderiv_pairEnergy_noise (hG : IsPairPotential G KG) {ν : ℝ} (hν : 0 ≤ ν)
    {y : PS N} (hy : y ∈ noColl N) :
    ∑ k, (fderiv ℝ (pairEnergy G N) y (noiseVec N ν k)) ^ 2 =
      2 * ν * ((N : ℝ) ^ 2)⁻¹ * ∑ i, ‖y.2 i‖ ^ 2 := by
  simp only [fderiv_pairEnergy_noise hG hy]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.norm_eq_abs, sq_abs, inv_pow]
  ring

/-- `d⟨M⟩ ≤ 4ν H ds / N` when `G ≥ 0` off the origin. -/
theorem qv_le (hG : IsPairPotential G KG) (hG0 : ∀ x : Space, x ≠ 0 → 0 ≤ G x) (hN : N ≠ 0)
    {ν : ℝ} (hν : 0 ≤ ν) {y : PS N} (hy : y ∈ noColl N) :
    ∑ k, (fderiv ℝ (pairEnergy G N) y (noiseVec N ν k)) ^ 2 ≤ 4 * ν * pairEnergy G N y / N := by
  rw [sum_sq_fderiv_pairEnergy_noise hG hν hy]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hpot : 0 ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, G (y.1 i - y.1 j) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj =>
      hG0 _ (sub_ne_zero.2 (hy i j (Finset.mem_Ioi.1 hj).ne)))
  have hS : 0 ≤ ∑ i, ‖y.2 i‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  unfold pairEnergy
  rw [← Finset.sum_div]
  have key : 2 * ν * ((N : ℝ) ^ 2)⁻¹ * ∑ i, ‖y.2 i‖ ^ 2 =
      4 * ν * ((N : ℝ)⁻¹ * ((∑ i, ‖y.2 i‖ ^ 2) / 2)) / N := by
    field_simp
    ring
  rw [key]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hpot)
    (by positivity)) hNpos.le

/-! ### Itô's formula up to exit -/

theorem isC12On_pairEnergy (hG : IsPairPotential G KG) (T : ℝ) :
    HRS.IsC12On T (noColl N) (fun _ y => pairEnergy G N y) :=
  isC12On_of_contDiffOn T (isOpen_noColl N) fun _ hy =>
    (contDiffAt_pairEnergy hG hy).contDiffWithinAt

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}

/-- **Energy identity up to exit** (`eq:energy`). Let `X = Y₀ + ∫ b ds + ∑ₖ Wᵏ σₖ` be the Itô
process with the additive noise `σ = noiseVec N ν` of `eq:system`/`eq:aux`, and `ρ` a stopping
time (e.g. the first exit from an energy sublevel) such that a.s., for `t ∈ [0,T]`, `t ≤ ρ`,
the path lies in a compact `K` of the collision-free set and its drift is the force drift.
Then a.s., for `t ∈ [0,T]`, `t ≤ ρ`,
`H(X_t) = H(X_0) + ∫₀ᵗ (3ν + N⁻¹ ∑ᵢ ⟪Vᵢ, Fᵢ⟫) ds + M_t`,
`M` the stopped local Itô integral of `k ↦ DH(X_s)[σₖ]` (its integrand satisfies
`sum_sq_fderiv_pairEnergy_noise`/`qv_le`). -/
theorem energy_identity (hW : HRS.IsBrownianFiltration P ℱ W) {T : ℝ} (hT : 0 ≤ T)
    (hG : IsPairPotential G KG) (hN : N ≠ 0) {ν : ℝ} (hν : 0 ≤ ν) (F : ℝ → PS N → Cfg N)
    {K : Set (PS N)} (hK : IsCompact K) (hKU : K ⊆ noColl N) (Y₀ : Ω → PS N)
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) (b : ℝ → Ω → PS N) (hb : HRS.IsProgressiveLocL1 P ℱ b)
    (ρ : Ω → WithTop ℝ) (hρ : IsStoppingTime ℱ ρ)
    (hXK : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, (t : WithTop ℝ) ≤ ρ ω →
      HRS.itoProcess P ℱ W Y₀ b (fun _ _ => noiseVec N ν) t ω ∈ K)
    (hbX : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, (t : WithTop ℝ) ≤ ρ ω →
      b t ω = forceDrift KG N F t (HRS.itoProcess P ℱ W Y₀ b (fun _ _ => noiseVec N ν) t ω)) :
    let X := HRS.itoProcess P ℱ W Y₀ b (fun _ _ => noiseVec N ν)
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, (t : WithTop ℝ) ≤ ρ ω →
      IntegrableOn (fun s => 3 * ν + (N : ℝ)⁻¹ * ∑ i, ⟪(X s ω).2 i, F s (X s ω) i⟫) (Icc 0 t) ∧
      pairEnergy G N (X t ω) = pairEnergy G N (Y₀ ω) +
        (∫ s in Icc 0 t, (3 * ν + (N : ℝ)⁻¹ * ∑ i, ⟪(X s ω).2 i, F s (X s ω) i⟫)) +
        HRS.localItoIntegral P ℱ W
          (HRS.stopIntegrand (HRS.itoIntegrand T K (fun _ y => pairEnergy G N y) X
            (fun _ _ => noiseVec N ν)) ρ) t ω := by
  intro X
  have hΦ : HRS.IsProgressiveLocL2E P ℱ (fun (_ : ℝ) (_ : Ω) => noiseVec N ν) := by
    refine ⟨isProgressive_const ℱ _, fun _ => ae_of_all _ fun ω => ?_⟩
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (by simp) (by simp)
  have hito := HRS.ito_formula_localized hW hT (noColl N) (isOpen_noColl N) K hK hKU
    (fun _ y => pairEnergy G N y) (isC12On_pairEnergy hG T) Y₀ hY₀ b hb
    (fun _ _ => noiseVec N ν) hΦ ρ hρ hXK
  filter_upwards [hito, hXK, hbX] with ω h1 h2 h3 t ht htρ
  have hEq : EqOn (fun s => HRS.itoDrift T (fun _ y => pairEnergy G N y) X b
      (fun _ _ => noiseVec N ν) s ω)
      (fun s => 3 * ν + (N : ℝ)⁻¹ * ∑ i, ⟪(X s ω).2 i, F s (X s ω) i⟫) (Icc 0 t) := by
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hsρ : (s : WithTop ℝ) ≤ ρ ω := le_trans (WithTop.coe_le_coe.2 hs.2) htρ
    have hU : X s ω ∈ noColl N := hKU (h2 s hsT hsρ)
    simp only [HRS.itoDrift, derivWithin_fun_const, Pi.zero_apply, zero_add]
    rw [h3 s hsT hsρ]
    exact generator_pairEnergy hG hN hν F s hU
  obtain ⟨hi, he⟩ := h1 t ht htρ
  refine ⟨hi.congr_fun hEq measurableSet_Icc, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Icc hEq]
  exact he

end TerminalFieldCoulomb.Hierarchy
