module

public import KineticRiesz.Impl.LaneF.GridJ
public import KineticRiesz.Frozen.LaneF.DyadicPiece

/-!
# lem:est, LE-15: pointwise bounds for the dyadic pieces (l.4065-4067, l.4172-4175)

`J_b = φ(D/b) J` with `φ` supported in `[1/2, 2]`. On a compact set with radii `≥ δ`:
`|J_b| ≤ C b^{-a} 1_{D ≤ 2b}` and `|∇_{x,x'} J_b| ≤ C b^{-a-1} 1_{D ≤ 2b}` (`0 < b ≤ 1`).
-/

set_option autoImplicit false

public section

open MeasureTheory Set

namespace KineticRiesz.Impl.LaneF

open KineticRiesz KineticRiesz.LaneF

/-- A continuous function supported in `[1/2, 2]` is bounded. -/
theorem exists_bound_of_supp {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφs : ∀ r, φ r ≠ 0 → r ∈ Icc (1 / 2 : ℝ) 2) : ∃ M : ℝ, 0 ≤ M ∧ ∀ r, |φ r| ≤ M := by
  obtain ⟨r₀, -, hr₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num : (1 / 2 : ℝ) ≤ 2))
    (hφc.abs.continuousOn (s := Icc (1 / 2 : ℝ) 2))
  refine ⟨|φ r₀|, abs_nonneg _, fun r => ?_⟩
  by_cases h : φ r = 0
  · rw [h, abs_zero]; exact abs_nonneg _
  · exact hr₀ (hφs r h)

/-- LE-15 (value): `|J_b(x,x')| ≤ C b^{-a} 1_{D ≤ 2b}`. -/
theorem dyadicPiece_bound (d q : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hq : 2 * q ≤ d) (hp : 2 ≤ d - q)
    (K : Set (Pos d)) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφs : ∀ r, φ r ≠ 0 → r ∈ Icc (1 / 2 : ℝ) 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 0 < b → ∀ x ∈ K, ∀ x' ∈ K,
      (∀ j, δ ≤ planeRadius q hq j x) → (∀ j, δ ≤ planeRadius q hq j x') →
      ‖dyadicPiece s q hq φ b x x'‖ ≤
        C * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) *
          (if gridDist q hq x x' ≤ 2 * b then 1 else 0) := by
  obtain ⟨CJ, hCJ⟩ := gridJ_bound d q s hs0 hq hp K hK δ hδ
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_supp hφc hφs
  set a : ℝ := ((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s with ha
  have ha0 : 0 ≤ a := by
    have : 0 ≤ orbitExcess d q s := le_max_right _ _
    positivity
  refine ⟨M * max CJ 0 * 2 ^ a, by positivity, fun b hb x hx x' hx' hr hr' => ?_⟩
  unfold dyadicPiece
  by_cases hφ : φ (gridDist q hq x x' / b) = 0
  · rw [hφ, zero_smul, norm_zero]
    split_ifs
    · rw [mul_one]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hb.le _)
    · rw [mul_zero]
  · have hmem := hφs _ hφ
    have hD1 : b / 2 ≤ gridDist q hq x x' := by
      have := hmem.1; rw [le_div_iff₀ hb] at this; linarith
    have hD2 : gridDist q hq x x' ≤ 2 * b := by
      have := hmem.2; rw [div_le_iff₀ hb] at this; linarith
    have hDpos : 0 < gridDist q hq x x' := lt_of_lt_of_le (by positivity) hD1
    obtain ⟨-, -, hJ, -⟩ := hCJ x hx x' hx' hr hr' hDpos
    simp only [hD2, ite_true, mul_one]
    rw [norm_smul, Real.norm_eq_abs]
    have hpow : gridDist q hq x x' ^ (-a) ≤ 2 ^ a * b ^ (-a) := by
      calc gridDist q hq x x' ^ (-a) ≤ (b / 2) ^ (-a) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hD1 (by linarith)
        _ = 2 ^ a * b ^ (-a) := by
            rw [Real.div_rpow hb.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
              div_eq_mul_inv, inv_inv]; ring
    have hJ' : ‖angAvgForce s q hq x x'‖ ≤ max CJ 0 * (2 ^ a * b ^ (-a)) := by
      refine hJ.trans ?_
      calc CJ * gridDist q hq x x' ^ (-a) ≤ max CJ 0 * gridDist q hq x x' ^ (-a) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hDpos.le _)
        _ ≤ max CJ 0 * (2 ^ a * b ^ (-a)) :=
            mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
    calc |φ (gridDist q hq x x' / b)| * ‖angAvgForce s q hq x x'‖
        ≤ M * (max CJ 0 * (2 ^ a * b ^ (-a))) := mul_le_mul (hM _) hJ' (norm_nonneg _) hM0
      _ = M * max CJ 0 * 2 ^ a * b ^ (-a) := by ring

/-! ### `D` is `2`-Lipschitz on `Pos d × Pos d` -/

theorem sqrt_sub_sqrt_sq_le (a b c e : ℝ) :
    (Real.sqrt (a ^ 2 + b ^ 2) - Real.sqrt (c ^ 2 + e ^ 2)) ^ 2 ≤ (a - c) ^ 2 + (b - e) ^ 2 := by
  set z : ℂ := ⟨a, b⟩
  set w : ℂ := ⟨c, e⟩
  have hz : ‖z‖ = Real.sqrt (a ^ 2 + b ^ 2) := by rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
  have hw : ‖w‖ = Real.sqrt (c ^ 2 + e ^ 2) := by rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
  have hzw : ‖z - w‖ ^ 2 = (a - c) ^ 2 + (b - e) ^ 2 := by
    rw [Complex.sq_norm]
    have : z - w = ⟨a - c, b - e⟩ := Complex.ext (by simp [z, w]) (by simp [z, w])
    rw [this, Complex.normSq_mk]; ring
  rw [← hz, ← hw, ← hzw]
  have h := abs_norm_sub_norm_le z w
  calc (‖z‖ - ‖w‖) ^ 2 = |‖z‖ - ‖w‖| ^ 2 := (sq_abs _).symm
    _ ≤ ‖z - w‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2

section Lip

variable {d : ℕ}

/-- `Y(x) - Y(x')` as a Euclidean vector, so that `D = ‖gridVec‖`. -/
@[expose] noncomputable def gridVec (q : ℕ) (hq : 2 * q ≤ d) (y : Pos d × Pos d) :
    EuclideanSpace ℝ (Fin q ⊕ Fin d) :=
  WithLp.toLp 2 (Sum.elim (fun j => planeRadius q hq j y.1 - planeRadius q hq j y.2)
    (fun c => if 2 * q ≤ c.val then y.1.ofLp c - y.2.ofLp c else 0))

theorem gridDist_eq_norm (q : ℕ) (hq : 2 * q ≤ d) (y : Pos d × Pos d) :
    gridDist q hq y.1 y.2 = ‖gridVec q hq y‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold gridDist
  congr 1
  rw [Fintype.sum_sum_type, Finset.sum_filter]
  congr 1
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [gridVec, Real.norm_eq_abs, sq_abs]
  · refine Finset.sum_congr rfl (fun c _ => ?_)
    simp only [gridVec, Real.norm_eq_abs, sq_abs, Sum.elim_inr, PiLp.toLp_apply]
    split_ifs <;> simp

theorem norm_sq_eq_split (q : ℕ) (hq : 2 * q ≤ d) (w : Pos d) :
    ‖w‖ ^ 2 = ∑ j : Fin q, (w.ofLp ⟨2 * j.val, by omega⟩ ^ 2 + w.ofLp ⟨2 * j.val + 1, by omega⟩ ^ 2) +
      ∑ c ∈ Finset.univ.filter (fun c : Fin d => 2 * q ≤ c.val), w.ofLp c ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, sum_split_planes q hq (fun i => w.ofLp i ^ 2)]

theorem norm_gridVec_sub_sq_le (q : ℕ) (hq : 2 * q ≤ d) (y y' : Pos d × Pos d) :
    ‖gridVec q hq y - gridVec q hq y'‖ ^ 2 ≤ 2 * ‖y.1 - y'.1‖ ^ 2 + 2 * ‖y.2 - y'.2‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, norm_sq_eq_split q hq (y.1 - y'.1),
    norm_sq_eq_split q hq (y.2 - y'.2)]
  have hpl : ∀ (u u' : Pos d) (j : Fin q), (planeRadius q hq j u - planeRadius q hq j u') ^ 2 ≤
      (u - u').ofLp ⟨2 * j.val, by omega⟩ ^ 2 + (u - u').ofLp ⟨2 * j.val + 1, by omega⟩ ^ 2 := by
    intro u u' j
    simp only [planeRadius, PiLp.sub_apply]
    exact sqrt_sub_sqrt_sq_le _ _ _ _
  have h1 : ∀ j : Fin q, (gridVec q hq y - gridVec q hq y').ofLp (Sum.inl j) ^ 2 ≤
      2 * ((y.1 - y'.1).ofLp ⟨2 * j.val, by omega⟩ ^ 2 + (y.1 - y'.1).ofLp ⟨2 * j.val + 1, by omega⟩ ^ 2) +
      2 * ((y.2 - y'.2).ofLp ⟨2 * j.val, by omega⟩ ^ 2 + (y.2 - y'.2).ofLp ⟨2 * j.val + 1, by omega⟩ ^ 2) := by
    intro j
    simp only [gridVec, PiLp.sub_apply, Sum.elim_inl]
    have ha := hpl y.1 y'.1 j
    have hb := hpl y.2 y'.2 j
    simp only [PiLp.sub_apply] at ha hb
    nlinarith [sq_nonneg ((planeRadius q hq j y.1 - planeRadius q hq j y'.1) +
      (planeRadius q hq j y.2 - planeRadius q hq j y'.2))]
  have h2 : ∀ c : Fin d, (gridVec q hq y - gridVec q hq y').ofLp (Sum.inr c) ^ 2 ≤
      if 2 * q ≤ c.val then 2 * (y.1 - y'.1).ofLp c ^ 2 + 2 * (y.2 - y'.2).ofLp c ^ 2 else 0 := by
    intro c
    simp only [gridVec, PiLp.sub_apply, Sum.elim_inr]
    split_ifs
    · nlinarith [sq_nonneg ((y.1.ofLp c - y'.1.ofLp c) + (y.2.ofLp c - y'.2.ofLp c))]
    · simp
  have hs1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h1 j)
  have hs2 := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => h2 c)
  rw [← Finset.sum_filter] at hs2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs2
  linarith

/-- `D` is `2`-Lipschitz on `Pos d × Pos d` (sup norm). -/
theorem lipschitzWith_gridDist (q : ℕ) (hq : 2 * q ≤ d) :
    LipschitzWith 2 (fun y : Pos d × Pos d => gridDist q hq y.1 y.2) := by
  refine LipschitzWith.of_dist_le_mul (fun y y' => ?_)
  rw [Real.dist_eq, gridDist_eq_norm, gridDist_eq_norm, dist_eq_norm]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have h := norm_gridVec_sub_sq_le q hq y y'
  have h1 : ‖y.1 - y'.1‖ ≤ ‖y - y'‖ := norm_fst_le (y - y')
  have h2 : ‖y.2 - y'.2‖ ≤ ‖y - y'‖ := norm_snd_le (y - y')
  have h3 : ‖gridVec q hq y - gridVec q hq y'‖ ^ 2 ≤ (2 * ‖y - y'‖) ^ 2 := by
    nlinarith [norm_nonneg (y.1 - y'.1), norm_nonneg (y.2 - y'.2)]
  have := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * ‖y - y'‖)
    two_ne_zero).1 h3
  simpa using this

end Lip

/-! ### Differentiability of `D` and the derivative bound for `J_b` -/

section Deriv

variable {d : ℕ}

theorem differentiableAt_coord (i : Fin d) (x : Pos d) :
    DifferentiableAt ℝ (fun x : Pos d => x.ofLp i) x :=
  (EuclideanSpace.proj i : Pos d →L[ℝ] ℝ).differentiableAt

theorem differentiableAt_planeRadius (q : ℕ) (hq : 2 * q ≤ d) (j : Fin q) {x : Pos d}
    (hx : 0 < planeRadius q hq j x) : DifferentiableAt ℝ (planeRadius q hq j) x := by
  unfold planeRadius at hx ⊢
  refine DifferentiableAt.sqrt (((differentiableAt_coord _ x).pow 2).add
    ((differentiableAt_coord _ x).pow 2)) ?_
  intro h0; rw [h0, Real.sqrt_zero] at hx; exact lt_irrefl _ hx

theorem differentiableAt_gridDist (q : ℕ) (hq : 2 * q ≤ d) {y : Pos d × Pos d}
    (hD : 0 < gridDist q hq y.1 y.2) (h1 : ∀ j, 0 < planeRadius q hq j y.1)
    (h2 : ∀ j, 0 < planeRadius q hq j y.2) :
    DifferentiableAt ℝ (fun y : Pos d × Pos d => gridDist q hq y.1 y.2) y := by
  unfold gridDist at hD ⊢
  refine DifferentiableAt.sqrt ?_ ?_
  · refine DifferentiableAt.add (DifferentiableAt.fun_sum (fun j _ => ?_))
      (DifferentiableAt.fun_sum (fun c _ => ?_))
    · exact (((differentiableAt_planeRadius q hq j (h1 j)).comp y differentiableAt_fst).sub
        ((differentiableAt_planeRadius q hq j (h2 j)).comp y differentiableAt_snd)).pow 2
    · exact (((differentiableAt_coord c _).comp y differentiableAt_fst).sub
        ((differentiableAt_coord c _).comp y differentiableAt_snd)).pow 2
  · intro h0; rw [h0, Real.sqrt_zero] at hD; exact lt_irrefl _ hD

theorem deriv_eq_zero_of_supp {φ : ℝ → ℝ} (hφs : ∀ r, φ r ≠ 0 → r ∈ Icc (1 / 2 : ℝ) 2) (r : ℝ)
    (hr : r ∉ Icc (1 / 2 : ℝ) 2) : deriv φ r = 0 := by
  have hev : φ =ᶠ[nhds r] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hr] with z hz
    by_contra h; exact hz (hφs z h)
  rw [hev.deriv_eq, deriv_const]

/-- LE-15 (derivative): `J_b` is differentiable in `(x,x')` with `|∇J_b| ≤ C b^{-a-1} 1_{D ≤ 2b}`. -/
theorem dyadicPiece_fderiv_bound (q : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hq : 2 * q ≤ d) (hp : 2 ≤ d - q)
    (K : Set (Pos d)) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφs : ∀ r, φ r ≠ 0 → r ∈ Icc (1 / 2 : ℝ) 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 0 < b → ∀ x ∈ K, ∀ x' ∈ K,
      (∀ j, δ ≤ planeRadius q hq j x) → (∀ j, δ ≤ planeRadius q hq j x') →
      DifferentiableAt ℝ (fun y : Pos d × Pos d => dyadicPiece s q hq φ b y.1 y.2) (x, x') ∧
      ‖fderiv ℝ (fun y : Pos d × Pos d => dyadicPiece s q hq φ b y.1 y.2) (x, x')‖ ≤
        C * b ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) - 1) *
          (if gridDist q hq x x' ≤ 2 * b then 1 else 0) := by
  obtain ⟨CJ, hCJ⟩ := gridJ_bound d q s hs0 hq hp K hK δ hδ
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_supp hφ.continuous hφs
  obtain ⟨M', hM'0, hM'⟩ := exists_bound_of_supp (hφ.continuous_deriv le_rfl)
    (fun r hr => by by_contra h; exact hr (deriv_eq_zero_of_supp hφs r h))
  set a : ℝ := ((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s with ha
  have ha0 : 0 ≤ a := by
    have : 0 ≤ orbitExcess d q s := le_max_right _ _
    positivity
  set C0 := max CJ 0
  refine ⟨M * C0 * 2 ^ (a + 1) + 2 * M' * C0 * 2 ^ a, by positivity,
    fun b hb x hx x' hx' hr hr' => ?_⟩
  set Dfun : Pos d × Pos d → ℝ := fun y => gridDist q hq y.1 y.2 with hDfun
  have hDc : Continuous Dfun := (lipschitzWith_gridDist q hq).continuous
  have hRHS0 : 0 ≤ (M * C0 * 2 ^ (a + 1) + 2 * M' * C0 * 2 ^ a) * b ^ (-a - 1) *
      (if gridDist q hq x x' ≤ 2 * b then 1 else 0) := by
    have : 0 ≤ (if gridDist q hq x x' ≤ 2 * b then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hb.le _)) this
  by_cases hin : Dfun (x, x') / b ∈ Icc (1 / 2 : ℝ) 2
  · -- inside the annulus: product rule
    have hD1 : b / 2 ≤ Dfun (x, x') := by
      have := hin.1; rw [le_div_iff₀ hb] at this; linarith
    have hD2 : Dfun (x, x') ≤ 2 * b := by
      have := hin.2; rw [div_le_iff₀ hb] at this; linarith
    have hDpos : 0 < Dfun (x, x') := lt_of_lt_of_le (by positivity) hD1
    obtain ⟨-, hJd, hJ, hdJ⟩ := hCJ x hx x' hx' hr hr' hDpos
    have hDd : DifferentiableAt ℝ Dfun (x, x') :=
      differentiableAt_gridDist q hq hDpos (fun j => lt_of_lt_of_le hδ (hr j))
        (fun j => lt_of_lt_of_le hδ (hr' j))
    have hg : HasFDerivAt (fun y => Dfun y * b⁻¹) (b⁻¹ • fderiv ℝ Dfun (x, x')) (x, x') :=
      hDd.hasFDerivAt.mul_const b⁻¹
    have hc : HasFDerivAt (fun y => φ (Dfun y * b⁻¹))
        (deriv φ (Dfun (x, x') * b⁻¹) • b⁻¹ • fderiv ℝ Dfun (x, x')) (x, x') :=
      ((hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt).comp_hasFDerivAt (x, x') hg
    have hF : HasFDerivAt (fun y : Pos d × Pos d => dyadicPiece s q hq φ b y.1 y.2)
        (φ (Dfun (x, x') * b⁻¹) • fderiv ℝ (fun y : Pos d × Pos d => angAvgForce s q hq y.1 y.2) (x, x') +
          (deriv φ (Dfun (x, x') * b⁻¹) • b⁻¹ • fderiv ℝ Dfun (x, x')).smulRight
            (angAvgForce s q hq x x')) (x, x') := by
      have := hc.smul hJd.hasFDerivAt
      convert this using 1
      funext y
      simp only [dyadicPiece, div_eq_mul_inv, Pi.smul_apply', Dfun]
    refine ⟨hF.differentiableAt, ?_⟩
    rw [hF.fderiv]
    have hDD : ‖fderiv ℝ Dfun (x, x')‖ ≤ 2 := by
      have := norm_fderiv_le_of_lipschitz ℝ (x₀ := (x, x')) (lipschitzWith_gridDist q hq)
      simpa using this
    have hp1 : Dfun (x, x') ^ (-a - 1) ≤ 2 ^ (a + 1) * b ^ (-a - 1) := by
      calc Dfun (x, x') ^ (-a - 1) ≤ (b / 2) ^ (-a - 1) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hD1 (by linarith)
        _ = 2 ^ (a + 1) * b ^ (-a - 1) := by
            rw [Real.div_rpow hb.le (by norm_num), show -a - 1 = -(a + 1) by ring,
              Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_eq_mul_inv, inv_inv]; ring
    have hp0 : b⁻¹ * Dfun (x, x') ^ (-a) ≤ 2 ^ a * b ^ (-a - 1) := by
      have h1 : Dfun (x, x') ^ (-a) ≤ (b / 2) ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hD1 (by linarith)
      have h2 : b⁻¹ * (b / 2) ^ (-a) = 2 ^ a * b ^ (-a - 1) := by
        rw [Real.div_rpow hb.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
          div_eq_mul_inv, inv_inv, Real.rpow_sub hb, Real.rpow_one]
        field_simp
      calc b⁻¹ * Dfun (x, x') ^ (-a) ≤ b⁻¹ * (b / 2) ^ (-a) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hb.le)
        _ = _ := h2
    have hJ' : ‖angAvgForce s q hq x x'‖ ≤ C0 * Dfun (x, x') ^ (-a) :=
      hJ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hDpos.le _))
    have hdJ' : ‖fderiv ℝ (fun y : Pos d × Pos d => angAvgForce s q hq y.1 y.2) (x, x')‖ ≤
        C0 * Dfun (x, x') ^ (-a - 1) :=
      hdJ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hDpos.le _))
    have hC0 : 0 ≤ C0 := le_max_right _ _
    simp only [show gridDist q hq x x' ≤ 2 * b from hD2, ite_true, mul_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hb]
    have t1 : |φ (Dfun (x, x') * b⁻¹)| *
        ‖fderiv ℝ (fun y : Pos d × Pos d => angAvgForce s q hq y.1 y.2) (x, x')‖ ≤
        M * C0 * 2 ^ (a + 1) * b ^ (-a - 1) := by
      calc _ ≤ M * (C0 * (2 ^ (a + 1) * b ^ (-a - 1))) :=
            mul_le_mul (hM _) (hdJ'.trans (mul_le_mul_of_nonneg_left hp1 hC0)) (norm_nonneg _) hM0
        _ = _ := by ring
    have t2 : |deriv φ (Dfun (x, x') * b⁻¹)| * (b⁻¹ * ‖fderiv ℝ Dfun (x, x')‖) *
        ‖angAvgForce s q hq x x'‖ ≤ 2 * M' * C0 * 2 ^ a * b ^ (-a - 1) := by
      calc _ ≤ M' * (b⁻¹ * 2) * (C0 * Dfun (x, x') ^ (-a)) := by
            gcongr
            · exact hM' _
        _ = 2 * M' * C0 * (b⁻¹ * Dfun (x, x') ^ (-a)) := by ring
        _ ≤ 2 * M' * C0 * (2 ^ a * b ^ (-a - 1)) :=
            mul_le_mul_of_nonneg_left hp0 (by positivity)
        _ = _ := by ring
    linarith
  · -- outside the annulus: `J_b` vanishes near `(x,x')`
    have hopen : IsOpen {y : Pos d × Pos d | Dfun y / b ∉ Icc (1 / 2 : ℝ) 2} :=
      isClosed_Icc.isOpen_compl.preimage (hDc.div_const b)
    have hev : (fun y : Pos d × Pos d => dyadicPiece s q hq φ b y.1 y.2) =ᶠ[nhds (x, x')]
        fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hin] with y hy
      have : φ (Dfun y / b) = 0 := by by_contra h; exact hy (hφs _ h)
      simp only [dyadicPiece]
      rw [show gridDist q hq y.1 y.2 / b = Dfun y / b from rfl, this, zero_smul]
    refine ⟨(differentiableAt_const (0 : Pos d)).congr_of_eventuallyEq hev, ?_⟩
    rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
    exact hRHS0

end Deriv

end KineticRiesz.Impl.LaneF
