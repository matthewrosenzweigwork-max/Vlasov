module

public import KineticRiesz.Impl.LaneG.I1C2Profile
public import KineticRiesz.Impl.LaneD.PairUnique

/-!
# I1-C2, node C2-2: the witness `Ψ` and conjunct (a) (lane F)

eq:logorbit (l.5885-5890): `y(t) = r₀ Y(u₀ + t√κ/r₀)`, `r₀ = exp(-p²/(2κ))`, written in the frame
`(A, B)` through `planeMap A B ζ = Re ζ • A + Im ζ • B` (staged, TailsPos). `Psi lam N k` is this
formula with the chosen profile `logPair b` (C2-1); it is defined for every parameter (planar
extension off orthonormal frames, binding B-1 of the I1-C2 review).

* `isPairOrbit_Psi` — on the parameter domain, `Psi lam N k` is the isolated pair orbit (direct
  verification of the group equations and of the closest-approach condition).
* `Psi_spec` — conjunct (a): it is the orbit, and the only one (uniqueness: D's staged
  `PairUnique.isPairOrbit_eq`, provenance D).

Author F; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.I1C2

open Set Filter Topology KineticRiesz KineticRiesz.LaneG

/-- `r₀(p) = exp(-p²/(2κ))`. -/
@[expose] def lr (κ p : ℝ) : ℝ := Real.exp (-(p ^ 2) / (2 * κ))

/-- Scaled time `u = u₀ + t√κ/r₀(p)`. -/
@[expose] def lu (κ u₀ t p : ℝ) : ℝ := u₀ + t * Real.sqrt κ / lr κ p

/-- Planar position `r₀ Y(u)`. -/
@[expose] def lpos (Y : ℝ → ℂ) (κ u₀ t p : ℝ) : ℂ := (lr κ p : ℂ) * Y (lu κ u₀ t p)

/-- Planar velocity `√κ Y'(u)`. -/
@[expose] def lvel (Y' : ℝ → ℂ) (κ u₀ t p : ℝ) : ℂ := (Real.sqrt κ : ℂ) * Y' (lu κ u₀ t p)

/-- The witness: eq:logorbit in the frame `(A, B)`, all parameters. -/
@[expose] def Psi {d : ℕ} (lam : ℝ) (N : ℕ) (k : PairParam d) (t : ℝ) : Config d 2 :=
  pairConfig
    (planeMap k.2.2.1 k.2.2.2.1 (lpos (logPair k.2.1).1 (pairKappa 0 lam N) k.2.2.2.2 t k.1))
    (planeMap k.2.2.1 k.2.2.2.1 (lvel (logPair k.2.1).2 (pairKappa 0 lam N) k.2.2.2.2 t k.1))

theorem lr_pos (κ p : ℝ) : 0 < lr κ p := Real.exp_pos _

/-- `planeMap A B` as a continuous linear map. -/
@[expose] def planeCLM {d : ℕ} (A B : Pos d) : ℂ →L[ℝ] Pos d :=
  Complex.reCLM.smulRight A + Complex.imCLM.smulRight B

theorem planeCLM_apply {d : ℕ} (A B : Pos d) (z : ℂ) : planeCLM A B z = planeMap A B z := by
  simp [planeCLM, planeMap]

theorem hasDerivAt_planeMap {d : ℕ} (A B : Pos d) {g : ℝ → ℂ} {g' : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' t) : HasDerivAt (fun t => planeMap A B (g t)) (planeMap A B g') t := by
  have := (planeCLM A B).hasFDerivAt.comp_hasDerivAt t hg
  simpa [Function.comp_def, planeCLM_apply] using this

section time

variable {b κ u₀ p : ℝ} {Y Y' : ℝ → ℂ}

theorem hasDerivAt_lu_t (κ u₀ p t : ℝ) :
    HasDerivAt (fun t => lu κ u₀ t p) (Real.sqrt κ / lr κ p) t := by
  have := (((hasDerivAt_id t).mul_const (Real.sqrt κ)).div_const (lr κ p)).const_add u₀
  simpa [lu] using this

theorem hasDerivAt_lpos_t (hY : PairAngle.IsLogPair 1 1 b Y Y') (t : ℝ) :
    HasDerivAt (fun t => lpos Y κ u₀ t p) (lvel Y' κ u₀ t p) t := by
  have h1 := ((hY.dz (lu κ u₀ t p)).scomp t (hasDerivAt_lu_t κ u₀ p t)).const_mul
    ((lr κ p : ℝ) : ℂ)
  refine h1.congr_deriv ?_
  have hr : ((lr κ p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (lr_pos κ p).ne'
  rw [Complex.real_smul, lvel]
  push_cast
  field_simp

theorem hasDerivAt_lvel_t (hY : PairAngle.IsLogPair 1 1 b Y Y') (hκ : 0 < κ) (t : ℝ) :
    HasDerivAt (fun t => lvel Y' κ u₀ t p)
      (((κ / lr κ p * (‖Y (lu κ u₀ t p)‖ ^ 2)⁻¹ : ℝ) : ℂ) * Y (lu κ u₀ t p)) t := by
  have h1 := ((hY.ddz (lu κ u₀ t p)).scomp t (hasDerivAt_lu_t κ u₀ p t)).const_mul
    ((Real.sqrt κ : ℝ) : ℂ)
  refine h1.congr_deriv ?_
  have hr : ((lr κ p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (lr_pos κ p).ne'
  have hs : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ.le
  rw [Complex.real_smul]
  push_cast
  rw [show (κ : ℂ) = ((Real.sqrt κ * Real.sqrt κ : ℝ) : ℂ) by rw [hs]]
  push_cast
  field_simp

end time

theorem norm_planeMap_lpos {d : ℕ} {A B : Pos d} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1)
    (hAB : inner ℝ A B = 0) (Y : ℝ → ℂ) (κ u₀ t p : ℝ) :
    ‖planeMap A B (lpos Y κ u₀ t p)‖ = lr κ p * ‖Y (lu κ u₀ t p)‖ := by
  rw [norm_planeMap hA hB hAB, lpos, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (lr_pos κ p)]

/-- The pair force on the planar position: `(λ/N) K₀(2y) = κ r₀⁻¹ |Y|⁻² planeMap(Y)`. -/
theorem force_planeMap {d : ℕ} {A B : Pos d} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1)
    (hAB : inner ℝ A B = 0) {lam : ℝ} {N : ℕ} {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) :
    (lam / N) • rieszForce 0 (planeMap A B ((r : ℂ) * w) - -planeMap A B ((r : ℂ) * w)) =
      planeMap A B (((pairKappa 0 lam N / r * (‖w‖ ^ 2)⁻¹ : ℝ) : ℂ) * w) := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [planeMap_ofReal_mul, planeMap_ofReal_mul, sub_neg_eq_add, ← two_smul ℝ, smul_smul,
    rieszForce, norm_smul, norm_planeMap hA hB hAB, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * r), zero_add, Real.rpow_two, smul_smul, smul_smul,
    pairKappa]
  congr 1
  rw [show (-0 - 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  field_simp

theorem isPairOrbit_Psi {d : ℕ} {lam : ℝ} {N : ℕ} (hlam : 0 < lam) (hN : 0 < N)
    {k : PairParam d} (hk : IsPairParamDomain 0 k) : IsPairOrbit 0 lam N k (Psi lam N k) := by
  obtain ⟨hp, -, hb, hA, hB, hAB⟩ := hk
  have hb0 := hb rfl
  have hP := isLogPair_logPair hb0
  have hκ : 0 < pairKappa 0 lam N := pairKappa_pos hlam hN
  set κ := pairKappa 0 lam N with hκdef
  set Y := (logPair k.2.1).1 with hYdef
  set Y' := (logPair k.2.1).2 with hY'def
  set y : ℝ → Pos d := fun t => planeMap k.2.2.1 k.2.2.2.1 (lpos Y κ k.2.2.2.2 t k.1) with hydef
  set v : ℝ → Pos d := fun t => planeMap k.2.2.1 k.2.2.2.1 (lvel Y' κ k.2.2.2.2 t k.1) with hvdef
  have hPsi : Psi lam N k = fun t => pairConfig (y t) (v t) := rfl
  have hy : ∀ t, HasDerivAt y (v t) t := fun t =>
    hasDerivAt_planeMap k.2.2.1 k.2.2.2.1 (hasDerivAt_lpos_t hP t)
  have hv : ∀ t, HasDerivAt v ((lam / N) • rieszForce 0 (y t - -y t)) t := fun t => by
    rw [hydef]
    simp only [lpos]
    rw [force_planeMap hA hB hAB (lr_pos κ k.1) (hP.ne _)]
    exact hasDerivAt_planeMap k.2.2.1 k.2.2.2.1 (hasDerivAt_lvel_t hP hκ t)
  have hy0 : ∀ t, y t ≠ 0 := fun t h0 => by
    have h1 : ‖y t‖ = _ := norm_planeMap_lpos hA hB hAB Y κ k.2.2.2.2 t k.1
    rw [h0, norm_zero] at h1
    have this := h1
    exact (mul_pos (lr_pos κ k.1) (norm_pos_iff.2 (hP.ne _))).ne' this.symm
  have hyny : ∀ t, y t ≠ -y t := fun t h => by
    have : (2 : ℝ) • y t = 0 := by rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel _
    exact hy0 t ((smul_eq_zero.mp this).resolve_left two_ne_zero)
  have hfil0 : Finset.univ.filter (· ≠ (0 : Fin 2)) = ({1} : Finset (Fin 2)) := by decide
  have hfil1 : Finset.univ.filter (· ≠ (1 : Fin 2)) = ({0} : Finset (Fin 2)) := by decide
  refine ⟨⟨fun t => ?_, fun t => ?_⟩, ?_⟩
  · intro i j hij
    rw [hPsi]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hyny t
    · exact fun h => hyny t h.symm
    · exact absurd rfl hij
  · rw [hPsi, hasDerivAt_pi]
    intro i
    fin_cases i
    · have e : pairField (lam / N) (rieszForce 0) (pairConfig (y t) (v t)) 0 =
          (v t, (lam / N) • rieszForce 0 (y t - -y t)) := by
        simp only [pairField]
        rw [hfil0, Finset.sum_singleton]
        rfl
      show HasDerivAt (fun t => (y t, v t))
        (pairField (lam / N) (rieszForce 0) (pairConfig (y t) (v t)) 0) t
      rw [e]
      exact (hy t).prodMk (hv t)
    · have e : pairField (lam / N) (rieszForce 0) (pairConfig (y t) (v t)) 1 =
          (-v t, -((lam / N) • rieszForce 0 (y t - -y t))) := by
        simp only [pairField]
        rw [hfil1, Finset.sum_singleton]
        show (-v t, (lam / N) • rieszForce 0 (-y t - y t)) = _
        rw [show -y t - y t = -(y t - -y t) by abel, rieszForce_neg', smul_neg]
      show HasDerivAt (fun t => (-y t, -v t))
        (pairField (lam / N) (rieszForce 0) (pairConfig (y t) (v t)) 1) t
      rw [e]
      exact (hy t).neg.prodMk (hv t).neg
  · have hR0 : pairR0 0 lam N k.1 k.2.1 = lr κ k.1 := by simp only [pairR0, ↓reduceIte, lr, κ]
    have hV0 : pairV0 0 lam N k.1 k.2.1 = Real.sqrt κ * k.2.1 := by
      simp only [pairV0, ↓reduceIte, κ]
    have hsk : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
    have hu : lu κ k.2.2.2.2 (pairTau 0 lam N k.1 k.2.1 k.2.2.2.2) k.1 = 0 := by
      simp only [pairTau, ↓reduceIte, lu]
      rw [hR0, ← hκdef]
      have := (lr_pos κ k.1).ne'
      field_simp
      ring
    rw [hPsi]
    show pairConfig (y _) (v _) = _
    simp only [hydef, hvdef, lpos, lvel, hu, hP.init, hP.initv, hR0, hV0]
    congr 1
    · simp [planeMap]
    · simp [planeMap, mul_comm]

/-- Conjunct (a) of I1-C2: on the domain, `Psi lam N k` is the pair orbit, and the only one. -/
theorem Psi_spec {d : ℕ} {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 0 < N) {k : PairParam d}
    (hk : IsPairParamDomain 0 k) :
    IsPairOrbit 0 lam N k (Psi lam N k) ∧
      ∀ w : ℝ → Config d 2, IsPairOrbit 0 lam N k w → w = Psi lam N k :=
  ⟨isPairOrbit_Psi hlam hN hk, fun _ hw =>
    Impl.LaneD.PairUnique.isPairOrbit_eq hw (isPairOrbit_Psi hlam hN hk)⟩

end KineticRiesz.Impl.LaneG.I1C2
