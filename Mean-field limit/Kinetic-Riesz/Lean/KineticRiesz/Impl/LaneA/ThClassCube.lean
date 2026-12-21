module

public import KineticRiesz.Impl.LaneA.ThClassTorusLift
public import KineticRiesz.Frozen.LaneF.GridAngle
public import KineticRiesz.Frozen.LaneF.PlaneRadius

/-!
# th:class TC-17b (author A): the ordinary cube versus `J` (l.3955-3966)

`|m^{-q} ∑_{α∈G} K_s(x - O_α x') - J(x,x')| ≲ D^{-s-1} ((1 + 2e^{-cmD}/(1 - e^{-cmD}))^q - 1)`.
The statement of `tc17b_cube` is the TC-17b text of the accepted interface `shared/TC17_19_interface.lean.txt`
(fce11d8c), second `example`, verbatim.

Route (B3, B5): the torus lift `gT` (ThClassTorusLift) has Fourier coefficients
`‖ĝ(k)‖ ≤ 2^{(s+4)/2} D^{-s-1} e^{-ρ|k_ℓ|}` by the contour shift of TC-17a (`norm_fourier_box_le`) applied to the
order-zero Taylor coefficient `psiM … 0` on the strip `|Im| ≤ ρ = c₁D` (`psiM_strip`, sup bound instead of the
box integral), then the aliasing identity `m^{-q} ∑_α g(α/m) = ∑_h ĝ(mh)` (ThClassAlias) and the closed-form lattice
sum `∑_{h≠0} r^{|h|₁} ≤ (1 + 2r/(1-r))^q - 1`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Complex

namespace KineticRiesz.Impl.LaneA.ThClassCube

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneA.ThClassStrip KineticRiesz.Impl.LaneA.ThClassAlias

variable {d : ℕ}

theorem volume_real_tbox (n : ℕ) :
    (volume : Measure (Fin n → ℝ)).real (tbox n) = (2 * Real.pi) ^ n := by
  rw [measureReal_def, tbox, Set.pi_univ_Icc, Real.volume_Icc_pi]
  simp only [sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  rw [ENNReal.toReal_ofReal (by positivity)]

theorem psiM_zero_real (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d)
    (v0 : Fin 0 → (Fin q → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ))) (α : Fin q → ℝ) :
    psiM s q hq x x' 0 v0 (fun j => (α j : ℂ)) = cι (phiK s q hq x x' α) := by
  unfold psiM
  rw [iteratedFDeriv_zero_apply]
  have hc0 : cι (0 : Pos d) = 0 := by funext i; simp [cι]
  have h0 : ((fun j => (α j : ℂ)), (0 : (Fin d → ℂ) × (Fin d → ℂ))) =
      ((fun j => (α j : ℂ)), (cι (0 : Pos d), cι (0 : Pos d))) := by
    rw [hc0]; rfl
  rw [h0, cG_real]
  unfold phiK
  rw [show planeRotation q hq α 0 = 0 by rw [← KineticRiesz.Impl.LaneF.rotCLM_apply, map_zero]]
  simp

/-- B3: exponential decay of the Fourier coefficients of the torus lift. -/
theorem norm_mFourierCoeff_gT_le (s : ℝ) (hs : 0 ≤ s) (n : ℕ) (hq : 2 * (n + 1) ≤ d) (x x' : Pos d) {b ρ : ℝ}
    (hb : ∀ α, b ≤ ‖x - planeRotation (n + 1) hq α x'‖) (hb0 : 0 < b) (hρ : 0 < ρ) (hρ1 : 2 * ρ ≤ 1)
    (hρb : 2 * ρ * (8 * ‖x'‖ + 11) ≤ b / (8 * d)) (k : Fin (n + 1) → ℤ) (l : Fin (n + 1)) :
    ‖UnitAddTorus.mFourierCoeff (gT s (n + 1) hq x x') k‖ ≤
      Real.exp (-(ρ * |(k l : ℝ)|)) * (2 ^ ((s + 4) / 2) * b ^ (-(s + 1))) := by
  have hp : ∀ α, x - planeRotation (n + 1) hq α x' ≠ 0 := fun α => norm_pos_iff.1 (hb0.trans_le (hb α))
  have hρp : ∀ α, 2 * ρ * (8 * ‖x'‖ + 11) ≤ ‖x - planeRotation (n + 1) hq α x'‖ / (8 * d) := fun α =>
    hρb.trans (div_le_div_of_nonneg_right (hb α) (by positivity))
  set v0 : Fin 0 → (Fin (n + 1) → ℂ) × ((Fin d → ℂ) × (Fin d → ℂ)) := fun i => i.elim0 with hv0
  set ψ := psiM s (n + 1) hq x x' 0 v0 with hψ
  set P : ℝ := 2 ^ ((s + 4) / 2) with hP
  have hstrip := fun α (c : ℝ) (hc : |c| ≤ ρ) =>
    psiM_strip s hs (n + 1) hq x x' α (hp α) hρ hρ1 (hρp α) l hc 0 v0
  have hdiff : ∀ (α : Fin (n + 1) → ℝ) (c : ℝ), |c| ≤ ρ → DifferentiableAt ℂ ψ (cshift α l c) :=
    fun α c hc => psiM_differentiableAt s (n + 1) hq x x' 0 v0 _ (hstrip α c hc).1
  have hbound : ∀ α ∈ tbox (n + 1), ∀ c : ℝ, |c| ≤ ρ →
      ‖ψ (cshift α l c)‖ ≤ (fun _ : Fin (n + 1) → ℝ => P * b ^ (-(s + 1))) α := by
    intro α _ c hc
    have h := (hstrip α c hc).2
    simp only [CharP.cast_eq_zero, zero_div, pow_zero, mul_one, Fin.prod_univ_zero] at h
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hb0 (hb α) (by linarith)) (by positivity)
  have h := norm_fourier_box_le l k hρ.le hdiff (fun z => psiM_periodic s (n + 1) hq x x' 0 v0 z l)
    continuousOn_const hbound
  simp only [hψ, psiM_zero_real] at h
  rw [setIntegral_const, volume_real_tbox, smul_eq_mul] at h
  rw [mFourierCoeff_gT, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hpi : 0 < (2 * Real.pi) ^ (n + 1) := by positivity
  calc ((2 * Real.pi) ^ (n + 1))⁻¹ * ‖∫ α in tbox (n + 1),
        Complex.exp (-((∑ j, (k j : ℝ) * α j : ℝ) : ℂ) * I) • cι (phiK s (n + 1) hq x x' α)‖
      ≤ ((2 * Real.pi) ^ (n + 1))⁻¹ *
          (Real.exp (-(ρ * |(k l : ℝ)|)) * ((2 * Real.pi) ^ (n + 1) * (P * b ^ (-(s + 1))))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = Real.exp (-(ρ * |(k l : ℝ)|)) * (P * b ^ (-(s + 1))) := by
        field_simp

theorem summable_pow_l1 {q : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun h : Fin q → ℤ => r ^ (∑ l, (h l).natAbs) :=
  summable_of_sum_le (fun _ => pow_nonneg hr0 _) (sum_pow_l1_le hr0 hr1)

/-- B5 core: the aliasing error for a continuous vector-valued `g` with `‖ĝ(k)‖ ≤ A r₀^{|k|₁}`. -/
theorem alias_error_le {q n : ℕ} (g : UnitAddTorus (Fin q) → (Fin n → ℂ)) (hg : Continuous g) {A r0 : ℝ}
    (hA : 0 ≤ A) (hr0 : 0 ≤ r0) (hr1 : r0 < 1)
    (hdec : ∀ k, ‖UnitAddTorus.mFourierCoeff g k‖ ≤ A * r0 ^ (∑ l, (k l).natAbs)) (m : ℕ) (hm : 0 < m) :
    ‖((m : ℂ) ^ q)⁻¹ • ∑ α : Fin q → Fin m, g (gridPt m α) - UnitAddTorus.mFourierCoeff g 0‖ ≤
      A * ((1 + 2 * r0 ^ m / (1 - r0 ^ m)) ^ q - 1) := by
  classical
  set r : ℝ := r0 ^ m with hr
  have hrr0 : 0 ≤ r := pow_nonneg hr0 m
  have hrr1 : r < 1 := pow_lt_one₀ hr0 hr1 hm.ne'
  -- coordinates
  have hsumm : ∀ i : Fin n, Summable (UnitAddTorus.mFourierCoeff
      (⟨fun t => g t i, (continuous_apply i).comp hg⟩ : C(UnitAddTorus (Fin q), ℂ))) := by
    intro i
    refine Summable.of_norm_bounded ((summable_pow_l1 hr0 hr1).mul_left A) fun k => ?_
    change ‖UnitAddTorus.mFourierCoeff (fun t => g t i) k‖ ≤ _
    rw [mFourierCoeff_coord g hg i k]
    exact (norm_le_pi_norm _ i).trans (hdec k)
  set S : Fin n → ℂ := ((m : ℂ) ^ q)⁻¹ • ∑ α : Fin q → Fin m, g (gridPt m α) with hS
  set f : (Fin q → ℤ) → (Fin n → ℂ) := fun h => UnitAddTorus.mFourierCoeff g ((m : ℤ) • h) with hf
  have hfS : HasSum f S := by
    refine Pi.hasSum.2 fun i => ?_
    have h := hasSum_alias (⟨fun t => g t i, (continuous_apply i).comp hg⟩ : C(UnitAddTorus (Fin q), ℂ))
      (hsumm i) m hm
    have e1 : ∀ h : Fin q → ℤ, UnitAddTorus.mFourierCoeff
        (⟨fun t => g t i, (continuous_apply i).comp hg⟩ : C(UnitAddTorus (Fin q), ℂ)) ((m : ℤ) • h) = f h i :=
      fun h => mFourierCoeff_coord g hg i _
    simp only [e1] at h
    convert h using 1
    simp only [hS, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rfl
  have hf0 : f 0 = UnitAddTorus.mFourierCoeff g 0 := by simp [hf]
  have hfS' : HasSum (fun h => if h = 0 then 0 else f h) (S - f 0) := by
    convert hfS.sub (hasSum_ite_eq (0 : Fin q → ℤ) (f 0)) using 1
    funext h
    split_ifs with h0
    · subst h0; simp
    · simp
  set G : (Fin q → ℤ) → ℝ := fun h => if h = 0 then 0 else A * r ^ (∑ l, (h l).natAbs) with hG
  have hGs : Summable G := by
    refine Summable.of_nonneg_of_le (fun h => ?_) (fun h => ?_) ((summable_pow_l1 hrr0 hrr1).mul_left A)
    · simp only [hG]; split_ifs <;> positivity
    · simp only [hG]; split_ifs
      · positivity
      · exact le_rfl
  have hbd : ∀ h, ‖(if h = 0 then 0 else f h : Fin n → ℂ)‖ ≤ G h := by
    intro h
    simp only [hG]
    split_ifs with h0
    · simp
    · refine (hdec _).trans (le_of_eq ?_)
      congr 1
      rw [hr, ← pow_mul]
      congr 1
      simp only [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
      rw [Finset.mul_sum]
  have hZ : 0 ≤ (1 + 2 * r / (1 - r)) ^ q - 1 := by
    have : 1 ≤ 1 + 2 * r / (1 - r) := by
      have : 0 ≤ 2 * r / (1 - r) := div_nonneg (by positivity) (by linarith)
      linarith
    linarith [one_le_pow₀ (n := q) this]
  rw [← hf0]
  refine (hfS'.norm_le_of_bounded hGs.hasSum hbd).trans ?_
  refine tsum_le_of_sum_le' (mul_nonneg hA hZ) fun T => ?_
  have hT : ∑ h ∈ T, G h = A * ∑ h ∈ T, (if h = 0 then 0 else r ^ (∑ l, (h l).natAbs)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [hG]; split_ifs <;> simp
  rw [hT]
  exact mul_le_mul_of_nonneg_left (sum_pow_l1_ne_zero_le hrr0 hrr1 T) hA

/-- The lift at a grid point is the kernel at the grid angle. -/
theorem gT_gridPt (s : ℝ) (n : ℕ) (hq : 2 * (n + 1) ≤ d) (x x' : Pos d) (m : ℕ)
    (α : GridIdx (fun _ : Fin (n + 1) => m)) :
    gT s (n + 1) hq x x' (gridPt m α) = cι (rieszForce s (x - planeRotation (n + 1) hq (gridAngle α) x')) := by
  unfold gridPt
  rw [gT_coe]
  unfold phiK
  congr 4
  funext l
  simp only [Pi.smul_apply, smul_eq_mul, gridAngle]
  ring

/-- TC-17b (l.3955-3966). The statement is the TC-17b text of the accepted interface
`shared/TC17_19_interface.lean.txt` (fce11d8c), second `example`, verbatim. -/
theorem tc17b_cube :
  ∀ (d q : ℕ) (s : ℝ) (hq : 2 * q ≤ d), 0 ≤ s → s < (d : ℝ) - 1 → 2 ≤ d - q → 0 < q →
  ∀ K : Set (Pos d), IsCompact K → ∀ δ : ℝ, 0 < δ →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ x ∈ K, ∀ x' ∈ K, (∀ l, δ ≤ planeRadius q hq l x) → (∀ l, δ ≤ planeRadius q hq l x') →
    0 < gridDist q hq x x' → ∀ m : ℕ, 0 < m →
      ‖((m : ℝ) ^ q)⁻¹ • ∑ α : GridIdx (fun _ : Fin q => m),
          rieszForce s (x - planeRotation q hq (gridAngle α) x') - angAvgForce s q hq x x'‖ ≤
        C * gridDist q hq x x' ^ (-(s + 1)) *
          ((1 + 2 * Real.exp (-(c * m * gridDist q hq x x')) /
              (1 - Real.exp (-(c * m * gridDist q hq x x')))) ^ q - 1) := by
  intro d q s hq hs0 _ _ hq0 K hK δ _
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set R' : ℝ := max R 0 with hR'def
  have hR' : 0 ≤ R' := le_max_right _ _
  set M : ℝ := 2 * R' with hMdef
  have hM : 0 ≤ M := by rw [hMdef]; linarith
  set Q : ℝ := 8 * d * (8 * R' + 11) * (M + 1) with hQdef
  have hQ1 : M + 1 ≤ Q := by
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have : (1 : ℝ) ≤ 8 * d * (8 * R' + 11) := by nlinarith
    rw [hQdef]; nlinarith
  have hQ : 0 < Q := by linarith
  set c₁ : ℝ := 1 / (2 * Q) with hc₁def
  have hc₁ : 0 < c₁ := by positivity
  set P : ℝ := (2 : ℝ) ^ ((s + 4) / 2) with hPdef
  have hP : 0 ≤ P := by positivity
  set L : ℝ := ‖(reL : (Fin d → ℂ) →L[ℝ] Pos d)‖ with hL
  have hL0 : 0 ≤ L := norm_nonneg _
  have hqpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  refine ⟨L * P + 1, c₁ / ((n + 1 : ℕ) : ℝ), add_pos_of_nonneg_of_pos (mul_nonneg hL0 hP) one_pos,
    by positivity, ?_⟩
  intro x hx x' hx' _ _ hD m hm
  set b : ℝ := gridDist (n + 1) hq x x' with hbdef
  set ρ : ℝ := c₁ * b with hρdef
  have hρ : 0 < ρ := by positivity
  have hb : ∀ α, b ≤ ‖x - planeRotation (n + 1) hq α x'‖ :=
    KineticRiesz.Impl.LaneF.gridDist_le_dist_rot (n + 1) hq x x'
  have hp : ∀ α, x - planeRotation (n + 1) hq α x' ≠ 0 := fun α => norm_pos_iff.1 (hD.trans_le (hb α))
  have hx'R : ‖x'‖ ≤ R' := (hR x' hx').trans (le_max_left _ _)
  have hxR : ‖x‖ ≤ R' := (hR x hx).trans (le_max_left _ _)
  have hbM : b ≤ M := by
    refine (hb 0).trans ?_
    calc ‖x - planeRotation (n + 1) hq 0 x'‖ ≤ ‖x‖ + ‖planeRotation (n + 1) hq 0 x'‖ := norm_sub_le _ _
      _ = ‖x‖ + ‖x'‖ := by rw [KineticRiesz.Impl.LaneF.norm_planeRotation]
      _ ≤ M := by rw [hMdef]; linarith
  have hkey : 2 * ρ * Q = b := by rw [hρdef, hc₁def]; field_simp
  have hρ1 : 2 * ρ ≤ 1 := by nlinarith
  have hρb : 2 * ρ * (8 * ‖x'‖ + 11) ≤ b / (8 * d) := by
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    rw [le_div_iff₀ (mul_pos (by norm_num) hdpos)]
    have h2 : 2 * ρ * (8 * ‖x'‖ + 11) * (8 * d) ≤ 2 * ρ * (8 * R' + 11) * (8 * d) := by
      gcongr
    have h3 : 2 * ρ * (8 * R' + 11) * (8 * d) ≤ 2 * ρ * Q := by
      rw [hQdef]
      have : 0 ≤ 2 * ρ * (8 * R' + 11) * (8 * d) := by positivity
      nlinarith
    linarith
  -- B3 in the `r₀^{|k|₁}` form
  set A : ℝ := P * b ^ (-(s + 1)) with hA
  have hA0 : 0 ≤ A := by positivity
  set r0 : ℝ := Real.exp (-(c₁ / ((n + 1 : ℕ) : ℝ) * b)) with hr0
  have hr00 : 0 ≤ r0 := (Real.exp_pos _).le
  have hr01 : r0 < 1 := Real.exp_lt_one_iff.2 (by
    have : 0 < c₁ / ((n + 1 : ℕ) : ℝ) * b := by positivity
    linarith)
  have hdec : ∀ k, ‖UnitAddTorus.mFourierCoeff (gT s (n + 1) hq x x') k‖ ≤ A * r0 ^ (∑ l, (k l).natAbs) := by
    intro k
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun i => |(k i : ℝ)|) Finset.univ_nonempty
    have h1 := norm_mFourierCoeff_gT_le s hs0 n hq x x' hb hD hρ hρ1 hρb k l
    have hE := exp_argmax_le (Nat.succ_pos n) k l (fun i => hl i (Finset.mem_univ i)) hc₁.le hD.le
    have hpow : Real.exp (-(c₁ / ((n + 1 : ℕ) : ℝ) * b * ∑ i, ((k i).natAbs : ℝ))) =
        r0 ^ (∑ l, (k l).natAbs) := by
      rw [hr0, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hpow] at hE
    calc ‖UnitAddTorus.mFourierCoeff (gT s (n + 1) hq x x') k‖
        ≤ Real.exp (-(ρ * |(k l : ℝ)|)) * A := h1
      _ ≤ r0 ^ (∑ l, (k l).natAbs) * A := by
          refine mul_le_mul_of_nonneg_right ?_ hA0
          rw [hρdef]; exact hE
      _ = A * r0 ^ (∑ l, (k l).natAbs) := mul_comm _ _
  have hal := alias_error_le (gT s (n + 1) hq x x') (continuous_gT s (n + 1) hq x x' hp) hA0 hr00 hr01 hdec m hm
  rw [mFourierCoeff_gT_zero s (n + 1) hq x x' hp] at hal
  have hrm : r0 ^ m = Real.exp (-(c₁ / ((n + 1 : ℕ) : ℝ) * m * b)) := by
    rw [hr0, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hrm] at hal
  -- identify the complexified error
  set E : Pos d := ((m : ℝ) ^ (n + 1))⁻¹ • ∑ α : GridIdx (fun _ : Fin (n + 1) => m),
      rieszForce s (x - planeRotation (n + 1) hq (gridAngle α) x') - angAvgForce s (n + 1) hq x x' with hE
  have hcE : cι E = ((m : ℂ) ^ (n + 1))⁻¹ • ∑ α : Fin (n + 1) → Fin m, gT s (n + 1) hq x x' (gridPt m α) -
      cι (angAvgForce s (n + 1) hq x x') := by
    rw [hE, ← cιL_apply, map_sub, map_smul, map_sum]
    simp only [cιL_apply, gT_gridPt]
    congr 1
    funext i
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    rfl
  have hEn : ‖E‖ ≤ L * ‖cι E‖ := by
    calc ‖E‖ = ‖(reL : (Fin d → ℂ) →L[ℝ] Pos d) (cι E)‖ := by rw [reL_cι]
      _ ≤ L * ‖cι E‖ := (reL : (Fin d → ℂ) →L[ℝ] Pos d).le_opNorm _
  rw [← hcE] at hal
  set Z : ℝ := (1 + 2 * Real.exp (-(c₁ / ((n + 1 : ℕ) : ℝ) * m * b)) /
      (1 - Real.exp (-(c₁ / ((n + 1 : ℕ) : ℝ) * m * b)))) ^ (n + 1) - 1 with hZ
  have hZ0 : 0 ≤ Z := by
    have hlt : Real.exp (-(c₁ / ((n + 1 : ℕ) : ℝ) * m * b)) < 1 := by
      rw [← hrm]; exact pow_lt_one₀ hr00 hr01 hm.ne'
    have : 1 ≤ 1 + 2 * Real.exp (-(c₁ / ((n + 1 : ℕ) : ℝ) * m * b)) /
        (1 - Real.exp (-(c₁ / ((n + 1 : ℕ) : ℝ) * m * b))) := by
      have : 0 ≤ 2 * Real.exp (-(c₁ / ((n + 1 : ℕ) : ℝ) * m * b)) /
          (1 - Real.exp (-(c₁ / ((n + 1 : ℕ) : ℝ) * m * b))) :=
        div_nonneg (by positivity) (by linarith)
      linarith
    rw [hZ]; linarith [one_le_pow₀ (n := n + 1) this]
  have hbpow : 0 ≤ b ^ (-(s + 1)) := Real.rpow_nonneg hD.le _
  calc ‖E‖ ≤ L * ‖cι E‖ := hEn
    _ ≤ L * (A * Z) := mul_le_mul_of_nonneg_left hal hL0
    _ = (L * P) * b ^ (-(s + 1)) * Z := by rw [hA]; ring
    _ ≤ (L * P + 1) * b ^ (-(s + 1)) * Z := by gcongr; linarith

end KineticRiesz.Impl.LaneA.ThClassCube
