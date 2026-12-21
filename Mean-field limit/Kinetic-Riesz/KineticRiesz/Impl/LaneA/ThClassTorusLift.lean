module

public import KineticRiesz.Impl.LaneA.ThClassAlias
public import KineticRiesz.Impl.LaneA.ThClassStrip
public import KineticRiesz.Frozen.LaneF.AngAvgForce

/-!
# th:class TC-17b layers B1, B2, B4 (author A): the angular kernel on the torus

For fixed `x, x'` with `x - O_α x' ≠ 0` for all `α`:
- `rotT`: the plane rotations parametrized by the torus `UnitAddTorus (Fin q)` (cosines and sines read off
  `fourier 1`), with `rotT (y mod 1) = O_{2πy}` (`rotT_coe`);
- `gT t = ι K_s(x - rotT t x')` is continuous on the torus (`continuous_gT`);
- B2 `mFourierCoeff_gT`: `ĝ(k) = (2π)^{-q} ∫_{[0,2π]^q} e^{-ik·α} ι K_s(x - O_α x') dα`;
- B4 `mFourierCoeff_gT_zero`: `ĝ(0) = ι J(x,x')` (the frozen `angAvgForce`);
- `mFourierCoeff_coord`: coefficients commute with coordinates (for the scalar aliasing identity).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Complex

namespace KineticRiesz.Impl.LaneA.ThClassCube

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneA.ThClassStrip

variable {d : ℕ}

/-- Plane rotations with prescribed cosines `u` and sines `w` (the formula of `planeRotation`). -/
noncomputable def rotCS (q : ℕ) (hq : 2 * q ≤ d) (u w : Fin q → ℝ) (x : Pos d) : Pos d :=
  WithLp.toLp 2 (fun i : Fin d =>
    if h : i.val / 2 < q then
      if he : i.val % 2 = 0 then
        u ⟨i.val / 2, h⟩ * x.ofLp i - w ⟨i.val / 2, h⟩ * x.ofLp ⟨i.val + 1, by omega⟩
      else
        w ⟨i.val / 2, h⟩ * x.ofLp ⟨i.val - 1, by omega⟩ + u ⟨i.val / 2, h⟩ * x.ofLp i
    else x.ofLp i)

theorem rotCS_cos_sin (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (x : Pos d) :
    rotCS q hq (fun l => Real.cos (α l)) (fun l => Real.sin (α l)) x = planeRotation q hq α x := rfl

/-- The plane rotations parametrized by the torus. -/
noncomputable def rotT (q : ℕ) (hq : 2 * q ≤ d) (t : UnitAddTorus (Fin q)) (x : Pos d) : Pos d :=
  rotCS q hq (fun l => (fourier (T := 1) 1 (t l)).re) (fun l => (fourier (T := 1) 1 (t l)).im) x

theorem fourier_one_coe (y : ℝ) :
    fourier (T := 1) 1 (y : AddCircle (1 : ℝ)) = Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

theorem rotT_coe (q : ℕ) (hq : 2 * q ≤ d) (y : Fin q → ℝ) (x : Pos d) :
    rotT q hq (fun l => (y l : AddCircle (1 : ℝ))) x = planeRotation q hq (fun l => 2 * Real.pi * y l) x := by
  rw [← rotCS_cos_sin]
  unfold rotT
  simp only [fourier_one_coe, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]

theorem continuous_rotT (q : ℕ) (hq : 2 * q ≤ d) (x : Pos d) :
    Continuous fun t : UnitAddTorus (Fin q) => rotT q hq t x := by
  have hre : ∀ l : Fin q, Continuous fun t : UnitAddTorus (Fin q) => (fourier (T := 1) 1 (t l)).re :=
    fun l => Complex.continuous_re.comp ((fourier (T := 1) 1).continuous.comp (continuous_apply l))
  have him : ∀ l : Fin q, Continuous fun t : UnitAddTorus (Fin q) => (fourier (T := 1) 1 (t l)).im :=
    fun l => Complex.continuous_im.comp ((fourier (T := 1) 1).continuous.comp (continuous_apply l))
  unfold rotT rotCS
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  split_ifs with h he
  · exact ((hre _).mul continuous_const).sub ((him _).mul continuous_const)
  · exact ((him _).mul continuous_const).add ((hre _).mul continuous_const)
  · exact continuous_const

theorem torus_surj {q : ℕ} (t : UnitAddTorus (Fin q)) : ∃ y : Fin q → ℝ, t = fun l => (y l : AddCircle (1 : ℝ)) :=
  ⟨fun l => (QuotientAddGroup.mk_surjective (t l)).choose,
    funext fun l => ((QuotientAddGroup.mk_surjective (t l)).choose_spec).symm⟩

/-- The angular kernel `α ↦ K_s(x - O_α x')`. -/
noncomputable def phiK (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (α : Fin q → ℝ) : Pos d :=
  rieszForce s (x - planeRotation q hq α x')

/-- Its lift to the torus (complexified coordinates). -/
noncomputable def gT (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (t : UnitAddTorus (Fin q)) : Fin d → ℂ :=
  cι (rieszForce s (x - rotT q hq t x'))

theorem gT_coe (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (y : Fin q → ℝ) :
    gT s q hq x x' (fun l => (y l : AddCircle (1 : ℝ))) = cι (phiK s q hq x x' ((2 * Real.pi) • y)) := by
  unfold gT phiK
  rw [rotT_coe]
  rfl

theorem continuous_phiK (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d)
    (hp : ∀ α, x - planeRotation q hq α x' ≠ 0) : Continuous (phiK s q hq x x') := by
  refine continuous_iff_continuousAt.2 fun α => ?_
  have hc : Continuous fun α : Fin q → ℝ => x - planeRotation q hq α x' :=
    continuous_const.sub (KineticRiesz.Impl.LaneF.continuous_planeRotation q hq x')
  exact ContinuousAt.comp (g := rieszForce s) (f := fun α : Fin q → ℝ => x - planeRotation q hq α x')
    (KineticRiesz.Impl.LaneF.contDiffAt_rieszForce s (hp α) (n := 0)).continuousAt hc.continuousAt

theorem continuous_gT (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d)
    (hp : ∀ α, x - planeRotation q hq α x' ≠ 0) : Continuous (gT s q hq x x') := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨y, rfl⟩ := torus_surj t
  have hne : x - rotT q hq (fun l => (y l : AddCircle (1 : ℝ))) x' ≠ 0 := by
    rw [rotT_coe]; exact hp _
  have hc : Continuous fun t : UnitAddTorus (Fin q) => x - rotT q hq t x' :=
    continuous_const.sub (continuous_rotT q hq x')
  exact (cιL : Pos d →L[ℝ] (Fin d → ℂ)).continuous.continuousAt.comp
    (ContinuousAt.comp (g := rieszForce s) (f := fun t : UnitAddTorus (Fin q) => x - rotT q hq t x')
      (KineticRiesz.Impl.LaneF.contDiffAt_rieszForce s hne (n := 0)).continuousAt hc.continuousAt)

/-- Change of variables `α = 2πy` from the unit `Ioc` box to `tbox`. -/
theorem integral_unit_box_scale {q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (Fin q → ℝ) → E) :
    ∫ y in {y : Fin q → ℝ | ∀ i, y i ∈ Ioc ((0 : Fin q → ℝ) i) ((0 : Fin q → ℝ) i + 1)},
        F ((2 * Real.pi) • y) =
      ((2 * Real.pi) ^ q)⁻¹ • ∫ α in tbox q, F α := by
  have hpi : 0 < 2 * Real.pi := by positivity
  set S2 : Set (Fin q → ℝ) := Set.pi univ (fun _ : Fin q => Ioc (0 : ℝ) (2 * Real.pi)) with hS2
  have hS1 : {y : Fin q → ℝ | ∀ i, y i ∈ Ioc ((0 : Fin q → ℝ) i) ((0 : Fin q → ℝ) i + 1)} =
      (fun y : Fin q → ℝ => (2 * Real.pi) • y) ⁻¹' S2 := by
    ext y
    simp only [Pi.zero_apply, zero_add, mem_ofPred_eq, mem_Ioc, hS2, mem_preimage, mem_pi, mem_univ,
      Pi.smul_apply, smul_eq_mul, forall_const]
    refine forall_congr' fun i => ?_
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by positivity, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨pos_of_mul_pos_right h1 hpi.le, by nlinarith⟩
  have hmS2 : MeasurableSet S2 := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hmS1 : MeasurableSet ((fun y : Fin q → ℝ => (2 * Real.pi) • y) ⁻¹' S2) :=
    hmS2.preimage (measurable_const_smul _)
  rw [hS1, ← integral_indicator hmS1]
  have hind : ∀ y : Fin q → ℝ, ((fun y : Fin q → ℝ => (2 * Real.pi) • y) ⁻¹' S2).indicator
      (fun y => F ((2 * Real.pi) • y)) y = S2.indicator F ((2 * Real.pi) • y) := fun y =>
    Set.indicator_comp_right (fun y : Fin q → ℝ => (2 * Real.pi) • y) (g := F)
  simp_rw [hind]
  rw [Measure.integral_comp_smul (μ := (volume : Measure (Fin q → ℝ))) (S2.indicator F) (2 * Real.pi),
    Module.finrank_fin_fun, integral_indicator hmS2]
  have hae : S2 =ᵐ[(volume : Measure (Fin q → ℝ))] tbox q := by
    rw [hS2, tbox, Set.pi_univ_Icc]
    exact Measure.univ_pi_Ioc_ae_eq_Icc
  rw [setIntegral_congr_set hae, abs_of_pos (by positivity)]

/-- The monomial `mFourier n` at a lifted point. -/
theorem mFourier_coe {q : ℕ} (n : Fin q → ℤ) (y : Fin q → ℝ) :
    UnitAddTorus.mFourier n (fun l => (y l : AddCircle (1 : ℝ))) =
      Complex.exp (((∑ j, (n j : ℝ) * (2 * Real.pi * y j) : ℝ) : ℂ) * I) := by
  change ∏ i, fourier (n i) ((y i : ℝ) : AddCircle (1 : ℝ)) = _
  rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

/-- B2: the Fourier coefficients of `gT` as `tbox` integrals. -/
theorem mFourierCoeff_gT (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d) (k : Fin q → ℤ) :
    UnitAddTorus.mFourierCoeff (gT s q hq x x') k =
      ((2 * Real.pi) ^ q)⁻¹ • ∫ α in tbox q,
        Complex.exp (-((∑ j, (k j : ℝ) * α j : ℝ) : ℂ) * I) • cι (phiK s q hq x x' α) := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ 0]
  have hpt : ∀ y : Fin q → ℝ,
      UnitAddTorus.mFourier (-k) (fun i => (y i : AddCircle (1 : ℝ))) • gT s q hq x x' (fun i => (y i : AddCircle (1 : ℝ))) =
        (fun α : Fin q → ℝ => Complex.exp (-((∑ j, (k j : ℝ) * α j : ℝ) : ℂ) * I) • cι (phiK s q hq x x' α))
          ((2 * Real.pi) • y) := by
    intro y
    rw [mFourier_coe, gT_coe]
    congr 2
    simp only [Pi.neg_apply, Int.cast_neg, Pi.smul_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib,
      Complex.ofReal_neg]
  simp_rw [hpt]
  exact integral_unit_box_scale (E := Fin d → ℂ)
    (fun α : Fin q → ℝ => Complex.exp (-((∑ j, (k j : ℝ) * α j : ℝ) : ℂ) * I) • cι (phiK s q hq x x' α))

theorem integrableOn_phiK (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d)
    (hp : ∀ α, x - planeRotation q hq α x' ≠ 0) : IntegrableOn (phiK s q hq x x') (tbox q) :=
  (continuous_phiK s q hq x x' hp).continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)

/-- B4: the zero mode is the angular average `J`. -/
theorem mFourierCoeff_gT_zero (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (x x' : Pos d)
    (hp : ∀ α, x - planeRotation q hq α x' ≠ 0) :
    UnitAddTorus.mFourierCoeff (gT s q hq x x') 0 = cι (angAvgForce s q hq x x') := by
  rw [mFourierCoeff_gT]
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, Complex.ofReal_zero, neg_zero,
    Complex.exp_zero, one_smul]
  rw [angAvgForce, ← cιL_apply, map_smul]
  congr 1
  exact (cιL : Pos d →L[ℝ] (Fin d → ℂ)).integral_comp_comm (integrableOn_phiK s q hq x x' hp)

/-- The lift `y ↦ (y mod 1)` is continuous. -/
theorem continuous_torusCoe {q : ℕ} :
    Continuous fun y : Fin q → ℝ => (fun l => (y l : AddCircle (1 : ℝ)) : UnitAddTorus (Fin q)) :=
  continuous_pi fun l => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply l)

/-- Fourier coefficients commute with taking a coordinate. -/
theorem mFourierCoeff_coord {q n : ℕ} (g : UnitAddTorus (Fin q) → (Fin n → ℂ)) (hg : Continuous g) (i : Fin n)
    (k : Fin q → ℤ) :
    UnitAddTorus.mFourierCoeff (fun t => g t i) k = UnitAddTorus.mFourierCoeff g k i := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ 0, UnitAddTorus.mFourierCoeff_eq_integral _ _ 0]
  set S : Set (Fin q → ℝ) := {y : Fin q → ℝ | ∀ i, y i ∈ Ioc ((0 : Fin q → ℝ) i) ((0 : Fin q → ℝ) i + 1)}
  have hc : Continuous fun y : Fin q → ℝ =>
      UnitAddTorus.mFourier (-k) (fun l => (y l : AddCircle (1 : ℝ))) • g (fun l => (y l : AddCircle (1 : ℝ))) :=
    ((UnitAddTorus.mFourier (-k)).continuous.comp continuous_torusCoe).smul (hg.comp continuous_torusCoe)
  have hsub : S ⊆ Icc (0 : Fin q → ℝ) 1 := by
    intro y hy
    exact ⟨fun l => by simpa using (hy l).1.le, fun l => by simpa using (hy l).2⟩
  have hI : IntegrableOn (fun y : Fin q → ℝ =>
      UnitAddTorus.mFourier (-k) (fun l => (y l : AddCircle (1 : ℝ))) • g (fun l => (y l : AddCircle (1 : ℝ)))) S :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set hsub
  have := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).integral_comp_comm hI
  simp only [ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul] at this
  exact this

end KineticRiesz.Impl.LaneA.ThClassCube
