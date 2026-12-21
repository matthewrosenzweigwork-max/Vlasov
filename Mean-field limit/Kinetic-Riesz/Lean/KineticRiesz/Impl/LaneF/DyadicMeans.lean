module

public import KineticRiesz.Impl.LaneF.DyadicBounds
public import KineticRiesz.Impl.LaneF.EstBasic
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.LaneF.IsGridFamily
public import KineticRiesz.Frozen.LaneF.GridWeight
public import KineticRiesz.Frozen.LaneF.PairKernel
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# lem:est, LE-15 (b)-(d): grid-distance volumes, subtracted means, grid weights

(b) `vol{y : D(x,y) ≤ ρ} ≤ C ρ^p` with `p = d - q` (each plane radius ranges over an annulus of area
`O(ρ)`, the `d - 2q` remaining coordinates over intervals of length `2ρ`; l.4150-4153, l.4171-4173).
-/

set_option autoImplicit false

public section

open MeasureTheory Set

namespace KineticRiesz.Impl.LaneF

open KineticRiesz KineticRiesz.LaneF

section Volume

variable {d : ℕ}

/-- `(Fin q ⊕ Fin q) ⊕ Fin (d - 2q) → Fin d`: even plane coordinates, odd plane coordinates, the rest. -/
@[expose] def planeIdxFun (q : ℕ) (hq : 2 * q ≤ d) : (Fin q ⊕ Fin q) ⊕ Fin (d - 2 * q) → Fin d
  | .inl (.inl j) => ⟨2 * j.val, by have := j.isLt; omega⟩
  | .inl (.inr j) => ⟨2 * j.val + 1, by have := j.isLt; omega⟩
  | .inr c => ⟨2 * q + c.val, by have := c.isLt; omega⟩

theorem planeIdxFun_bijective (q : ℕ) (hq : 2 * q ≤ d) : Function.Bijective (planeIdxFun q hq) := by
  constructor
  · rintro ((a | a) | a) ((b | b) | b) h <;>
      simp only [planeIdxFun, Fin.ext_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢ <;>
      omega
  · intro k
    by_cases hk : k.val < 2 * q
    · by_cases h2 : k.val % 2 = 0
      · exact ⟨.inl (.inl ⟨k.val / 2, by omega⟩), Fin.ext (by simp only [planeIdxFun]; omega)⟩
      · exact ⟨.inl (.inr ⟨k.val / 2, by omega⟩), Fin.ext (by simp only [planeIdxFun]; omega)⟩
    · exact ⟨.inr ⟨k.val - 2 * q, by have := k.isLt; omega⟩, Fin.ext (by simp only [planeIdxFun]; omega)⟩

/-- The index equivalence. -/
@[expose] noncomputable def planeIdx (q : ℕ) (hq : 2 * q ≤ d) : (Fin q ⊕ Fin q) ⊕ Fin (d - 2 * q) ≃ Fin d :=
  Equiv.ofBijective _ (planeIdxFun_bijective q hq)

/-- Coordinates adapted to the planes: `y ↦ ((y_{2j}, y_{2j+1})_j, (y_{2q+c})_c)`. -/
@[expose] noncomputable def planeCoord (q : ℕ) (hq : 2 * q ≤ d) (y : Pos d) :
    (Fin q → ℝ × ℝ) × (Fin (d - 2 * q) → ℝ) :=
  ((MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin q)).symm
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin q ⊕ Fin q => ℝ))
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin q ⊕ Fin q) ⊕ Fin (d - 2 * q) => ℝ))
          ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (planeIdx q hq)).symm y.ofLp)).1),
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin q ⊕ Fin q) ⊕ Fin (d - 2 * q) => ℝ))
          ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (planeIdx q hq)).symm y.ofLp)).2)

theorem planeCoord_fst (q : ℕ) (hq : 2 * q ≤ d) (y : Pos d) (j : Fin q) :
    (planeCoord q hq y).1 j = (y.ofLp ⟨2 * j.val, by omega⟩, y.ofLp ⟨2 * j.val + 1, by omega⟩) := by
  simp only [planeCoord, MeasurableEquiv.arrowProdEquivProdArrow, MeasurableEquiv.sumPiEquivProdPi]
  rfl

theorem planeCoord_snd (q : ℕ) (hq : 2 * q ≤ d) (y : Pos d) (c : Fin (d - 2 * q)) :
    (planeCoord q hq y).2 c = y.ofLp ⟨2 * q + c.val, by omega⟩ := by
  simp only [planeCoord, MeasurableEquiv.sumPiEquivProdPi]
  rfl

theorem measurePreserving_planeCoord (q : ℕ) (hq : 2 * q ≤ d) :
    MeasurePreserving (planeCoord q hq) volume volume := by
  have h0 : MeasurePreserving (fun y : Pos d => y.ofLp) volume volume := PiLp.volume_preserving_ofLp _
  have h1 := (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (planeIdx q hq)).symm
  have h2 := volume_measurePreserving_sumPiEquivProdPi
    (fun _ : (Fin q ⊕ Fin q) ⊕ Fin (d - 2 * q) => ℝ)
  have h3 := (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin q ⊕ Fin q => ℝ))
  have h4 := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin q)).symm
  have h34 := (h4.comp h3).prod (MeasurePreserving.id (volume : Measure (Fin (d - 2 * q) → ℝ)))
  exact (h34.comp h2).comp (h1.comp h0)

/-- The planar annulus `{|(a,b)| - r₀| ≤ ρ}`. -/
@[expose] def annulus (r₀ ρ : ℝ) : Set (ℝ × ℝ) := {p | |Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - r₀| ≤ ρ}

theorem measurableSet_annulus (r₀ ρ : ℝ) : MeasurableSet (annulus r₀ ρ) := by
  refine (isClosed_le ?_ continuous_const).measurableSet
  fun_prop

theorem volume_annulus_le {r₀ ρ : ℝ} (hr₀ : 0 ≤ r₀) (hρ : 0 ≤ ρ) :
    volume (annulus r₀ ρ) ≤ ENNReal.ofReal (4 * Real.pi * ρ * (r₀ + ρ)) := by
  set E : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun u => (u.ofLp 0, u.ofLp 1) with hE
  have hEm : MeasurePreserving E volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  rw [← hEm.measure_preimage (measurableSet_annulus r₀ ρ).nullMeasurableSet]
  have hpre : E ⁻¹' annulus r₀ ρ = {u : EuclideanSpace ℝ (Fin 2) | |‖u‖ - r₀| ≤ ρ} := by
    ext u
    simp only [mem_preimage, annulus, mem_ofPred_eq, hE, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.norm_eq_abs, sq_abs]
  rw [hpre]
  have hπ : 0 ≤ Real.pi := Real.pi_pos.le
  by_cases hc : ρ ≤ r₀
  · have hsub : {u : EuclideanSpace ℝ (Fin 2) | |‖u‖ - r₀| ≤ ρ} ⊆
        Metric.closedBall 0 (r₀ + ρ) \ Metric.ball 0 (r₀ - ρ) := by
      intro u hu
      simp only [mem_ofPred_eq, abs_le] at hu
      simp only [mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt]
      constructor <;> linarith
    refine (measure_mono hsub).trans ?_
    rw [measure_sdiff (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
      (by linarith))) Metric.isOpen_ball.measurableSet.nullMeasurableSet (by simp [ENNReal.mul_eq_top]),
      EuclideanSpace.volume_closedBall_fin_two, EuclideanSpace.volume_ball_fin_two,
      ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_pow (by linarith),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by nlinarith),
      ← ENNReal.ofReal_sub _ (by nlinarith)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_nonneg hπ (mul_nonneg hρ hρ)]
  · push Not at hc
    have hsub : {u : EuclideanSpace ℝ (Fin 2) | |‖u‖ - r₀| ≤ ρ} ⊆ Metric.closedBall 0 (r₀ + ρ) := by
      intro u hu
      simp only [mem_ofPred_eq, abs_le] at hu
      simp only [Metric.mem_closedBall, dist_zero_right]
      linarith
    refine (measure_mono hsub).trans ?_
    rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (by linarith),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1 : (r₀ + ρ) ^ 2 ≤ (r₀ + ρ) * (2 * ρ) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hπ]

/-- (b) The grid-distance ball `{y : D(x,y) ≤ ρ}` has volume `≤ C ρ^{d-q}`. -/
theorem volume_gridDist_le (q : ℕ) (hq : 2 * q ≤ d) (x : Pos d) {R ρ : ℝ} (hR : 0 ≤ R)
    (hxR : ∀ j, planeRadius q hq j x ≤ R) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    volume {y : Pos d | gridDist q hq x y ≤ ρ} ≤
      ENNReal.ofReal ((4 * Real.pi * (R + 1)) ^ q * 2 ^ (d - 2 * q) * ρ ^ (d - q)) := by
  set A : Fin q → Set (ℝ × ℝ) := fun j => annulus (planeRadius q hq j x) ρ
  set B : Fin (d - 2 * q) → Set ℝ := fun c =>
    Icc (x.ofLp ⟨2 * q + c.val, by omega⟩ - ρ) (x.ofLp ⟨2 * q + c.val, by omega⟩ + ρ)
  have hmeas : MeasurableSet (univ.pi A ×ˢ univ.pi B) :=
    (MeasurableSet.univ_pi (fun j => measurableSet_annulus _ _)).prod
      (MeasurableSet.univ_pi (fun c => measurableSet_Icc))
  have hsub : {y : Pos d | gridDist q hq x y ≤ ρ} ⊆ planeCoord q hq ⁻¹' (univ.pi A ×ˢ univ.pi B) := by
    intro y hy
    simp only [mem_ofPred_eq] at hy
    have hD2 : gridDist q hq x y ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (gridDist_nonneg q hq x y) hy 2
    rw [gridDist_sq] at hD2
    have hS1 := Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset (Fin q))) =>
      sq_nonneg (planeRadius q hq j x - planeRadius q hq j y))
    have hS2 := Finset.sum_nonneg (fun c (_ : c ∈ Finset.univ.filter (fun c : Fin d => 2 * q ≤ c.val)) =>
      sq_nonneg (x.ofLp c - y.ofLp c))
    simp only [mem_preimage, mem_prod, mem_univ_pi]
    constructor
    · intro j
      rw [planeCoord_fst]
      have h1 := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin q))) =>
        sq_nonneg (planeRadius q hq j x - planeRadius q hq j y)) (Finset.mem_univ j)
      have h2 : (planeRadius q hq j y - planeRadius q hq j x) ^ 2 ≤ ρ ^ 2 := by nlinarith
      show |planeRadius q hq j y - planeRadius q hq j x| ≤ ρ
      exact abs_le.2 (abs_le_of_sq_le_sq' h2 hρ)
    · intro c
      rw [planeCoord_snd]
      have hc : (⟨2 * q + c.val, by omega⟩ : Fin d) ∈ Finset.univ.filter (fun c : Fin d => 2 * q ≤ c.val) := by
        simp
      have h1 := Finset.single_le_sum (fun c (_ : c ∈ Finset.univ.filter (fun c : Fin d => 2 * q ≤ c.val)) =>
        sq_nonneg (x.ofLp c - y.ofLp c)) hc
      have h2 : (y.ofLp ⟨2 * q + c.val, by omega⟩ - x.ofLp ⟨2 * q + c.val, by omega⟩) ^ 2 ≤ ρ ^ 2 := by
        nlinarith
      obtain ⟨h3, h4⟩ := abs_le_of_sq_le_sq' h2 hρ
      simp only [B, mem_Icc]
      constructor <;> linarith
  refine (measure_mono hsub).trans ?_
  rw [(measurePreserving_planeCoord q hq).measure_preimage hmeas.nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi, volume_pi_pi]
  have hA : ∀ j, volume (A j) ≤ ENNReal.ofReal (4 * Real.pi * (R + 1) * ρ) := by
    intro j
    refine (volume_annulus_le (planeRadius_nonneg q hq j x) hρ).trans (ENNReal.ofReal_le_ofReal ?_)
    have := hxR j
    have : 0 ≤ 4 * Real.pi * ρ := by positivity
    nlinarith
  have hB : ∀ c, volume (B c) = ENNReal.ofReal (2 * ρ) := by
    intro c; simp only [B, Real.volume_Icc]; ring_nf
  calc (∏ j, volume (A j)) * ∏ c, volume (B c)
      ≤ (∏ _j : Fin q, ENNReal.ofReal (4 * Real.pi * (R + 1) * ρ)) *
          ∏ _c : Fin (d - 2 * q), ENNReal.ofReal (2 * ρ) := by
        gcongr with j _ c _
        · exact hA j
        · exact (hB c).le
    _ = ENNReal.ofReal ((4 * Real.pi * (R + 1)) ^ q * 2 ^ (d - 2 * q) * ρ ^ (d - q)) := by
        rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show d - q = q + (d - 2 * q) by omega, pow_add, mul_pow, mul_pow]
        ring

end Volume

/-! ### (c) Integrals against bounded phase densities with bounded support -/

section Means

variable {d : ℕ}

theorem ae_densMeas_of {f : Phase d → ℝ} (hf : Measurable f) {P : Phase d → Prop}
    (h : ∀ z, f z ≠ 0 → P z) : ∀ᵐ z ∂(densMeas f), P z := by
  have hZ : MeasurableSet {z | f z = 0} := hf (measurableSet_singleton 0)
  have h0 : densMeas f {z | f z = 0} = 0 := by
    unfold densMeas
    rw [withDensity_apply _ hZ]
    refine (setLIntegral_congr_fun hZ (fun z hz => by rw [show f z = 0 from hz, ENNReal.ofReal_zero])).trans ?_
    simp
  refine measure_mono_null (fun z hz => ?_) h0
  by_contra hne
  exact hz (h z hne)

/-- Generic integral bound: `∫ |g| dμ_f ≤ C_g M vol{D ≤ ρ} vol(B_R)` when `|g| ≤ C_g 1_{D(x,·) ≤ ρ}` on
the positivity set of `f`, `f ≤ M`, and velocities on that set lie in `B_R`. -/
theorem lintegral_norm_densMeas_le {E : Type*} [NormedAddCommGroup E] (q : ℕ) (hq : 2 * q ≤ d)
    (x : Pos d) {Rr R ρ Cg M : ℝ} (hRr : 0 ≤ Rr) (hxR : ∀ j, planeRadius q hq j x ≤ Rr)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hCg : 0 ≤ Cg) (hM : 0 ≤ M) {f : Phase d → ℝ} (hf : Measurable f)
    (hfM : ∀ z, f z ≤ M) (hfR : ∀ z, f z ≠ 0 → ‖z.2‖ ≤ R) (g : Phase d → E)
    (hg : ∀ z, f z ≠ 0 → ‖g z‖ ≤ Cg * (if gridDist q hq x z.1 ≤ ρ then 1 else 0)) :
    ∫⁻ z, ENNReal.ofReal ‖g z‖ ∂(densMeas f) ≤
      ENNReal.ofReal (Cg * M * ((4 * Real.pi * (Rr + 1)) ^ q * 2 ^ (d - 2 * q) * ρ ^ (d - q)) *
        (volume (Metric.closedBall (0 : Pos d) R)).toReal) := by
  set S : Set (Pos d) := {y | gridDist q hq x y ≤ ρ}
  set B : Set (Pos d) := Metric.closedBall 0 R
  have hS : MeasurableSet S :=
    (isClosed_le ((continuous_gridDist q hq).comp (Continuous.prodMk_right x)) continuous_const).measurableSet
  have hSB : MeasurableSet (S ×ˢ B) := hS.prod Metric.isClosed_closedBall.measurableSet
  unfold densMeas
  refine (lintegral_withDensity_le_lintegral_mul _ hf.ennreal_ofReal _).trans ?_
  have hpt : ∀ z : Phase d, ((fun z => ENNReal.ofReal (f z)) * fun z => ENNReal.ofReal ‖g z‖) z ≤
      ENNReal.ofReal (M * Cg) * (S ×ˢ B).indicator 1 z := by
    intro z
    simp only [Pi.mul_apply]
    by_cases hz : f z = 0
    · rw [hz, ENNReal.ofReal_zero, zero_mul]; exact zero_le
    · have hgz := hg z hz
      by_cases hD : gridDist q hq x z.1 ≤ ρ
      · have hmem : z ∈ S ×ˢ B := ⟨hD, by simpa [B] using hfR z hz⟩
        rw [indicator_of_mem hmem, Pi.one_apply, mul_one, ENNReal.ofReal_mul hM]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hfM z))
          (ENNReal.ofReal_le_ofReal (by simpa [hD] using hgz))
      · simp only [hD, ite_false, mul_zero] at hgz
        rw [norm_le_zero_iff.1 hgz, norm_zero, ENNReal.ofReal_zero, mul_zero]; exact zero_le
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul _ (measurable_one.indicator hSB), lintegral_indicator_one hSB,
    Measure.volume_eq_prod, Measure.prod_prod]
  have hV := volume_gridDist_le q hq x hRr hxR hρ hρ1
  have hBfin : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  rw [← ENNReal.ofReal_toReal hBfin]
  set V := (4 * Real.pi * (Rr + 1)) ^ q * 2 ^ (d - 2 * q) * ρ ^ (d - q)
  have hV0 : 0 ≤ V := by positivity
  calc ENNReal.ofReal (M * Cg) * (volume S * ENNReal.ofReal (volume B).toReal)
      ≤ ENNReal.ofReal (M * Cg) * (ENNReal.ofReal V * ENNReal.ofReal (volume B).toReal) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hV0, ← ENNReal.ofReal_mul (by positivity),
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        congr 1; ring

theorem planeRadius_sub_le (q : ℕ) (hq : 2 * q ≤ d) (j : Fin q) (x x' : Pos d) :
    |planeRadius q hq j x - planeRadius q hq j x'| ≤ ‖x - x'‖ := by
  have h1 := sqrt_sub_sqrt_sq_le (x.ofLp ⟨2 * j.val, by omega⟩) (x.ofLp ⟨2 * j.val + 1, by omega⟩)
    (x'.ofLp ⟨2 * j.val, by omega⟩) (x'.ofLp ⟨2 * j.val + 1, by omega⟩)
  have h2 := norm_sq_eq_split q hq (x - x')
  have h3 := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin q))) =>
    add_nonneg (sq_nonneg ((x - x').ofLp ⟨2 * j.val, by omega⟩))
      (sq_nonneg ((x - x').ofLp ⟨2 * j.val + 1, by omega⟩))) (Finset.mem_univ j)
  have h4 := Finset.sum_nonneg (fun c (_ : c ∈ Finset.univ.filter (fun c : Fin d => 2 * q ≤ c.val)) =>
    sq_nonneg ((x - x').ofLp c))
  simp only [PiLp.sub_apply] at h2 h3 h4
  have h5 : (planeRadius q hq j x - planeRadius q hq j x') ^ 2 ≤ ‖x - x'‖ ^ 2 := by
    simp only [planeRadius]; linarith
  exact abs_le.2 (abs_le_of_sq_le_sq' h5 (norm_nonneg _))

theorem exists_radius_bound (q : ℕ) (hq : 2 * q ≤ d) {K : Set (Pos d)} (hK : IsCompact K) :
    ∃ Rr : ℝ, 0 ≤ Rr ∧ ∀ x ∈ K, ∀ j, planeRadius q hq j x ≤ Rr := by
  obtain ⟨Rr, hRr⟩ := hK.exists_bound_of_continuousOn
    (f := fun x => ∑ j, planeRadius q hq j x)
    (continuous_finsetSum _ (fun j _ => continuous_planeRadius q hq j)).continuousOn
  refine ⟨max Rr 0, le_max_right _ _, fun x hx j => ?_⟩
  have h1 := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin q))) =>
    planeRadius_nonneg q hq j x) (Finset.mem_univ j)
  have h2 := hRr x hx
  rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun j _ => planeRadius_nonneg q hq j x))] at h2
  exact h1.trans (h2.trans (le_max_left _ _))

theorem isFiniteMeasure_densMeas {f : Phase d → ℝ} {M R : ℝ} {K : Set (Pos d)}
    (hK : IsCompact K) (hfM : ∀ z, f z ≤ M) (hfS : ∀ z, f z ≠ 0 → z.1 ∈ K ∧ ‖z.2‖ ≤ R) :
    IsFiniteMeasure (densMeas f) := by
  refine ⟨?_⟩
  have hKB : MeasurableSet (K ×ˢ Metric.closedBall (0 : Pos d) R) :=
    hK.isClosed.measurableSet.prod Metric.isClosed_closedBall.measurableSet
  unfold densMeas
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ z, ENNReal.ofReal (f z) ≤
        ∫⁻ z : Phase d, ENNReal.ofReal M * (K ×ˢ Metric.closedBall (0 : Pos d) R).indicator 1 z := by
        refine lintegral_mono (fun z => ?_)
        by_cases hz : f z = 0
        · rw [hz, ENNReal.ofReal_zero]; exact zero_le
        · obtain ⟨h1, h2⟩ := hfS z hz
          rw [indicator_of_mem (show z ∈ K ×ˢ Metric.closedBall (0 : Pos d) R from ⟨h1, by simpa using h2⟩),
            Pi.one_apply, mul_one]
          exact ENNReal.ofReal_le_ofReal (hfM z)
    _ = ENNReal.ofReal M * volume (K ×ˢ Metric.closedBall (0 : Pos d) R) := by
        rw [lintegral_const_mul _ (measurable_one.indicator hKB), lintegral_indicator_one hKB]
    _ < ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top hK.measure_lt_top measure_closedBall_lt_top)

/-- (c) The subtracted mean `∫ J_b(x,y) dμ(y,w)` is a genuine integral and costs `C M b^{p-a}`. -/
theorem dyadicMean_bound (q : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hq : 2 * q ≤ d) (hp : 2 ≤ d - q)
    (K : Set (Pos d)) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφs : ∀ r, φ r ≠ 0 → r ∈ Icc (1 / 2 : ℝ) 2) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 0 < b → b ≤ 1 / 2 → ∀ (f : Phase d → ℝ) (M : ℝ), Measurable f →
      0 ≤ M → (∀ z, f z ≤ M) →
      (∀ z, f z ≠ 0 → z.1 ∈ K ∧ (∀ j, δ ≤ planeRadius q hq j z.1) ∧ ‖z.2‖ ≤ R) →
      ∀ x ∈ K, (∀ j, δ ≤ planeRadius q hq j x) →
      Integrable (fun y : Phase d => dyadicPiece s q hq φ b x y.1) (densMeas f) ∧
      ‖∫ y, dyadicPiece s q hq φ b x y.1 ∂(densMeas f)‖ ≤
        C * M * b ^ ((((d - q : ℕ) : ℝ)) - (((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) := by
  obtain ⟨C0, hC0, hJ⟩ := dyadicPiece_bound d q s hs0 hq hp K hK δ hδ hφ.continuous hφs
  obtain ⟨C1, -, hJd⟩ := dyadicPiece_fderiv_bound q s hs0 hq hp K hK δ hδ hφ hφs
  obtain ⟨Rr, hRr0, hRr⟩ := exists_radius_bound q hq hK
  set a : ℝ := ((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s
  set VB := (volume (Metric.closedBall (0 : Pos d) R)).toReal
  set Kc := (4 * Real.pi * (Rr + 1)) ^ q * 2 ^ (d - 2 * q)
  have hKc : 0 ≤ Kc := by positivity
  refine ⟨C0 * Kc * 2 ^ (d - q) * VB, by positivity, fun b hb hb2 f M hf hM hfM hfS x hx hrx => ?_⟩
  have hfin := isFiniteMeasure_densMeas hK hfM (fun z hz => ⟨(hfS z hz).1, (hfS z hz).2.2⟩)
  set S' : Set (Phase d) := {z | z.1 ∈ K ∧ ∀ j, δ ≤ planeRadius q hq j z.1}
  have hS' : MeasurableSet S' := by
    have h1 : IsClosed {z : Phase d | z.1 ∈ K} := hK.isClosed.preimage continuous_fst
    have h2 : {z : Phase d | ∀ j, δ ≤ planeRadius q hq j z.1} =
        ⋂ j, {z : Phase d | δ ≤ planeRadius q hq j z.1} := by ext; simp
    have h3 : IsClosed {z : Phase d | ∀ j, δ ≤ planeRadius q hq j z.1} := by
      rw [h2]
      exact isClosed_iInter (fun j => isClosed_le continuous_const
        ((continuous_planeRadius q hq j).comp continuous_fst))
    exact (h1.inter h3).measurableSet
  have hae : ∀ᵐ z ∂(densMeas f), z ∈ S' :=
    ae_densMeas_of hf (fun z hz => ⟨(hfS z hz).1, (hfS z hz).2.1⟩)
  have hmeas : AEStronglyMeasurable (fun y : Phase d => dyadicPiece s q hq φ b x y.1) (densMeas f) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    refine ContinuousOn.aestronglyMeasurable (fun z hz => ?_) hS'
    obtain ⟨hdiff, -⟩ := hJd b hb x hx z.1 hz.1 hrx hz.2
    exact (hdiff.continuousAt.comp (f := fun z : Phase d => (x, z.1))
      (by fun_prop : Continuous fun z : Phase d => (x, z.1)).continuousAt).continuousWithinAt
  have hbd : ∀ z, f z ≠ 0 → ‖dyadicPiece s q hq φ b x z.1‖ ≤
      C0 * b ^ (-a) * (if gridDist q hq x z.1 ≤ 2 * b then 1 else 0) := fun z hz =>
    hJ b hb x hx z.1 (hfS z hz).1 hrx (hfS z hz).2.1
  refine ⟨Integrable.of_bound hmeas (C0 * b ^ (-a)) ?_, ?_⟩
  · filter_upwards [ae_densMeas_of hf (fun z hz => hbd z hz)] with z hz
    refine hz.trans ?_
    have : (if gridDist q hq x z.1 ≤ 2 * b then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    calc _ ≤ C0 * b ^ (-a) * 1 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := mul_one _
  · refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
    refine (lintegral_norm_densMeas_le q hq x hRr0 (hRr x hx) (by linarith) (by linarith)
      (by positivity : 0 ≤ C0 * b ^ (-a)) hM hf hfM (fun z hz => (hfS z hz).2.2) _ hbd).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [Real.rpow_sub hb, Real.rpow_natCast, Real.rpow_neg hb.le, mul_pow 2 b]
    simp only [Kc, VB]
    field_simp

theorem aestronglyMeasurable_of_continuousAt {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {μ : Measure (Phase d)} {S' : Set (Phase d)} (hS' : MeasurableSet S')
    (hae : ∀ᵐ z ∂μ, z ∈ S') {g : Phase d → E} (hg : ∀ z ∈ S', ContinuousAt g z) :
    AEStronglyMeasurable g μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem hae]
  exact ContinuousOn.aestronglyMeasurable (fun z hz => (hg z hz).continuousWithinAt) hS'

theorem measurableSet_radiusSet (q : ℕ) (hq : 2 * q ≤ d) {K : Set (Pos d)} (hK : IsCompact K) (δ : ℝ) :
    MeasurableSet {z : Phase d | z.1 ∈ K ∧ ∀ j, δ ≤ planeRadius q hq j z.1} := by
  have h1 : IsClosed {z : Phase d | z.1 ∈ K} := hK.isClosed.preimage continuous_fst
  have h2 : {z : Phase d | ∀ j, δ ≤ planeRadius q hq j z.1} =
      ⋂ j, {z : Phase d | δ ≤ planeRadius q hq j z.1} := by ext; simp
  have h3 : IsClosed {z : Phase d | ∀ j, δ ≤ planeRadius q hq j z.1} := by
    rw [h2]
    exact isClosed_iInter (fun j => isClosed_le continuous_const
      ((continuous_planeRadius q hq j).comp continuous_fst))
  exact (h1.inter h3).measurableSet

/-- (c') The subtracted mean is differentiable in the position with derivative `≤ C M b^{p-a-1}`. -/
theorem dyadicMean_hasFDerivAt (q : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hq : 2 * q ≤ d) (hp : 2 ≤ d - q)
    (K : Set (Pos d)) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφs : ∀ r, φ r ≠ 0 → r ∈ Icc (1 / 2 : ℝ) 2) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 0 < b → b ≤ 1 / 2 → ∀ (f : Phase d → ℝ) (M : ℝ), Measurable f →
      0 ≤ M → (∀ z, f z ≤ M) →
      (∀ z, f z ≠ 0 → z.1 ∈ K ∧ (∀ j, δ ≤ planeRadius q hq j z.1) ∧ ‖z.2‖ ≤ R) →
      ∀ x ∈ K, (∀ j, δ ≤ planeRadius q hq j x) →
      ∃ L : Pos d →L[ℝ] Pos d,
        HasFDerivAt (fun x' => ∫ y, dyadicPiece s q hq φ b x' y.1 ∂(densMeas f)) L x ∧
        ‖L‖ ≤ C * M * b ^ ((((d - q : ℕ) : ℝ)) - (((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s) - 1) := by
  set K₁ := Metric.cthickening 1 K
  have hK₁ : IsCompact K₁ := hK.cthickening
  have hKK₁ : K ⊆ K₁ := Metric.self_subset_cthickening K
  have hδ₁ : 0 < δ / 2 := by linarith
  obtain ⟨C1, hC1, hJd⟩ := dyadicPiece_fderiv_bound q s hs0 hq hp K₁ hK₁ (δ / 2) hδ₁ hφ hφs
  obtain ⟨Cm, -, hmean⟩ := dyadicMean_bound q s hs0 hq hp K hK δ hδ hφ hφs R
  obtain ⟨Rr, hRr0, hRr⟩ := exists_radius_bound q hq hK
  set a : ℝ := ((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s
  set VB := (volume (Metric.closedBall (0 : Pos d) R)).toReal
  set Kc := (4 * Real.pi * (Rr + 1)) ^ q * 2 ^ (d - 2 * q)
  have hKc : 0 ≤ Kc := by positivity
  refine ⟨C1 * Kc * 2 ^ (d - q) * VB, by positivity, fun b hb hb2 f M hf hM hfM hfS x hx hrx => ?_⟩
  have hfin := isFiniteMeasure_densMeas hK hfM (fun z hz => ⟨(hfS z hz).1, (hfS z hz).2.2⟩)
  set J : Pos d × Pos d → Pos d := fun p => dyadicPiece s q hq φ b p.1 p.2 with hJdef
  set F' : Pos d → Phase d → (Pos d →L[ℝ] Pos d) := fun x' y =>
    (fderiv ℝ J (x', y.1)).comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) with hF'def
  set S' : Set (Phase d) := {z | z.1 ∈ K ∧ ∀ j, δ ≤ planeRadius q hq j z.1}
  have hS' : MeasurableSet S' := measurableSet_radiusSet q hq hK δ
  have hae : ∀ᵐ z ∂(densMeas f), z ∈ S' :=
    ae_densMeas_of hf (fun z hz => ⟨(hfS z hz).1, (hfS z hz).2.1⟩)
  set ε : ℝ := min 1 (δ / 2)
  have hε : 0 < ε := lt_min one_pos hδ₁
  -- points of the ball satisfy the hypotheses for `(K₁, δ/2)`
  have hball : ∀ x' ∈ Metric.ball x ε, x' ∈ K₁ ∧ ∀ j, δ / 2 ≤ planeRadius q hq j x' := by
    intro x' hx'
    rw [Metric.mem_ball, dist_eq_norm] at hx'
    refine ⟨Metric.mem_cthickening_of_dist_le x' x 1 K hx
      (by rw [dist_eq_norm]; exact hx'.le.trans (min_le_left _ _)), fun j => ?_⟩
    have h1 := planeRadius_sub_le q hq j x' x
    have h2 := hrx j
    have h3 : ‖x' - x‖ ≤ δ / 2 := hx'.le.trans (min_le_right _ _)
    linarith [(abs_le.1 h1).1]
  have hsupp : ∀ z ∈ S', z.1 ∈ K₁ ∧ ∀ j, δ / 2 ≤ planeRadius q hq j z.1 :=
    fun z hz => ⟨hKK₁ hz.1, fun j => by linarith [hz.2 j]⟩
  have hdiffJ : ∀ x' ∈ Metric.ball x ε, ∀ z ∈ S', DifferentiableAt ℝ J (x', z.1) := fun x' hx' z hz =>
    (hJd b hb x' (hball x' hx').1 z.1 (hsupp z hz).1 (hball x' hx').2 (hsupp z hz).2).1
  have hF_meas : ∀ᶠ x' in nhds x, AEStronglyMeasurable (fun y : Phase d => dyadicPiece s q hq φ b x' y.1)
      (densMeas f) := by
    filter_upwards [Metric.ball_mem_nhds x hε] with x' hx'
    refine aestronglyMeasurable_of_continuousAt hS' hae (fun z hz => ?_)
    exact (hdiffJ x' hx' z hz).continuousAt.comp (f := fun z : Phase d => (x', z.1))
      (by fun_prop : Continuous fun z : Phase d => (x', z.1)).continuousAt
  have hF'_meas : AEStronglyMeasurable (F' x) (densMeas f) := by
    have hc : Continuous fun L : Pos d × Pos d →L[ℝ] Pos d =>
        L.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)) := continuous_id.clm_comp continuous_const
    exact (hc.measurable.comp ((measurable_fderiv ℝ J).comp
      (by fun_prop : Measurable fun y : Phase d => (x, y.1)))).aestronglyMeasurable
  have hF'le : ∀ x' ∈ Metric.ball x ε, ∀ z ∈ S', ‖F' x' z‖ ≤
      C1 * b ^ (-a - 1) * (if gridDist q hq x' z.1 ≤ 2 * b then 1 else 0) := by
    intro x' hx' z hz
    have h := (hJd b hb x' (hball x' hx').1 z.1 (hsupp z hz).1 (hball x' hx').2 (hsupp z hz).2).2
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖fderiv ℝ J (x', z.1)‖ * ‖ContinuousLinearMap.inl ℝ (Pos d) (Pos d)‖
        ≤ ‖fderiv ℝ J (x', z.1)‖ * 1 :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one _ _ _) (norm_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact h
  have hind : ∀ x' z, (if gridDist q hq x' z ≤ 2 * b then (1 : ℝ) else 0) ≤ 1 := by
    intro x' z; split_ifs <;> norm_num
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := densMeas f)
    (F := fun x' (y : Phase d) => dyadicPiece s q hq φ b x' y.1) (F' := F')
    (bound := fun _ => C1 * b ^ (-a - 1)) (Metric.ball_mem_nhds x hε) hF_meas
    (hmean b hb hb2 f M hf hM hfM hfS x hx hrx).1 hF'_meas
    (by
      filter_upwards [hae] with z hz x' hx'
      exact (hF'le x' hx' z hz).trans (by
        calc _ ≤ C1 * b ^ (-a - 1) * 1 :=
              mul_le_mul_of_nonneg_left (hind _ _) (by positivity)
          _ = _ := mul_one _))
    (integrable_const _)
    (by
      filter_upwards [hae] with z hz x' hx'
      exact (hdiffJ x' hx' z hz).hasFDerivAt.comp x' (hasFDerivAt_prodMk_left (𝕜 := ℝ) x' z.1))
  refine ⟨_, hderiv, ?_⟩
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  have hx0 : x ∈ Metric.ball x ε := Metric.mem_ball_self hε
  refine (lintegral_norm_densMeas_le q hq x hRr0 (hRr x hx) (by linarith) (by linarith)
    (by positivity : 0 ≤ C1 * b ^ (-a - 1)) hM hf hfM (fun z hz => (hfS z hz).2.2) _
    (fun z hz => hF'le x hx0 z ⟨(hfS z hz).1, (hfS z hz).2.1⟩)).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [show ((d - q : ℕ) : ℝ) - a - 1 = ((d - q : ℕ) : ℝ) + (-a - 1) by ring, Real.rpow_add hb,
    Real.rpow_natCast, mul_pow 2 b]
  simp only [Kc, VB]
  ring

end Means

/-! ### (d) The grid weights: `n ω_j ≤ C` -/

section Weights

open Filter

theorem gridWeight_eq {q n : ℕ} (N : ℕ) (side : Fin n → Fin q → ℕ) (i : Fin n) :
    gridWeight N side i = (∏ ℓ, (side i ℓ : ℝ)) / N := by
  unfold gridWeight
  rw [Fintype.card_pi]
  simp

/-- Core estimate for one `N`, with `n` grids. -/
theorem nGridWeight_core (q : ℕ) (β η lam C x₀ : ℝ) (hlam : lam ≤ β / 2) (n M N : ℕ)
    (side : Fin n → Fin q → ℕ) (hpos : ∀ i ℓ, 0 < side i ℓ) (hsum : (∑ i, ∏ ℓ, side i ℓ) = N)
    (spec exc : Finset (Fin n)) (hexc : (exc.card : ℝ) ≤ C * (n : ℝ) ^ η)
    (hcube : ∀ i, i ∉ exc → ∀ ℓ, side i ℓ = M)
    (hspec : ∀ i ∈ spec, ∀ ℓ, |(side i ℓ : ℝ) - (M : ℝ)| ≤ C * Real.sqrt (M : ℝ))
    (hrest : ∀ i ∈ exc \ spec, ∀ ℓ, |(side i ℓ : ℝ) - (M : ℝ)| ≤ C * (n : ℝ) ^ lam)
    (hmN : |(M : ℝ) - (n : ℝ) ^ β| ≤ 1 / 2 * (n : ℝ) ^ β)
    (hx₀ : ∀ x : ℝ, x₀ ≤ x → x ^ (-(1 - η)) ≤ 1 / (2 * max C 0 + 1)) (j : Fin n) :
    0 ≤ (n : ℝ) * gridWeight N side j ∧
      (n : ℝ) * gridWeight N side j ≤ max (max x₀ 1) (2 * (1 + 2 * max C 0) ^ q) := by
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  set n₁ : ℝ := max x₀ 1
  set P : Fin n → ℝ := fun i => ∏ ℓ, (side i ℓ : ℝ)
  have hP0 : ∀ i, 0 < P i := fun i => Finset.prod_pos (fun ℓ _ => by exact_mod_cast hpos i ℓ)
  have hNsum : (N : ℝ) = ∑ i, P i := by
    rw [← hsum]; push_cast; rfl
  have hw : (n : ℝ) * gridWeight N side j = n * P j / ∑ i, P i := by
    rw [gridWeight_eq, hNsum]; ring
  have hSpos : 0 < ∑ i, P i := Finset.sum_pos (fun i _ => hP0 i) ⟨j, Finset.mem_univ j⟩
  have hPj : P j ≤ ∑ i, P i := Finset.single_le_sum (fun i _ => (hP0 i).le) (Finset.mem_univ j)
  rw [hw]
  refine ⟨by positivity, ?_⟩
  by_cases hn : (n : ℝ) < n₁
  · calc (n : ℝ) * P j / ∑ i, P i ≤ n * 1 := by
          rw [div_le_iff₀ hSpos]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      _ ≤ max n₁ (2 * (1 + 2 * C') ^ q) := by rw [mul_one]; exact hn.le.trans (le_max_left _ _)
  push Not at hn
  have hn1 : (1 : ℝ) ≤ n := (le_max_right _ _).trans hn
  have hnx : x₀ ≤ (n : ℝ) := (le_max_left _ _).trans hn
  -- `m` is comparable to `n^β`
  have hnb : 0 ≤ (n : ℝ) ^ β := Real.rpow_nonneg (by positivity) _
  have hm1 := (abs_le.1 hmN)
  have hmpos : (0 : ℝ) < M := by
    have : (0 : ℝ) < (n : ℝ) ^ β := Real.rpow_pos_of_pos (by linarith) _
    linarith [hm1.1]
  have hm1' : (1 : ℝ) ≤ M := by
    have : 0 < M := by exact_mod_cast hmpos
    exact_mod_cast this
  have hsqrt : Real.sqrt (M) ≤ M := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  -- every side is at most `(1 + 2C') m`
  have hside : ∀ i ℓ, (side i ℓ : ℝ) ≤ (1 + 2 * C') * M := by
    intro i ℓ
    by_cases hi : i ∈ exc
    · by_cases hs : i ∈ spec
      · have h := (abs_le.1 (hspec i hs ℓ)).2
        have : C * Real.sqrt (M) ≤ C' * M :=
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hsqrt hC')
        nlinarith
      · have h := (abs_le.1 (hrest i (Finset.mem_sdiff.2 ⟨hi, hs⟩) ℓ)).2
        have h1 : (n : ℝ) ^ lam ≤ (n : ℝ) ^ (β / 2) := Real.rpow_le_rpow_of_exponent_le hn1 hlam
        have h2 : (n : ℝ) ^ (β / 2) = Real.sqrt ((n : ℝ) ^ β) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; ring_nf
        have h3 : Real.sqrt ((n : ℝ) ^ β) ≤ 2 * Real.sqrt (M) := by
          rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt (by linarith [hm1.1])
        have : C * (n : ℝ) ^ lam ≤ 2 * C' * M := by
          calc C * (n : ℝ) ^ lam ≤ C' * (n : ℝ) ^ lam :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
            _ ≤ C' * (2 * Real.sqrt (M)) :=
                mul_le_mul_of_nonneg_left (h1.trans (h2 ▸ h3)) hC'
            _ ≤ 2 * C' * M := by nlinarith
        nlinarith
    · rw [hcube i hi ℓ]; nlinarith
  have hPj' : P j ≤ ((1 + 2 * C') * M) ^ q := by
    calc P j ≤ ∏ _ℓ : Fin q, (1 + 2 * C') * (M : ℝ) :=
          by show ∏ ℓ, (side j ℓ : ℝ) ≤ _; gcongr with ℓ; exact hside j ℓ
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- lower bound on the total number of points
  have hexc' : (exc.card : ℝ) ≤ n / 2 := by
    refine hexc.trans ?_
    have h1 := hx₀ n hnx
    have h2 : (n : ℝ) ^ η = n * (n : ℝ) ^ (-(1 - η)) := by
      conv_lhs => rw [show η = 1 + -(1 - η) by ring]
      rw [Real.rpow_add (by linarith), Real.rpow_one]
    rw [h2]
    have h3 : C * (n * (n : ℝ) ^ (-(1 - η))) ≤ C' * (n * (1 / (2 * C' + 1))) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) hC')
    refine h3.trans ?_
    rw [mul_one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hcard : (exc.card : ℝ) ≤ n := by linarith
  have hlow : ((n : ℝ) / 2) * (M : ℝ) ^ q ≤ ∑ i, P i := by
    calc ((n : ℝ) / 2) * (M : ℝ) ^ q ≤ ((Finset.univ \ exc).card : ℝ) * (M : ℝ) ^ q := by
          gcongr
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub (by exact_mod_cast hcard)]
          linarith
      _ = ∑ i ∈ Finset.univ \ exc, P i := by
          rw [Finset.sum_congr rfl (fun i hi => ?_), Finset.sum_const, nsmul_eq_mul]
          simp only [P, hcube i (Finset.mem_sdiff.1 hi).2, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
      _ ≤ ∑ i, P i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => (hP0 i).le)
  have hmq : 0 < (M : ℝ) ^ q := by positivity
  calc (n : ℝ) * P j / ∑ i, P i ≤ n * ((1 + 2 * C') * M) ^ q / (((n : ℝ) / 2) * (M : ℝ) ^ q) := by
        gcongr
    _ = 2 * (1 + 2 * C') ^ q := by
        rw [mul_pow]; field_simp
    _ ≤ _ := le_max_right _ _

/-- (d) Along a grid family (clause of lem:powers) with `η < 1`, `λ ≤ β/2`, `n ω_j` stays bounded. -/
theorem nGridWeight_bound (q : ℕ) (β η lam : ℝ) (hη : η < 1) (hlam : lam ≤ β / 2)
    (nG m : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ) (hG : IsGridFamily q β η lam nG m side) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ j, 0 ≤ (nG N : ℝ) * gridWeight N (side N) j ∧
      (nG N : ℝ) * gridWeight N (side N) j ≤ C := by
  obtain ⟨hequiv, C, hev⟩ := hG
  have hm := hequiv.isLittleO.def (by norm_num : (0 : ℝ) < 1 / 2)
  have htend := tendsto_rpow_neg_atTop (show 0 < 1 - η by linarith)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (htend.eventually (ge_mem_nhds
    (show (0 : ℝ) < 1 / (2 * max C 0 + 1) by positivity)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hm.and hev)
  refine ⟨max (max x₀ 1) (2 * (1 + 2 * max C 0) ^ q), N₀, fun N hN j => ?_⟩
  obtain ⟨hmN, hpos, hsum, spec, exc, -, hexc, -, hcube, hspec, hrest⟩ := hN₀ N hN
  have hnb : 0 ≤ (nG N : ℝ) ^ β := Real.rpow_nonneg (by positivity) _
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hnb] at hmN
  exact nGridWeight_core q β η lam C x₀ hlam (nG N) (m N) N (side N) hpos hsum spec exc hexc hcube
    hspec hrest hmN hx₀ j

end Weights

/-! ### (e) Pointwise bounds for the centered kernel and the pair kernel -/

section Pair

variable {d q n : ℕ}

/-- `‖k_{ij,b}(z,z')‖ ≤ n ω_j (‖J_b(x,x')‖ + ‖∫ J_b(x,y) dμ_{j,t}‖)`. -/
theorem norm_centeredKernel_le (f₀ : Phase d → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (J' : Pos d → Pos d → Pos d) (j : Fin n) (t : ℝ)
    (z z' : Phase d) (hw : 0 ≤ (n : ℝ) * gridWeight N side j) :
    ‖centeredKernel f₀ N side Ψ J' j t z z'‖ ≤ ((n : ℝ) * gridWeight N side j) *
      (‖J' z.1 z'.1‖ + ‖∫ y, J' z.1 y.1 ∂(densMeas (compDens f₀ Ψ j t))‖) := by
  unfold centeredKernel
  rw [norm_smul, Real.norm_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw

/-- `|A_i(z) · k| ≤ B_χ G ‖k‖` when `|χ| ≤ B_χ` and the score is bounded by `G` where `μ_{i,t} > 0`. -/
theorem abs_cutScore_le (f₀ h : Phase d → ℝ) (χ : ℝ → ℝ) (H : ℝ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (i : Fin n) (t : ℝ) (z : Phase d) (k : Pos d)
    {Bχ G : ℝ} (hχ : ∀ r, |χ r| ≤ Bχ) (hG0 : 0 ≤ G)
    (hG : 0 < compDens f₀ Ψ i t z →
      ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i t (z.1, v))) z.2‖ ≤ G) :
    |cutScore f₀ h χ H Ψ i t z k| ≤ Bχ * G * ‖k‖ := by
  unfold cutScore
  rw [abs_mul]
  have hB : 0 ≤ Bχ := (abs_nonneg _).trans (hχ 0)
  split_ifs with hpos
  · calc |χ (H * Real.log n * h (Ψ i t 0 z))| *
          |fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i t (z.1, v))) z.2 k|
        ≤ Bχ * (G * ‖k‖) := by
          refine mul_le_mul (hχ _) ?_ (abs_nonneg _) hB
          rw [← Real.norm_eq_abs]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hG hpos) (norm_nonneg _))
      _ = Bχ * G * ‖k‖ := by ring
  · rw [abs_zero, mul_zero]; positivity

/-- `|H_{ij,b}| ≤ B_χ (G_i ‖k_{ij,b}‖ + G_j ‖k_{ji,b}‖)`. -/
theorem abs_pairKernel_le (s : ℝ) (hq : 2 * q ≤ d) (f₀ h : Phase d → ℝ) (χ : ℝ → ℝ) (H : ℝ)
    (φ : ℝ → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (b : ℝ)
    (i j : Fin n) (t : ℝ) (z z' : Phase d) {Bχ G G' : ℝ} (hχ : ∀ r, |χ r| ≤ Bχ) (hG0 : 0 ≤ G)
    (hG'0 : 0 ≤ G')
    (hG : 0 < compDens f₀ Ψ i t z →
      ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i t (z.1, v))) z.2‖ ≤ G)
    (hG' : 0 < compDens f₀ Ψ j t z' →
      ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ j t (z'.1, v))) z'.2‖ ≤ G') :
    |pairKernel s hq f₀ h χ H φ N side Ψ b i j t z z'| ≤
      Bχ * G * ‖centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ b) j t z z'‖ +
        Bχ * G' * ‖centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ b) i t z' z‖ := by
  unfold pairKernel
  exact (abs_add_le _ _).trans (add_le_add (abs_cutScore_le f₀ h χ H Ψ i t z _ hχ hG0 hG)
    (abs_cutScore_le f₀ h χ H Ψ j t z' _ hχ hG'0 hG'))

/-- `χ` smooth, `0` on `(-∞,1/2]` and `1` on `[1,∞)` is bounded. -/
theorem exists_bound_cutoff {χ : ℝ → ℝ} (hχc : Continuous χ) (h0 : ∀ r : ℝ, r ≤ 1 / 2 → χ r = 0)
    (h1 : ∀ r : ℝ, 1 ≤ r → χ r = 1) : ∃ B : ℝ, 1 ≤ B ∧ ∀ r, |χ r| ≤ B := by
  obtain ⟨r₀, -, hr₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num : (1 / 2 : ℝ) ≤ 1))
    (hχc.abs.continuousOn (s := Icc (1 / 2 : ℝ) 1))
  refine ⟨max |χ r₀| 1, le_max_right _ _, fun r => ?_⟩
  by_cases ha : r ≤ 1 / 2
  · rw [h0 r ha, abs_zero]; positivity
  by_cases hb : 1 ≤ r
  · rw [h1 r hb, abs_one]; exact le_max_right _ _
  push Not at ha hb
  exact (hr₀ ⟨ha.le, hb.le⟩).trans (le_max_left _ _)

end Pair

end KineticRiesz.Impl.LaneF
