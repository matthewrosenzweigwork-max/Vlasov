module

public import KineticRiesz.Frozen.Shared.spatialDensity
public import KineticRiesz.Impl.LaneA.LemEstTangent
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# th:main approximation chain, C4.2 node H2.c1dens: spatial density of the omitted transverse part (source l.5366-5370)

"Its phase gradient is `O_T(1/δ)`. At fixed position the restriction on the two velocity components costs `O(δ²)` in volume,
so its spatial density has `C¹` norm `O_T(δ)`." For a `C¹` phase function `f` with `|f| ≤ M`, `‖Df‖ ≤ G`, supported in the
phase ball of radius `R` and in `⋃_k {|v^{(k)}| ≤ ε}`, the spatial density is `C¹` with `|ρ|, ‖Dρ‖ ≤ (M, G)·q(2ε)²(2R)^{d-2}`.
(With `G = O(1/δ)`, `ε = C_T δ` this is `O_T(δ)`; the input of H2.c1field, `C4FieldC1`.)
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set Metric
open KineticRiesz.Impl.LaneA.LemEst
open scoped ENNReal NNReal ContDiff

variable {d q : ℕ}

/-- `x`-partial derivative of a phase function, as a map on positions. -/
noncomputable def xDeriv (f : Phase d → ℝ) (x v : Pos d) : Pos d →L[ℝ] ℝ :=
  (fderiv ℝ f (x, v)).comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))

theorem tsupport_subset_ball {f : Phase d → ℝ} {R : ℝ} (hR : ∀ z, f z ≠ 0 → ‖z‖ ≤ R) :
    tsupport f ⊆ closedBall 0 R :=
  closure_minimal (fun z hz => mem_closedBall_zero_iff.2 (hR z hz)) isClosed_closedBall

theorem xDeriv_eq_zero {f : Phase d → ℝ} {x v : Pos d} (h : (x, v) ∉ tsupport f) : xDeriv f x v = 0 := by
  have : fderiv ℝ f (x, v) = 0 := by
    by_contra hne; exact h (support_fderiv_subset ℝ hne)
  simp [xDeriv, this]

theorem norm_xDeriv_le {f : Phase d → ℝ} {G : ℝ} (hG : ∀ z, ‖fderiv ℝ f z‖ ≤ G) (x v : Pos d) :
    ‖xDeriv f x v‖ ≤ G := by
  have h0 : 0 ≤ G := (norm_nonneg _).trans (hG (x, v))
  calc ‖xDeriv f x v‖ ≤ ‖fderiv ℝ f (x, v)‖ * ‖ContinuousLinearMap.inl ℝ (Pos d) (Pos d)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ G * 1 := mul_le_mul (hG _) (ContinuousLinearMap.norm_inl_le_one ℝ _ _) (norm_nonneg _) h0
    _ = G := mul_one G

theorem continuous_xDeriv {f : Phase d → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : Pos d × Pos d => xDeriv f p.1 p.2) :=
  ((hf.continuous_fderiv one_ne_zero).comp continuous_id).clm_comp continuous_const

theorem xDeriv_le_ball {f : Phase d → ℝ} {R G : ℝ} (hR : ∀ z, f z ≠ 0 → ‖z‖ ≤ R)
    (hG : ∀ z, ‖fderiv ℝ f z‖ ≤ G) (x v : Pos d) :
    ‖xDeriv f x v‖ ≤ (closedBall (0 : Pos d) R).indicator (fun _ => G) v := by
  by_cases hv : v ∈ closedBall (0 : Pos d) R
  · rw [indicator_of_mem hv]; exact norm_xDeriv_le hG x v
  · rw [indicator_of_notMem hv, xDeriv_eq_zero, norm_zero]
    intro hz
    have h1 := mem_closedBall_zero_iff.1 (tsupport_subset_ball hR hz)
    exact hv (mem_closedBall_zero_iff.2 ((norm_snd_le (x, v)).trans h1))

/-- H2.c1dens, differentiation part: a `C¹` phase function supported in the phase ball of radius `R` has a `C¹` spatial
density whose derivative is the velocity integral of the `x`-partial derivative. -/
theorem hasFDerivAt_spatialDensity {f : Phase d → ℝ} (hf : ContDiff ℝ 1 f) {R G M : ℝ}
    (hR : ∀ z, f z ≠ 0 → ‖z‖ ≤ R) (hG : ∀ z, ‖fderiv ℝ f z‖ ≤ G) (hM : ∀ z, |f z| ≤ M) (x : Pos d) :
    HasFDerivAt (spatialDensity f) (∫ v, xDeriv f x v) x := by
  have hbint : Integrable ((closedBall (0 : Pos d) R).indicator (fun _ => G)) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top).ne)
  have hMint : Integrable ((closedBall (0 : Pos d) R).indicator (fun _ => M)) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top).ne)
  have hfc : ∀ y : Pos d, Continuous (fun v : Pos d => f (y, v)) := fun y =>
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hFint : Integrable (fun v : Pos d => f (x, v)) := by
    refine hMint.mono' (hfc x).aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    by_cases hv : v ∈ closedBall (0 : Pos d) R
    · rw [indicator_of_mem hv, Real.norm_eq_abs]; exact hM _
    · rw [indicator_of_notMem hv]
      have h0 : f (x, v) = 0 := by
        by_contra hne
        exact hv (mem_closedBall_zero_iff.2 ((norm_snd_le (x, v)).trans (hR _ hne)))
      simp [h0]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun y v => f (y, v))
    (F' := fun y v => xDeriv f y v) (bound := (closedBall (0 : Pos d) R).indicator (fun _ => G))
    Filter.univ_mem (Filter.Eventually.of_forall fun y => (hfc y).aestronglyMeasurable) hFint
    ((continuous_xDeriv hf).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v y _ => xDeriv_le_ball hR hG y v) hbint
    (Filter.Eventually.of_forall fun v y _ =>
      ((hf.differentiable one_ne_zero (y, v)).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y v)))

theorem contDiff_spatialDensity {f : Phase d → ℝ} (hf : ContDiff ℝ 1 f) {R G M : ℝ}
    (hR : ∀ z, f z ≠ 0 → ‖z‖ ≤ R) (hG : ∀ z, ‖fderiv ℝ f z‖ ≤ G) (hM : ∀ z, |f z| ≤ M) :
    ContDiff ℝ 1 (spatialDensity f) := by
  have hbint : Integrable ((closedBall (0 : Pos d) R).indicator (fun _ => G)) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top).ne)
  have hfd : fderiv ℝ (spatialDensity f) = fun x => ∫ v, xDeriv f x v :=
    funext fun x => (hasFDerivAt_spatialDensity hf hR hG hM x).fderiv
  refine contDiff_one_iff_fderiv.2 ⟨fun x => (hasFDerivAt_spatialDensity hf hR hG hM x).differentiableAt, ?_⟩
  rw [hfd]
  exact continuous_of_dominated
    (fun y => ((continuous_xDeriv hf).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun y => Filter.Eventually.of_forall fun v => xDeriv_le_ball hR hG y v) hbint
    (Filter.Eventually.of_forall fun v => (continuous_xDeriv hf).comp (continuous_id.prodMk continuous_const))

/-- H2.c1dens, size part: at each position the derivative of the spatial density is bounded by the phase-gradient bound
times the velocity volume of the `x`-slice `S x` of the support ("phase gradient `O(1/δ)` × velocity volume `O(δ²)`"). -/
theorem norm_fderiv_spatialDensity_le {f : Phase d → ℝ} (hf : ContDiff ℝ 1 f) {R G M : ℝ}
    (hR : ∀ z, f z ≠ 0 → ‖z‖ ≤ R) (hG : ∀ z, ‖fderiv ℝ f z‖ ≤ G) (hM : ∀ z, |f z| ≤ M)
    {S : Pos d → Set (Pos d)} (hSm : ∀ x, MeasurableSet (S x)) (hSv : ∀ x, volume (S x) ≠ ⊤)
    (hS : ∀ x v, (x, v) ∈ tsupport f → v ∈ S x) (x : Pos d) :
    ‖fderiv ℝ (spatialDensity f) x‖ ≤ G * volume.real (S x) := by
  rw [(hasFDerivAt_spatialDensity hf hR hG hM x).fderiv]
  have hint : Integrable ((S x).indicator (fun _ => G)) :=
    (integrable_indicator_iff (hSm x)).2 (integrableOn_const (hSv x))
  refine (norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun v => ?_)).trans_eq ?_
  · by_cases hv : v ∈ S x
    · rw [indicator_of_mem hv]; exact norm_xDeriv_le hG x v
    · rw [indicator_of_notMem hv, xDeriv_eq_zero (fun h => hv (hS x v h)), norm_zero]
  · rw [integral_indicator_const _ (hSm x), smul_eq_mul, mul_comm]

theorem abs_spatialDensity_le {f : Phase d → ℝ} {M : ℝ} (hM : ∀ z, |f z| ≤ M)
    {S : Pos d → Set (Pos d)} (hSm : ∀ x, MeasurableSet (S x)) (hSv : ∀ x, volume (S x) ≠ ⊤)
    (hS : ∀ x v, f (x, v) ≠ 0 → v ∈ S x) (x : Pos d) :
    |spatialDensity f x| ≤ M * volume.real (S x) := by
  have hint : Integrable ((S x).indicator (fun _ => M)) :=
    (integrable_indicator_iff (hSm x)).2 (integrableOn_const (hSv x))
  rw [← Real.norm_eq_abs, spatialDensity]
  refine (norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun v => ?_)).trans_eq ?_
  · by_cases hv : v ∈ S x
    · rw [indicator_of_mem hv, Real.norm_eq_abs]; exact hM _
    · rw [indicator_of_notMem hv]
      have : f (x, v) = 0 := by by_contra h; exact hv (hS x v h)
      simp [this]
  · rw [integral_indicator_const _ (hSm x), smul_eq_mul, mul_comm]


theorem pvec_ofLp_ixA (hq : 2 * q ≤ d) (k : Fin q) (v : Pos d) :
    (pvec hq k v).ofLp (ixA hq k) = v.ofLp (ixA hq k) := by
  simp [pvec, PiLp.add_apply, PiLp.smul_apply, (ixA_ne_ixB hq k)]

theorem pvec_ofLp_ixB (hq : 2 * q ≤ d) (k : Fin q) (v : Pos d) :
    (pvec hq k v).ofLp (ixB hq k) = v.ofLp (ixB hq k) := by
  simp [pvec, PiLp.add_apply, PiLp.smul_apply, (ixA_ne_ixB hq k).symm]

/-- H2.c1dens, volume part (source l.5368-5370, "the restriction on the two velocity components costs `O(δ²)` in volume"):
the velocity ball of radius `R` intersected with `|v^{(k)}| ≤ ε` has volume at most `(2ε)²(2R)^{d-2}`. -/
theorem volume_plane_slab_le (hq : 2 * q ≤ d) (k : Fin q) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) :
    volume {v : Pos d | ‖v‖ ≤ R ∧ ‖pvec hq k v‖ ≤ ε} ≤ ENNReal.ofReal ((2 * ε) ^ 2 * (2 * R) ^ (d - 2)) := by
  classical
  set P : Fin d → Prop := fun i => i = ixA hq k ∨ i = ixB hq k with hP
  set r : Fin d → ℝ := fun i => if P i then ε else R with hr
  have hr0 : ∀ i, 0 ≤ r i := fun i => by simp only [hr]; split_ifs <;> assumption
  have hsub : {v : Pos d | ‖v‖ ≤ R ∧ ‖pvec hq k v‖ ≤ ε} ⊆
      (WithLp.ofLp : Pos d → (Fin d → ℝ)) ⁻¹' (univ : Set (Fin d)).pi (fun i => Icc (-(r i)) (r i)) := by
    rintro v ⟨hvR, hvε⟩
    simp only [mem_preimage, mem_pi, mem_univ, mem_Icc]
    intro i _
    rw [← abs_le, ← Real.norm_eq_abs]
    simp only [hr]
    split_ifs with hi
    · rcases hi with rfl | rfl
      · rw [← pvec_ofLp_ixA hq k v]; exact (PiLp.norm_apply_le _ _).trans hvε
      · rw [← pvec_ofLp_ixB hq k v]; exact (PiLp.norm_apply_le _ _).trans hvε
    · exact (PiLp.norm_apply_le _ _).trans hvR
  have hbox : MeasurableSet ((univ : Set (Fin d)).pi (fun i => Icc (-(r i)) (r i))) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hcard : (Finset.univ.filter P).card = 2 := by
    have : Finset.univ.filter P = {ixA hq k, ixB hq k} := by
      ext i; simp [hP]
    rw [this, Finset.card_pair (ixA_ne_ixB hq k)]
  have hcard' : (Finset.univ.filter fun i => ¬ P i).card = d - 2 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d))) P
    rw [hcard, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hprod : ∏ i, (2 * r i) = (2 * ε) ^ 2 * (2 * R) ^ (d - 2) := by
    have e : (fun i => 2 * r i) = fun i => if P i then 2 * ε else 2 * R := by
      funext i; simp only [hr]; split_ifs <;> rfl
    rw [e, Finset.prod_ite, Finset.prod_const, Finset.prod_const, hcard, hcard']
  calc volume {v : Pos d | ‖v‖ ≤ R ∧ ‖pvec hq k v‖ ≤ ε}
      ≤ volume ((WithLp.ofLp : Pos d → (Fin d → ℝ)) ⁻¹' (univ : Set (Fin d)).pi (fun i => Icc (-(r i)) (r i))) :=
        measure_mono hsub
    _ = volume ((univ : Set (Fin d)).pi (fun i => Icc (-(r i)) (r i))) :=
        (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hbox.nullMeasurableSet
    _ = ∏ i, ENNReal.ofReal (2 * r i) := by
        rw [volume_pi_pi]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Real.volume_Icc]; congr 1; ring
    _ = ENNReal.ofReal ((2 * ε) ^ 2 * (2 * R) ^ (d - 2)) := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by linarith [hr0 i]), hprod]

/-- Union over the `q` planes. -/
theorem volume_plane_slabs_le (hq : 2 * q ≤ d) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) :
    volume {v : Pos d | ‖v‖ ≤ R ∧ ∃ k : Fin q, ‖pvec hq k v‖ ≤ ε} ≤
      q * ENNReal.ofReal ((2 * ε) ^ 2 * (2 * R) ^ (d - 2)) := by
  have hsub : {v : Pos d | ‖v‖ ≤ R ∧ ∃ k : Fin q, ‖pvec hq k v‖ ≤ ε} ⊆
      ⋃ k : Fin q, {v : Pos d | ‖v‖ ≤ R ∧ ‖pvec hq k v‖ ≤ ε} := by
    rintro v ⟨h1, k, h2⟩; exact mem_iUnion.2 ⟨k, h1, h2⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  calc ∑ k : Fin q, volume {v : Pos d | ‖v‖ ≤ R ∧ ‖pvec hq k v‖ ≤ ε}
      ≤ ∑ _k : Fin q, ENNReal.ofReal ((2 * ε) ^ 2 * (2 * R) ^ (d - 2)) :=
        Finset.sum_le_sum fun k _ => volume_plane_slab_le hq k hR hε
    _ = q * ENNReal.ofReal ((2 * ε) ^ 2 * (2 * R) ^ (d - 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]


/-- H2.c1dens assembly: `C¹` spatial density with sup and derivative bounds `(M, G) · q (2ε)² (2R)^{d-2}`. -/
theorem spatialDensity_c1_slab (hq : 2 * q ≤ d) {f : Phase d → ℝ} (hf : ContDiff ℝ 1 f) {R ε G M : ℝ}
    (hR0 : 0 ≤ R) (hε : 0 ≤ ε) (hsupp : ∀ z, f z ≠ 0 → ‖z‖ ≤ R ∧ ∃ k : Fin q, ‖pvec hq k z.2‖ ≤ ε)
    (hG : ∀ z, ‖fderiv ℝ f z‖ ≤ G) (hM : ∀ z, |f z| ≤ M) :
    ContDiff ℝ 1 (spatialDensity f) ∧
      (∀ x, |spatialDensity f x| ≤ M * (q * ((2 * ε) ^ 2 * (2 * R) ^ (d - 2)))) ∧
      ∀ x, ‖fderiv ℝ (spatialDensity f) x‖ ≤ G * (q * ((2 * ε) ^ 2 * (2 * R) ^ (d - 2))) := by
  have hR : ∀ z, f z ≠ 0 → ‖z‖ ≤ R := fun z hz => (hsupp z hz).1
  set S : Set (Pos d) := {v | ‖v‖ ≤ R ∧ ∃ k : Fin q, ‖pvec hq k v‖ ≤ ε} with hSdef
  set C : Set (Phase d) := {z | ‖z‖ ≤ R ∧ ∃ k : Fin q, ‖pvec hq k z.2‖ ≤ ε} with hCdef
  have hSc : IsClosed S := by
    have : S = {v : Pos d | ‖v‖ ≤ R} ∩ ⋃ k : Fin q, {v : Pos d | ‖pvec hq k v‖ ≤ ε} := by
      ext v; simp [hSdef]
    rw [this]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iUnion_of_finite fun k => isClosed_le (continuous_pvec hq k).norm continuous_const)
  have hCc : IsClosed C := by
    have : C = {z : Phase d | ‖z‖ ≤ R} ∩ ⋃ k : Fin q, {z : Phase d | ‖pvec hq k z.2‖ ≤ ε} := by
      ext z; simp [hCdef]
    rw [this]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iUnion_of_finite fun k =>
        isClosed_le ((continuous_pvec hq k).comp continuous_snd).norm continuous_const)
  have htC : tsupport f ⊆ C := closure_minimal (fun z hz => hsupp z hz) hCc
  have hCS : ∀ x v, (x, v) ∈ C → v ∈ S := fun x v h => ⟨(norm_snd_le (x, v)).trans h.1, h.2⟩
  have hvol : volume S ≤ ENNReal.ofReal (q * ((2 * ε) ^ 2 * (2 * R) ^ (d - 2))) := by
    refine (volume_plane_slabs_le hq hR0 hε).trans_eq ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg q), ENNReal.ofReal_natCast]
  have hSv : volume S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol
  have hreal : volume.real S ≤ q * ((2 * ε) ^ 2 * (2 * R) ^ (d - 2)) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hvol
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  refine ⟨contDiff_spatialDensity hf hR hG hM, fun x => ?_, fun x => ?_⟩
  · refine (abs_spatialDensity_le (S := fun _ => S) hM (fun _ => hSc.measurableSet) (fun _ => hSv)
      (fun x v h => hCS x v (subset_tsupport f h |> htC)) x).trans ?_
    exact mul_le_mul_of_nonneg_left hreal hM0
  · refine (norm_fderiv_spatialDensity_le (S := fun _ => S) hf hR hG hM (fun _ => hSc.measurableSet)
      (fun _ => hSv) (fun x v h => hCS x v (htC h)) x).trans ?_
    exact mul_le_mul_of_nonneg_left hreal hG0

end KineticRiesz.Impl.LaneE.C4
