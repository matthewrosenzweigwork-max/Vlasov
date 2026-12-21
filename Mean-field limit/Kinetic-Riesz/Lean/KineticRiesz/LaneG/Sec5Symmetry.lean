module

public import KineticRiesz.Frozen.LaneG.IsSec5Symmetry
public import KineticRiesz.Frozen.LaneG.PhaseMapS
public import KineticRiesz.Frozen.LaneG.SrcS
public import KineticRiesz.Frozen.LaneG.IsSec5CapData
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import KineticRiesz.Shared.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.InnerProductSpace.Calculus

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.LaneG

open MeasureTheory Metric

theorem srcS_apply_of_two_le {d : ℕ} (h : 2 ≤ d) (x : Pos d) (i : Fin d) :
    srcS d x i = x (Equiv.swap (⟨0, by omega⟩ : Fin d) ⟨d - 1, by omega⟩ i) := by
  simp [srcS, h, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    Equiv.symm_swap]

theorem srcS_apply_of_lt_two {d : ℕ} (h : ¬ 2 ≤ d) (x : Pos d) : srcS d x = -x := by
  simp [srcS, h]

/-- `srcS` is an involution (PRD-1 condition 1, first item, at the source instance). -/
theorem isSec5Symmetry_srcS (d : ℕ) : IsSec5Symmetry (srcS d) := by
  intro x
  by_cases h : 2 ≤ d
  · ext i
    simp only [srcS_apply_of_two_le h, Equiv.swap_apply_self]
  · simp [srcS_apply_of_lt_two h]

theorem phaseMapS_involutive {d : ℕ} {S : Pos d ≃ₗᵢ[ℝ] Pos d} (hS : IsSec5Symmetry S) (z : Phase d) :
    phaseMapS S (phaseMapS S z) = z := by
  simp [phaseMapS, hS z.1, hS z.2]

/-- `S` is self-adjoint for an orthogonal involution: `⟪S a, b⟫ = ⟪a, S b⟫`. -/
theorem inner_sec5_symm {d : ℕ} {S : Pos d ≃ₗᵢ[ℝ] Pos d} (hS : IsSec5Symmetry S) (a b : Pos d) :
    inner ℝ (S a) b = inner ℝ a (S b) := by
  conv_lhs => rw [← hS b]
  exact S.inner_map_map a (S b)

theorem srcS_single_first {d : ℕ} (h : 2 ≤ d) :
    srcS d (EuclideanSpace.single (⟨0, by omega⟩ : Fin d) 1) =
      EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1 := by
  ext i
  rw [srcS_apply_of_two_le h]
  simp only [EuclideanSpace.single, PiLp.single_apply]
  by_cases h1 : i = ⟨d - 1, by omega⟩
  · subst h1; simp
  · by_cases h0 : i = ⟨0, by omega⟩
    · subst h0
      rw [Equiv.swap_apply_left]
      have : (⟨d - 1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by
        intro e; simp [Fin.ext_iff] at e; omega
      simp [this]; omega
    · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]; simp [h0, h1]

theorem srcS_single_last {d : ℕ} (h : 2 ≤ d) :
    srcS d (EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1) =
      EuclideanSpace.single (⟨0, by omega⟩ : Fin d) 1 := by
  rw [← srcS_single_first h, isSec5Symmetry_srcS]

/-- The source caps (about `e_d`, image about `e_1`) satisfy the angle condition of
`IsSec5CapData` (PRD-1 condition 1, third item, at the source instance). -/
theorem srcS_cap_angle {d : ℕ} (h : 2 ≤ d) (ε : ℝ) (a b : Pos d) (hb : ‖b‖ = 1)
    (ha' : ‖a - EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1‖ < ε)
    (hb' : ‖b - EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1‖ < ε) :
    |inner ℝ a (srcS d b)| ≤ 2 * ε := by
  set e₁ : Pos d := EuclideanSpace.single (⟨0, by omega⟩ : Fin d) 1
  set eₗ : Pos d := EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1
  have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨d - 1, by omega⟩ := by
    intro e; simp [Fin.ext_iff] at e; omega
  have horth : inner ℝ eₗ e₁ = (0 : ℝ) := by
    simp [eₗ, e₁, EuclideanSpace.inner_single_left, Ne.symm hne]
  have hSb : ‖srcS d b‖ = 1 := by simpa using hb
  -- ⟪a, Sb⟫ = ⟪a - e_d, Sb⟫ + ⟪e_d, Sb⟫ and ⟪e_d, Sb⟫ = ⟪S e_d, b⟫ = ⟪e₁, b⟫ = ⟪e₁, b - e_d⟫
  have h1 : inner ℝ eₗ (srcS d b) = inner ℝ e₁ (b - eₗ) := by
    rw [← inner_sec5_symm (isSec5Symmetry_srcS d), srcS_single_last h, inner_sub_right,
      real_inner_comm eₗ e₁, horth, sub_zero]
  have hsplit : inner ℝ a (srcS d b) = inner ℝ (a - eₗ) (srcS d b) + inner ℝ eₗ (srcS d b) := by
    rw [inner_sub_left]; ring
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have b1 : |inner ℝ (a - eₗ) (srcS d b)| ≤ ε := by
    calc |inner ℝ (a - eₗ) (srcS d b)| ≤ ‖a - eₗ‖ * ‖srcS d b‖ := abs_real_inner_le_norm _ _
      _ ≤ ε := by rw [hSb, mul_one]; exact ha'.le
  have b2 : |inner ℝ e₁ (b - eₗ)| ≤ ε := by
    calc |inner ℝ e₁ (b - eₗ)| ≤ ‖e₁‖ * ‖b - eₗ‖ := abs_real_inner_le_norm _ _
      _ ≤ ε := by rw [he₁, one_mul]; exact hb'.le
  rw [hsplit, h1]
  calc _ ≤ |inner ℝ (a - eₗ) (srcS d b)| + |inner ℝ e₁ (b - eₗ)| := abs_add_le _ _
    _ ≤ 2 * ε := by linarith

/-- Consequence used for the frame `(A, B)` and `θ`: under the cap data, `n₋ = a` and `n₊ = S b`
are neither equal nor opposite (`|⟪n₋, n₊⟫| ≤ 2ε < 1`). -/
theorem capData_ne_pm {d : ℕ} {S : Pos d ≃ₗᵢ[ℝ] Pos d} {g : Pos d → ℝ} {ε : ℝ} {U : Set (Pos d)}
    {Gr : Set (Pos d ≃ₗᵢ[ℝ] Pos d)} (hC : IsSec5CapData S g ε U Gr) (a b : Pos d) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ha' : a ∈ U) (hb' : b ∈ U) :
    |inner ℝ a (S b)| < 1 ∧ a ≠ S b ∧ a ≠ -S b := by
  obtain ⟨-, -, h2ε, -, -, -, -, -, hang⟩ := hC
  have hlt : |inner ℝ a (S b)| < 1 := lt_of_le_of_lt (hang a b ha hb ha' hb') h2ε
  refine ⟨hlt, ?_, ?_⟩
  · intro e
    have : inner ℝ a (S b) = (1 : ℝ) := by
      rw [← e, real_inner_self_eq_norm_sq, ha]; norm_num
    rw [this] at hlt; norm_num at hlt
  · intro e
    have : inner ℝ a (S b) = (-1 : ℝ) := by
      have hSb : S b = -a := by rw [e, neg_neg]
      rw [hSb, inner_neg_right, real_inner_self_eq_norm_sq, ha]; norm_num
    rw [this] at hlt; norm_num at hlt


/-! ### Coordinate masks and the plane exchange (cor:cov, `2q = d ≥ 4`, l.6817-6822) -/

/-- Keep the coordinates in `T`, zero the others (orthogonal projection onto a coordinate subspace). -/
@[expose] def coordMask {d : ℕ} (T : Finset (Fin d)) (a : Pos d) : Pos d :=
  WithLp.toLp 2 (fun i => if i ∈ T then a i else 0)

/-- `E`: the last coordinate two-plane (coordinates `d-2, d-1`). -/
@[expose] def planeE (d : ℕ) : Finset (Fin d) := Finset.univ.filter fun i => d - 2 ≤ i.val

/-- `E'`: the first coordinate two-plane (coordinates `0, 1`). -/
@[expose] def planeE' (d : ℕ) : Finset (Fin d) := Finset.univ.filter fun i => i.val < 2

/-- The index permutation exchanging `e_1 ↔ e_{d-1}`, `e_2 ↔ e_d` (0-based `0 ↔ d-2`, `1 ↔ d-1`). -/
@[expose] def planeSwap (d : ℕ) (h : 4 ≤ d) : Equiv.Perm (Fin d) :=
  (Equiv.swap (⟨0, by omega⟩ : Fin d) ⟨d - 2, by omega⟩).trans
    (Equiv.swap (⟨1, by omega⟩ : Fin d) ⟨d - 1, by omega⟩)

/-- `S` exchanging the planes `E, E'` by interchanging their coordinate vectors and fixing the
orthogonal complement (l.6817); only used for `d ≥ 4` (identity otherwise). -/
@[expose] def planeS (d : ℕ) : Pos d ≃ₗᵢ[ℝ] Pos d :=
  if h : 4 ≤ d then LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (planeSwap d h)
  else LinearIsometryEquiv.refl ℝ (Pos d)

/-- The band `|proj_{E⊥} n| < ε` carrying the plane-exchange law of `n₋` (l.6819-6820). -/
@[expose] def planeBand (d : ℕ) (ε : ℝ) : Set (Pos d) := {n | ‖coordMask (planeE d)ᶜ n‖ < ε}

theorem coordMask_apply {d : ℕ} (T : Finset (Fin d)) (a : Pos d) (i : Fin d) :
    coordMask T a i = if i ∈ T then a i else 0 := by
  simp [coordMask]

theorem inner_eq_mask_add_mask {d : ℕ} (T : Finset (Fin d)) (a b : Pos d) :
    inner ℝ a b = inner ℝ (coordMask T a) b + inner ℝ (coordMask Tᶜ a) b := by
  simp only [PiLp.inner_apply, coordMask_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ T <;> simp [hi]

theorem inner_mask_eq {d : ℕ} (T : Finset (Fin d)) (a c : Pos d) :
    inner ℝ (coordMask T a) c = inner ℝ (coordMask T a) (coordMask T c) := by
  simp only [PiLp.inner_apply, coordMask_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ T <;> simp [hi]

theorem norm_mask_le_of_subset {d : ℕ} {T T' : Finset (Fin d)} (h : T ⊆ T') (a : Pos d) :
    ‖coordMask T a‖ ≤ ‖coordMask T' a‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [coordMask_apply]
  by_cases hi : i ∈ T
  · simp [hi, h hi]
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hi), norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _

theorem norm_mask_le {d : ℕ} (T : Finset (Fin d)) (a : Pos d) : ‖coordMask T a‖ ≤ ‖a‖ := by
  have h := norm_mask_le_of_subset (Finset.subset_univ T) a
  have e : coordMask Finset.univ a = a := by ext i; simp [coordMask_apply]
  rwa [e] at h

theorem planeSwap_symm_apply_val {d : ℕ} (h : 4 ≤ d) (i : Fin d) :
    ((planeSwap d h).symm i).val =
      if i.val = 0 then d - 2 else if i.val = d - 2 then 0 else
      if i.val = 1 then d - 1 else if i.val = d - 1 then 1 else i.val := by
  simp only [planeSwap, Equiv.symm_trans_apply, Equiv.symm_swap]
  rw [Equiv.swap_apply_def (⟨1, _⟩ : Fin d), Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff] at * <;> omega

theorem planeS_apply {d : ℕ} (h : 4 ≤ d) (x : Pos d) (i : Fin d) :
    planeS d x i = x ((planeSwap d h).symm i) := by
  simp [planeS, h, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

/-- `planeS` is an involution (PRD-1 condition 1, item 1, plane-exchange instance). -/
theorem isSec5Symmetry_planeS (d : ℕ) : IsSec5Symmetry (planeS d) := by
  intro x
  by_cases h : 4 ≤ d
  · ext i
    rw [planeS_apply h, planeS_apply h]
    have hii : (planeSwap d h).symm ((planeSwap d h).symm i) = i := by
      apply Fin.ext
      rw [planeSwap_symm_apply_val h, planeSwap_symm_apply_val h]
      have := i.isLt
      split_ifs <;> first | omega | contradiction
    rw [hii]
  · simp [planeS, h]

theorem mask_planeE_planeS {d : ℕ} (h : 4 ≤ d) (b : Pos d) :
    coordMask (planeE d) (planeS d b) = planeS d (coordMask (planeE' d) b) := by
  ext i
  rw [coordMask_apply, planeS_apply h, planeS_apply h, coordMask_apply]
  have hv := planeSwap_symm_apply_val h i
  simp only [planeE, planeE', Finset.mem_filter, Finset.mem_univ, true_and]
  have hi := i.isLt
  by_cases h1 : d - 2 ≤ i.val
  · have : ((planeSwap d h).symm i).val < 2 := by rw [hv]; split_ifs <;> omega
    simp [h1, this]
  · have : ¬ ((planeSwap d h).symm i).val < 2 := by rw [hv]; split_ifs <;> omega
    simp [h1, this]

/-- Angle condition for the plane-exchange band (l.6822): `|n₋ · n₊| ≤ |proj_{E⊥}n₋| + |proj_E n₊| ≤ 2ε`. -/
theorem planeS_band_angle {d : ℕ} (h : 4 ≤ d) (ε : ℝ) (a b : Pos d) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ha' : a ∈ planeBand d ε) (hb' : b ∈ planeBand d ε) :
    |inner ℝ a (planeS d b)| ≤ 2 * ε := by
  have hsub : planeE' d ⊆ (planeE d)ᶜ := by
    intro i hi
    simp only [planeE, planeE', Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  have hSb : ‖planeS d b‖ = 1 := by simpa using hb
  have t1 : |inner ℝ (coordMask (planeE d)ᶜ a) (planeS d b)| ≤ ε := by
    calc _ ≤ ‖coordMask (planeE d)ᶜ a‖ * ‖planeS d b‖ := abs_real_inner_le_norm _ _
      _ ≤ ε := by rw [hSb, mul_one]; exact ha'.le
  have t2 : |inner ℝ (coordMask (planeE d) a) (planeS d b)| ≤ ε := by
    rw [inner_mask_eq, mask_planeE_planeS h]
    calc _ ≤ ‖coordMask (planeE d) a‖ * ‖planeS d (coordMask (planeE' d) b)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖coordMask (planeE d)ᶜ b‖ := by
          gcongr
          · exact ha ▸ norm_mask_le _ a
          · rw [LinearIsometryEquiv.norm_map]; exact norm_mask_le_of_subset hsub b
      _ ≤ ε := by rw [one_mul]; exact hb'.le
  rw [inner_eq_mask_add_mask (planeE d)ᶜ, compl_compl]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 2 * ε := by linarith

/-! ### Witnesses for `IsSec5CapData` at both instantiations -/

theorem integral_toSphere_pos {d : ℕ} {f : Pos d → ℝ} (hf : Continuous f) (hnn : ∀ x, 0 ≤ f x)
    (x₀ : sphere (0 : Pos d) 1) (hx₀ : f x₀ ≠ 0) :
    0 < ∫ x, f x ∂((volume : Measure (Pos d)).toSphere) := by
  have hc : Continuous fun x : sphere (0 : Pos d) 1 => f x := hf.comp continuous_subtype_val
  have : CompactSpace (sphere (0 : Pos d) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
    (fun x => hnn x) hx₀

theorem exists_normalized {d : ℕ} {f : Pos d → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hnn : ∀ x, 0 ≤ f x) (x₀ : sphere (0 : Pos d) 1) (hx₀ : f x₀ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ (∫ x, c * f x ∂((volume : Measure (Pos d)).toSphere)) = 1 := by
  have hp := integral_toSphere_pos hf.continuous hnn x₀ hx₀
  refine ⟨(∫ x, f x ∂((volume : Measure (Pos d)).toSphere))⁻¹, inv_pos.mpr hp, ?_⟩
  rw [integral_const_mul, inv_mul_cancel₀ hp.ne']

/-- Source instance (`d ≥ 2`): a smooth cap density about `e_d`, rotationally symmetric about `e_d`. -/
theorem exists_srcCapData {d : ℕ} (h : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) (h2ε : 2 * ε < 1) :
    ∃ g : Pos d → ℝ, IsSec5CapData (srcS d) g ε
      (ball (EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1) ε)
      {R | R (EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1) =
        EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1} := by
  set e : Pos d := EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let q : Pos d → ℝ := fun x => ‖x - e‖ ^ 2 / ε ^ 2
  have hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).div_const _
  have he : ‖e‖ = 1 := by simp [e]
  have hχe : χ (q e) ≠ 0 := by
    have : q e = 0 := by simp [q]
    rw [this, χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)]; norm_num
  obtain ⟨c, hc, hint⟩ := exists_normalized (f := fun x => χ (q x)) (χ.contDiff.comp hq)
    (fun x => χ.nonneg) ⟨e, by simp [he]⟩ hχe
  refine ⟨fun x => c * χ (q x), isSec5Symmetry_srcS d, hε, h2ε,
    ContDiff.mul contDiff_const (χ.contDiff.comp hq), fun x => mul_nonneg hc.le χ.nonneg, ?_, hint,
    ?_, ?_⟩
  · intro x hx
    have : χ (q x) ≠ 0 := right_ne_zero_of_mul hx
    have hs : q x ∈ Function.support χ := this
    rw [χ.support_eq] at hs
    have hlt : ‖x - e‖ ^ 2 / ε ^ 2 < 1 := by
      have := mem_ball_zero_iff.mp hs
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
      simpa [χ, q] using this
    rw [div_lt_one (by positivity)] at hlt
    rw [mem_ball, dist_eq_norm]
    exact abs_lt_of_sq_lt_sq' hlt hε.le |>.2
  · intro R hR x
    have hR' : R e = e := hR
    have : ‖R x - e‖ = ‖x - e‖ := by
      conv_lhs => rw [← hR', ← map_sub, LinearIsometryEquiv.norm_map]
    simp only [q, this]
  · intro a b _ hb ha' hb'
    exact srcS_cap_angle h ε a b hb (by simpa [dist_eq_norm] using ha') (by simpa [dist_eq_norm] using hb')

/-- Complementary masks: `mask Tᶜ x = x - mask T x`. -/
theorem coordMask_compl {d : ℕ} (T : Finset (Fin d)) (x : Pos d) :
    coordMask Tᶜ x = x - coordMask T x := by
  ext i
  simp only [coordMask_apply, PiLp.sub_apply, Finset.mem_compl]
  by_cases hi : i ∈ T <;> simp [hi]

/-- Plane-exchange instance (`d ≥ 4`): the density `∝ χ(|proj_{E⊥} n|²/ε²)` (l.6817-6820). -/
theorem exists_planeCapData {d : ℕ} (h : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) (h2ε : 2 * ε < 1) :
    ∃ g : Pos d → ℝ, IsSec5CapData (planeS d) g ε (planeBand d ε)
      {R | ∀ x, coordMask (planeE d) (R x) = R (coordMask (planeE d) x)} := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let q : Pos d → ℝ := fun x => ‖coordMask (planeE d)ᶜ x‖ ^ 2 / ε ^ 2
  have hmask : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (coordMask (d := d) (planeE d)ᶜ) := by
    refine contDiff_piLp' 2 fun i => ?_
    simp only [coordMask_apply]
    split_ifs
    · exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    · exact contDiff_const
  have hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q :=
    ((contDiff_norm_sq ℝ).comp hmask).div_const _
  set e : Pos d := EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1
  have he : ‖e‖ = 1 := by simp [e]
  have hqe : q e = 0 := by
    have : coordMask (planeE d)ᶜ e = 0 := by
      ext i
      simp only [coordMask_apply, e, planeE, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
        true_and, EuclideanSpace.single, PiLp.single_apply]
      split_ifs with h1 h2 <;> simp_all [Fin.ext_iff]; omega
    simp [q, this]
  have hχe : χ (q e) ≠ 0 := by
    rw [hqe, χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)]; norm_num
  obtain ⟨c, hc, hint⟩ := exists_normalized (f := fun x => χ (q x)) (χ.contDiff.comp hq)
    (fun x => χ.nonneg) ⟨e, by simp [he]⟩ hχe
  refine ⟨fun x => c * χ (q x), isSec5Symmetry_planeS d, hε, h2ε,
    ContDiff.mul contDiff_const (χ.contDiff.comp hq), fun x => mul_nonneg hc.le χ.nonneg, ?_, hint,
    ?_, ?_⟩
  · intro x hx
    have : χ (q x) ≠ 0 := right_ne_zero_of_mul hx
    have hs : q x ∈ Function.support χ := this
    rw [χ.support_eq] at hs
    have hlt : ‖coordMask (planeE d)ᶜ x‖ ^ 2 / ε ^ 2 < 1 := by
      have := mem_ball_zero_iff.mp hs
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
      simpa [χ, q] using this
    rw [div_lt_one (by positivity)] at hlt
    show ‖coordMask (planeE d)ᶜ x‖ < ε
    exact abs_lt_of_sq_lt_sq' hlt hε.le |>.2
  · intro R hR x
    have hR' : ∀ x, coordMask (planeE d) (R x) = R (coordMask (planeE d) x) := hR
    have : ‖coordMask (planeE d)ᶜ (R x)‖ = ‖coordMask (planeE d)ᶜ x‖ := by
      rw [coordMask_compl, coordMask_compl, hR', ← map_sub, LinearIsometryEquiv.norm_map]
    simp only [q, this]
  · intro a b ha hb ha' hb'
    exact planeS_band_angle h ε a b ha hb ha' hb'

end KineticRiesz.LaneG
