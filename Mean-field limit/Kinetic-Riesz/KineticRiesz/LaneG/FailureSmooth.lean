module

public import KineticRiesz.LaneG.FailureProduct
public import KineticRiesz.LaneG.FailurePartition
public import KineticRiesz.Frozen.Shared.IsSymmetric
public import KineticRiesz.Frozen.Shared.marg

/-!
# th:failure, node F16b: the kernel-smoothed law (`sec:smoothing`, eq:smoothing, l.6744-6762)

Consumer: the provider (`Q_N` must be a `C_c^∞` symmetric density with first marginal exactly `f₀`).
Applying `L(z,z') = f(z') ∑_j ψ_j(z) ψ_j(z') / ∫ ψ_j f` to each phase of a law `μ` gives the density
`q(Z) = ∑_J w_J ∏_i a_{J i} f(Z_i) ψ_{J i}(Z_i)`, `w_J = E_μ ∏_i ψ_{J i}(Z_i)`, `a_j = (∫ ψ_j f)⁻¹`
(the Lean convention `0⁻¹ = 0` omits the terms with zero denominator, as the source does).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set KineticRiesz.LaneG
open scoped ENNReal

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- `a_j = (∫ ψ_j f)⁻¹`. -/
@[expose] def smCoef (f : Phase d → ℝ) (ψ : ι → Phase d → ℝ) (j : ι) : ℝ :=
  (∫ z, ψ j z * f z)⁻¹

/-- `w_J = E_μ ∏_i ψ_{J i}(Z_i)`. -/
@[expose] def smWt {N : ℕ} (μ : Measure (Config d N)) (ψ : ι → Phase d → ℝ) (J : Fin N → ι) : ℝ :=
  ∫ Z, ∏ i, ψ (J i) (Z i) ∂μ

/-- The smoothed density. -/
@[expose] def smDens {N : ℕ} (f : Phase d → ℝ) (ψ : ι → Phase d → ℝ) (μ : Measure (Config d N))
    (Z : Config d N) : ℝ :=
  ∑ J : Fin N → ι, smWt μ ψ J * ∏ i, (smCoef f ψ (J i) * (f (Z i) * ψ (J i) (Z i)))

omit [Fintype ι] in
theorem smCoef_nonneg {f : Phase d → ℝ} {ψ : ι → Phase d → ℝ} (hf : ∀ z, 0 ≤ f z)
    (hψ : ∀ j z, 0 ≤ ψ j z) (j : ι) : 0 ≤ smCoef f ψ j :=
  inv_nonneg.2 (integral_nonneg fun z => mul_nonneg (hψ j z) (hf z))

omit [Fintype ι] in
theorem smWt_nonneg {N : ℕ} (μ : Measure (Config d N)) {ψ : ι → Phase d → ℝ}
    (hψ : ∀ j z, 0 ≤ ψ j z) (J : Fin N → ι) : 0 ≤ smWt μ ψ J :=
  integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => hψ _ _

theorem smDens_nonneg {N : ℕ} {f : Phase d → ℝ} {ψ : ι → Phase d → ℝ} (μ : Measure (Config d N))
    (hf : ∀ z, 0 ≤ f z) (hψ : ∀ j z, 0 ≤ ψ j z) (Z : Config d N) : 0 ≤ smDens f ψ μ Z :=
  Finset.sum_nonneg fun J _ => mul_nonneg (smWt_nonneg μ hψ J) (Finset.prod_nonneg fun _ _ =>
    mul_nonneg (smCoef_nonneg hf hψ _) (mul_nonneg (hf _) (hψ _ _)))

theorem contDiff_smDens {N : ℕ} {f : Phase d → ℝ} {ψ : ι → Phase d → ℝ} (μ : Measure (Config d N))
    (hfs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hψs : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ j)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (smDens f ψ μ) := by
  unfold smDens
  refine ContDiff.sum fun J _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  exact contDiff_const.mul ((hfs.comp (contDiff_apply ℝ (fun _ : Fin N => Phase d) i)).mul
    ((hψs (J i)).comp (contDiff_apply ℝ (fun _ : Fin N => Phase d) i)))

theorem hasCompactSupport_smDens {N : ℕ} {f : Phase d → ℝ} {ψ : ι → Phase d → ℝ}
    (μ : Measure (Config d N)) (hfc : HasCompactSupport f) :
    HasCompactSupport (smDens f ψ μ) := by
  refine HasCompactSupport.intro (isCompact_univ_pi fun _ => hfc) fun Z hZ => ?_
  simp only [mem_univ_pi, not_forall] at hZ
  obtain ⟨i, hi⟩ := hZ
  have h0 : f (Z i) = 0 := image_eq_zero_of_notMem_tsupport hi
  unfold smDens
  refine Finset.sum_eq_zero fun J _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0]; ring), mul_zero]

/-- Permutation invariance of the smoothed density for a symmetric law. -/
theorem smDens_perm {N : ℕ} {f : Phase d → ℝ} {ψ : ι → Phase d → ℝ} (hψm : ∀ j, Measurable (ψ j))
    {μ : Measure (Config d N)} (hμ : IsSymmetric μ) (σ : Equiv.Perm (Fin N)) (Z : Config d N) :
    smDens f ψ μ (Z ∘ σ) = smDens f ψ μ Z := by
  have hw : ∀ J : Fin N → ι, smWt μ ψ (J ∘ σ.symm) = smWt μ ψ J := fun J => by
    unfold smWt
    have hm : Measurable fun Z : Config d N => Z ∘ σ := by fun_prop
    have hFm : Measurable fun Z : Config d N => ∏ i, ψ (J i) (Z i) :=
      Finset.measurable_prod _ fun i _ => (hψm (J i)).comp (measurable_pi_apply i)
    conv_rhs => rw [← hμ σ]
    rw [integral_map hm.aemeasurable hFm.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
    exact (Fintype.prod_equiv σ (fun i => ψ (J i) (Z (σ i))) (fun k => ψ (J (σ.symm k)) (Z k))
      fun i => by simp).symm
  unfold smDens
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl ι)) _ _ fun J => ?_
  rw [show (Equiv.arrowCongr σ (Equiv.refl ι)) J = J ∘ σ.symm from rfl, hw J]
  congr 1
  exact Fintype.prod_equiv σ _ _ fun i => by simp

theorem volume_map_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (volume : Measure (Config d N)).map (fun Z => Z ∘ σ) = volume := by
  rw [volume_pi]
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hm : Measurable fun Z : Config d N => Z ∘ σ := by fun_prop
  have hpre : (fun Z : Config d N => Z ∘ σ) ⁻¹' univ.pi s = univ.pi fun j => s (σ.symm j) := by
    ext Z
    simp only [mem_preimage, mem_univ_pi, Function.comp_apply]
    constructor
    · intro h j; simpa using h (σ.symm j)
    · intro h i; simpa using h (σ i)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  exact Equiv.prod_comp σ.symm (fun i => (volume : Measure (Phase d)) (s i))

theorem isSymmetric_densLaw {N : ℕ} {q : Config d N → ℝ} (hqm : Measurable q)
    (hq : ∀ (σ : Equiv.Perm (Fin N)) Z, q (Z ∘ σ) = q Z) : IsSymmetric (densLaw q) := by
  intro σ
  have hm : Measurable fun Z : Config d N => Z ∘ σ := by fun_prop
  ext A hA
  rw [Measure.map_apply hm hA, densLaw, withDensity_apply _ (hm hA), withDensity_apply _ hA]
  conv_rhs => rw [← volume_map_perm σ]
  rw [setLIntegral_map hA (show Measurable fun Z => ENNReal.ofReal (q Z) from
    ENNReal.measurable_ofReal.comp hqm) hm]
  simp only [hq]

omit [Fintype ι] in
theorem isSymmetric_smDens {N : ℕ} {f : Phase d → ℝ} {ψ : ι → Phase d → ℝ} [Fintype ι]
    (hfm : Measurable f) (hψm : ∀ j, Measurable (ψ j)) {μ : Measure (Config d N)}
    (hμ : IsSymmetric μ) : IsSymmetric (densLaw (smDens f ψ μ)) := by
  refine isSymmetric_densLaw ?_ fun σ Z => smDens_perm hψm hμ σ Z
  unfold smDens
  exact Finset.measurable_sum _ fun J _ => measurable_const.mul (Finset.measurable_prod _
    fun i _ => measurable_const.mul ((hfm.comp (measurable_pi_apply i)).mul
      ((hψm (J i)).comp (measurable_pi_apply i))))

/-- The one-phase factor `T_j = a_j f ψ_j`. -/
@[expose] def smT (f : Phase d → ℝ) (ψ : ι → Phase d → ℝ) (j : ι) (z : Phase d) : ℝ :=
  smCoef f ψ j * (f z * ψ j z)

/-- Mass of a box under the smoothed law. -/
theorem densLaw_smDens_box {N : ℕ} {f : Phase d → ℝ} {ψ : ι → Phase d → ℝ}
    (μ : Measure (Config d N)) (hf0 : ∀ z, 0 ≤ f z) (hψ0 : ∀ j z, 0 ≤ ψ j z)
    (hTm : ∀ j, Measurable (smT f ψ j)) (hTi : ∀ j, Integrable (smT f ψ j))
    (S : Fin N → Set (Phase d)) (hS : ∀ i, MeasurableSet (S i)) :
    densLaw (smDens f ψ μ) (univ.pi S) = ENNReal.ofReal
      (∑ J : Fin N → ι, smWt μ ψ J * ∏ i, ∫ z in S i, smT f ψ (J i) z) := by
  have hT0 : ∀ j z, 0 ≤ smT f ψ j z := fun j z =>
    mul_nonneg (smCoef_nonneg hf0 hψ0 j) (mul_nonneg (hf0 z) (hψ0 j z))
  have hI0 : ∀ j (S' : Set (Phase d)), 0 ≤ ∫ z in S', smT f ψ j z := fun j S' =>
    integral_nonneg fun z => hT0 j z
  rw [densLaw, withDensity_apply _ (MeasurableSet.univ_pi hS), volume_pi, Measure.restrict_pi_pi]
  have hpt : ∀ Z : Config d N, ENNReal.ofReal (smDens f ψ μ Z) =
      ∑ J : Fin N → ι, ENNReal.ofReal (smWt μ ψ J) * ∏ i, ENNReal.ofReal (smT f ψ (J i) (Z i)) := by
    intro Z
    rw [show smDens f ψ μ Z = ∑ J : Fin N → ι, smWt μ ψ J * ∏ i, smT f ψ (J i) (Z i) from rfl]
    rw [ENNReal.ofReal_sum_of_nonneg fun J _ => mul_nonneg (smWt_nonneg μ hψ0 J)
      (Finset.prod_nonneg fun i _ => hT0 _ _)]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [ENNReal.ofReal_mul (smWt_nonneg μ hψ0 J), ENNReal.ofReal_prod_of_nonneg fun i _ => hT0 _ _]
  simp_rw [hpt]
  rw [lintegral_finsetSum (f := fun (J : Fin N → ι) (Z : Config d N) =>
      ENNReal.ofReal (smWt μ ψ J) * ∏ i, ENNReal.ofReal (smT f ψ (J i) (Z i)))
    _ fun J _ => measurable_const.mul (Finset.measurable_prod _ fun i _ =>
    ENNReal.measurable_ofReal.comp ((hTm (J i)).comp (measurable_pi_apply i)))]
  rw [ENNReal.ofReal_sum_of_nonneg fun J _ => mul_nonneg (smWt_nonneg μ hψ0 J)
    (Finset.prod_nonneg fun i _ => hI0 _ _)]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [lintegral_const_mul _ (show Measurable fun Z : Config d N =>
      ∏ i, ENNReal.ofReal (smT f ψ (J i) (Z i)) from Finset.measurable_prod _ fun i _ =>
      ENNReal.measurable_ofReal.comp ((hTm (J i)).comp (measurable_pi_apply i))),
    lintegral_pi_prod N _ (fun i z => ENNReal.ofReal (smT f ψ (J i) z))
      (fun i => ENNReal.measurable_ofReal.comp (hTm (J i))),
    ENNReal.ofReal_mul (smWt_nonneg μ hψ0 J), ENNReal.ofReal_prod_of_nonneg fun i _ => hI0 _ _]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (ofReal_integral_eq_lintegral_ofReal (hTi (J i)).integrableOn
    (Filter.Eventually.of_forall fun z => hT0 _ z)).symm

theorem integral_densMeas_eq {f : Phase d → ℝ} (hfm : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    (g : Phase d → ℝ) : ∫ z, g z ∂(densMeas f) = ∫ z, f z * g z := by
  rw [densMeas, integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext z
  rw [ENNReal.toReal_ofReal (hf0 z), smul_eq_mul]

theorem integral_comp_eval {N : ℕ} {f : Phase d → ℝ} (hfm : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    {μ : Measure (Config d N)} (i : Fin N) (hmarg : μ.map (fun Z => Z i) = densMeas f)
    {g : Phase d → ℝ} (hg : Measurable g) : ∫ Z, g (Z i) ∂μ = ∫ z, f z * g z := by
  rw [← integral_densMeas_eq hfm hf0, ← hmarg,
    integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable]

omit [Fintype ι] in
theorem psi_le_one {ψ : ι → Phase d → ℝ} [Fintype ι] (hψ0 : ∀ j z, 0 ≤ ψ j z)
    (hψ1 : ∀ z, ∑ j, ψ j z ≤ 1) (j : ι) (z : Phase d) : ψ j z ≤ 1 :=
  (Finset.single_le_sum (fun k _ => hψ0 k z) (Finset.mem_univ j)).trans (hψ1 z)

/-- Expansion of weighted sums of the `w_J`. -/
theorem sum_smWt_mul_prod {N : ℕ} {ψ : ι → Phase d → ℝ} (hψm : ∀ j, Measurable (ψ j))
    (hψ0 : ∀ j z, 0 ≤ ψ j z) (hψ1 : ∀ z, ∑ j, ψ j z ≤ 1) (μ : Measure (Config d N))
    [IsFiniteMeasure μ] (b : Fin N → ι → ℝ) :
    ∑ J : Fin N → ι, smWt μ ψ J * ∏ i, b i (J i) =
      ∫ Z, ∏ i, ∑ j, b i j * ψ j (Z i) ∂μ := by
  have hint : ∀ J : Fin N → ι, Integrable (fun Z : Config d N => ∏ i, ψ (J i) (Z i)) μ := by
    intro J
    refine Integrable.of_bound (C := 1) (Finset.measurable_prod _ fun i _ =>
      (hψm (J i)).comp (measurable_pi_apply i)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => hψ0 _ _)]
    exact Finset.prod_le_one₀ (fun i _ => hψ0 _ _) fun i _ => psi_le_one hψ0 hψ1 _ _
  have hexp : ∀ Z : Config d N, ∏ i, ∑ j, b i j * ψ j (Z i) =
      ∑ J : Fin N → ι, (∏ i, b i (J i)) * ∏ i, ψ (J i) (Z i) := by
    intro Z
    rw [Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun J _ => (hint J).const_mul _]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [integral_const_mul, mul_comm]
  rfl

section Marginal

variable {f : Phase d → ℝ} {ψ : ι → Phase d → ℝ}

omit [Fintype ι] in
theorem integrable_f_mul_psi [Fintype ι] (hfm : Measurable f) (hfi : Integrable f)
    (hψm : ∀ j, Measurable (ψ j)) (hψ0 : ∀ j z, 0 ≤ ψ j z) (hψ1 : ∀ z, ∑ j, ψ j z ≤ 1) (j : ι) :
    Integrable fun z => f z * ψ j z := by
  refine hfi.mono (hfm.mul (hψm j)).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [norm_mul, Real.norm_eq_abs (ψ j z), abs_of_nonneg (hψ0 j z)]
  exact mul_le_of_le_one_right (norm_nonneg _) (psi_le_one hψ0 hψ1 j z)

omit [Fintype ι] in
theorem setIntegral_smT [Fintype ι] (j : ι) (A : Set (Phase d)) :
    ∫ z in A, smT f ψ j z = (∫ z, f z * ψ j z)⁻¹ * ∫ z in A, f z * ψ j z := by
  unfold smT smCoef
  rw [integral_const_mul]
  congr 2
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => mul_comm _ _)

omit [Fintype ι] in
/-- `(∫_A T_j) · ∫ f ψ_j = ∫_A f ψ_j`, including the omitted case `∫ f ψ_j = 0`. -/
theorem setIntegral_smT_mul [Fintype ι] (hfm : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    (hfi : Integrable f) (hψm : ∀ j, Measurable (ψ j)) (hψ0 : ∀ j z, 0 ≤ ψ j z)
    (hψ1 : ∀ z, ∑ j, ψ j z ≤ 1) (j : ι) (A : Set (Phase d)) :
    (∫ z in A, smT f ψ j z) * ∫ z, f z * ψ j z = ∫ z in A, f z * ψ j z := by
  rw [setIntegral_smT]
  by_cases hc : ∫ z, f z * ψ j z = 0
  · have hle : ∫ z in A, f z * ψ j z ≤ ∫ z, f z * ψ j z :=
      setIntegral_le_integral (integrable_f_mul_psi hfm hfi hψm hψ0 hψ1 j)
        (Filter.Eventually.of_forall fun z => mul_nonneg (hf0 z) (hψ0 j z))
    have hge : 0 ≤ ∫ z in A, f z * ψ j z :=
      integral_nonneg fun z => mul_nonneg (hf0 z) (hψ0 j z)
    rw [hc] at hle ⊢
    simp [le_antisymm hle hge]
  · field_simp

omit [Fintype ι] in
theorem ae_sum_psi_eq_one [Fintype ι] (hfm : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    (hfi : Integrable f) (hψm : ∀ j, Measurable (ψ j)) (hψ0 : ∀ j z, 0 ≤ ψ j z)
    (hψ1 : ∀ z, ∑ j, ψ j z ≤ 1) (hψK : ∀ z, f z ≠ 0 → ∑ j, ψ j z = 1) :
    ∀ᵐ z ∂(densMeas f), ∑ j, (∫ w, smT f ψ j w) * ψ j z = 1 := by
  have hz : ∀ j, ∀ᵐ z ∂(volume : Measure (Phase d)),
      (∫ w, f w * ψ j w) = 0 → f z * ψ j z = 0 := by
    intro j
    by_cases hc : ∫ w, f w * ψ j w = 0
    · have := (integral_eq_zero_iff_of_nonneg (fun z => mul_nonneg (hf0 z) (hψ0 j z))
        (integrable_f_mul_psi hfm hfi hψm hψ0 hψ1 j)).1 hc
      filter_upwards [this] with z hz _ using hz
    · exact Filter.Eventually.of_forall fun z h => absurd h hc
  rw [densMeas, ae_withDensity_iff' hfm.ennreal_ofReal.aemeasurable]
  filter_upwards [ae_all_iff.2 hz] with z hz hfz
  have hfz' : f z ≠ 0 := fun h => hfz (by rw [h, ENNReal.ofReal_zero])
  rw [← hψK z hfz']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← setIntegral_univ, setIntegral_smT, setIntegral_univ]
  by_cases hc : ∫ w, f w * ψ j w = 0
  · have h0 : ψ j z = 0 := by
      rcases mul_eq_zero.1 (hz j hc) with h | h
      · exact absurd h hfz'
      · exact h
    simp [h0]
  · field_simp

end Marginal

/-- **Exact one-particle marginals** of the smoothed law (only `μ`'s marginals are used). -/
theorem map_eval_densLaw_smDens {N : ℕ} {f : Phase d → ℝ} {ψ : ι → Phase d → ℝ}
    (hfm : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hfi : Integrable f)
    (hψm : ∀ j, Measurable (ψ j)) (hψ0 : ∀ j z, 0 ≤ ψ j z) (hψ1 : ∀ z, ∑ j, ψ j z ≤ 1)
    (hψK : ∀ z, f z ≠ 0 → ∑ j, ψ j z = 1) {μ : Measure (Config d N)} [IsFiniteMeasure μ]
    (hmarg : ∀ i, μ.map (fun Z => Z i) = densMeas f) (i₀ : Fin N) :
    (densLaw (smDens f ψ μ)).map (fun Z => Z i₀) = densMeas f := by
  classical
  have hTm : ∀ j, Measurable (smT f ψ j) := fun j => measurable_const.mul (hfm.mul (hψm j))
  have hTi : ∀ j, Integrable (smT f ψ j) := fun j =>
    (integrable_f_mul_psi hfm hfi hψm hψ0 hψ1 j).const_mul _
  ext A hA
  rw [Measure.map_apply (measurable_pi_apply i₀) hA]
  set S : Fin N → Set (Phase d) := Function.update (fun _ => univ) i₀ A with hS
  have hpre : (fun Z : Config d N => Z i₀) ⁻¹' A = univ.pi S := Set.eval_preimage
  have hSm : ∀ i, MeasurableSet (S i) := by
    intro i
    by_cases h : i = i₀
    · subst h; simpa [S] using hA
    · simp [S, h]
  have hSi₀ : S i₀ = A := by simp [S]
  rw [hpre, densLaw_smDens_box μ hf0 hψ0 hTm hTi S hSm, sum_smWt_mul_prod hψm hψ0 hψ1 μ (fun i j => ∫ z in S i, smT f ψ j z)]
  have hother : ∀ᵐ Z ∂μ, ∀ i, i ≠ i₀ →
      ∑ j, (∫ z in S i, smT f ψ j z) * ψ j (Z i) = 1 := by
    rw [ae_all_iff]
    intro i
    have h0 := ae_sum_psi_eq_one hfm hf0 hfi hψm hψ0 hψ1 hψK
    rw [← hmarg i] at h0
    filter_upwards [ae_of_ae_map (measurable_pi_apply i).aemeasurable h0] with Z hZ hi
    simpa [S, Function.update_of_ne hi] using hZ
  rw [integral_congr_ae (hother.mono fun Z hZ =>
    Finset.prod_eq_single i₀ (fun i _ hi => hZ i hi) (by simp)), hSi₀]
  have hgm : Measurable fun z => ∑ j, (∫ w in A, smT f ψ j w) * ψ j z :=
    Finset.measurable_sum _ fun j _ => measurable_const.mul (hψm j)
  rw [integral_comp_eval hfm hf0 i₀ (hmarg i₀) hgm]
  have hstep : ∫ z, f z * ∑ j, (∫ w in A, smT f ψ j w) * ψ j z =
      ∑ j, ∫ z in A, f z * ψ j z := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ =>
      ((integrable_f_mul_psi hfm hfi hψm hψ0 hψ1 j).const_mul (∫ w in A, smT f ψ j w)).congr
        (Filter.Eventually.of_forall fun z => by simp only; ring)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← setIntegral_smT_mul hfm hf0 hfi hψm hψ0 hψ1 j A, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => by simp only; ring)
  rw [hstep, ← integral_finsetSum _ fun j _ =>
    (integrable_f_mul_psi hfm hfi hψm hψ0 hψ1 j).integrableOn]
  have hsum : ∀ z, ∑ j, f z * ψ j z = f z := by
    intro z
    rw [← Finset.mul_sum]
    by_cases h : f z = 0
    · rw [h, zero_mul]
    · rw [hψK z h, mul_one]
  simp_rw [hsum]
  rw [densMeas, withDensity_apply _ hA, ofReal_integral_eq_lintegral_ofReal hfi.integrableOn
    (Filter.Eventually.of_forall fun z => hf0 z)]

/-- Total mass one (all `N`, including `N = 0`). -/
theorem densLaw_smDens_univ {N : ℕ} {f : Phase d → ℝ} {ψ : ι → Phase d → ℝ}
    (hfm : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hfi : Integrable f)
    (hψm : ∀ j, Measurable (ψ j)) (hψ0 : ∀ j z, 0 ≤ ψ j z) (hψ1 : ∀ z, ∑ j, ψ j z ≤ 1)
    (hψK : ∀ z, f z ≠ 0 → ∑ j, ψ j z = 1) {μ : Measure (Config d N)} [IsProbabilityMeasure μ]
    (hmarg : ∀ i, μ.map (fun Z => Z i) = densMeas f) :
    densLaw (smDens f ψ μ) univ = 1 := by
  have hTm : ∀ j, Measurable (smT f ψ j) := fun j => measurable_const.mul (hfm.mul (hψm j))
  have hTi : ∀ j, Integrable (smT f ψ j) := fun j =>
    (integrable_f_mul_psi hfm hfi hψm hψ0 hψ1 j).const_mul _
  rw [show (univ : Set (Config d N)) = univ.pi (fun _ => univ) from (Set.pi_univ univ).symm,
    densLaw_smDens_box μ hf0 hψ0 hTm hTi _ fun _ => MeasurableSet.univ,
    sum_smWt_mul_prod hψm hψ0 hψ1 μ (fun _ j => ∫ z in univ, smT f ψ j z)]
  have hall : ∀ᵐ Z ∂μ, ∀ i, ∑ j, (∫ z in univ, smT f ψ j z) * ψ j (Z i) = 1 := by
    rw [ae_all_iff]
    intro i
    have h0 := ae_sum_psi_eq_one hfm hf0 hfi hψm hψ0 hψ1 hψK
    rw [← hmarg i] at h0
    filter_upwards [ae_of_ae_map (measurable_pi_apply i).aemeasurable h0] with Z hZ
    simpa using hZ
  rw [integral_congr_ae (hall.mono fun Z hZ => Finset.prod_eq_one fun i _ => hZ i)]
  simp

theorem isCcProbDensity_smDens {N : ℕ} {f : Phase d → ℝ} {ψ : ι → Phase d → ℝ}
    (hf : IsCcProbDensity f)
    (hψs : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ j)) (hψ0 : ∀ j z, 0 ≤ ψ j z)
    (hψ1 : ∀ z, ∑ j, ψ j z ≤ 1) (hψK : ∀ z, f z ≠ 0 → ∑ j, ψ j z = 1)
    {μ : Measure (Config d N)} [IsProbabilityMeasure μ]
    (hmarg : ∀ i, μ.map (fun Z => Z i) = densMeas f) :
    IsCcProbDensity (smDens f ψ μ) := by
  obtain ⟨hfs, hfc, hf0, -⟩ := hf
  have hfm : Measurable f := hfs.continuous.measurable
  have hfi : Integrable f := hfs.continuous.integrable_of_hasCompactSupport hfc
  have hψm : ∀ j, Measurable (ψ j) := fun j => (hψs j).continuous.measurable
  have hq := contDiff_smDens μ hfs hψs
  have hqc := hasCompactSupport_smDens (ψ := ψ) μ hfc
  refine ⟨hq, hqc, smDens_nonneg μ hf0 hψ0, ?_⟩
  have hU := densLaw_smDens_univ hfm hf0 hfi hψm hψ0 hψ1 hψK hmarg
  rw [densLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hU
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun Z =>
    smDens_nonneg μ hf0 hψ0 Z) hq.continuous.aestronglyMeasurable]
  rw [hU, ENNReal.toReal_one]

/-- The `marg 1 n` form of an exact first marginal. -/
theorem marg_one_eq_prodLaw {n : ℕ} {f : Phase d → ℝ} {Q : Measure (Config d (1 + n))}
    (h0 : Q.map (fun Z => Z (Fin.castAdd n 0)) = densMeas f) : marg 1 n Q = prodLaw f 1 := by
  have hσ : SigmaFinite (densMeas f) := by unfold densMeas; infer_instance
  unfold marg prodLaw
  have hm : Measurable fun Z : Config d (1 + n) => fun i : Fin 1 => Z (Fin.castAdd n i) := by
    fun_prop
  refine (Measure.pi_eq fun S hS => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS), Fin.prod_univ_one, ← h0,
    Measure.map_apply (measurable_pi_apply (Fin.castAdd n (0 : Fin 1))) (hS 0)]
  congr 1
  ext Z
  simp only [mem_preimage, mem_univ_pi]
  exact ⟨fun h => h 0, fun h i => by rwa [Subsingleton.elim i 0]⟩

end KineticRiesz.Impl.LaneG.Failure
