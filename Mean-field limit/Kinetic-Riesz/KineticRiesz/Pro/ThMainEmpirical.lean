module

public import KineticRiesz.Pro.ThMainLabels

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassPathMeas

variable {d N k : ℕ} {s T : ℝ}

theorem variance_bound {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] (hN : 0 < N)
    (X : Fin N → α → ℝ) (hm : ∀ i, Measurable (X i))
    (B : ℝ) (hb : ∀ i z, |X i z| ≤ B)
    (δ : ℝ) (hd : 0 ≤ δ)
    (hc : ∀ i j, i ≠ j → (∫ z, X i z * X j z ∂P) ≤ δ) :
    Integrable (fun z => ((N : ℝ)⁻¹ * ∑ i, X i z) ^ 2) P ∧
    (∫ z, ((N : ℝ)⁻¹ * ∑ i, X i z) ^ 2 ∂P) ≤ B ^ 2 / N + δ := by
  have hpp (i j) (z : α) : ‖X i z * X j z‖ ≤ B ^ 2 := by
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (hb _ _) (hb _ _) (abs_nonneg _) ((abs_nonneg _).trans (hb i z))
  have hij (i j) : Integrable (fun z => X i z * X j z) P :=
    Integrable.of_bound ((hm i).mul (hm j)).aestronglyMeasurable _ (ae_of_all _ (hpp i j))
  have hsum (i) : Integrable (fun z => ∑ j, X i z * X j z) P :=
    integrable_finsetSum _ fun j _ => hij i j
  have hpt (i j) :
      (∫ z, X i z * X j z ∂P) ≤ (if i = j then B^2 else 0) + δ := by
    by_cases h : i = j
    · rw [ite_eq_left h]
      refine le_add_of_le_of_nonneg ?_ hd
      have := norm_integral_le_of_norm_le_const (μ := P)
        (f := fun z => X i z * X j z) (ae_of_all _ (hpp i j))
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using this)
    · simpa [h] using hc i j h

  have e (z : α) : ((N : ℝ)⁻¹ * ∑ i, X i z) ^ 2 =
      ((N : ℝ)⁻¹)^2 * ∑ i, ∑ j, X i z * X j z := by
    rw [mul_pow, sq (∑ i, X i z), Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [e]
  refine ⟨(integrable_finsetSum _ (fun i _ => hsum i)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hsum i]
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ ((N : ℝ)⁻¹)^2 * ∑ i : Fin N, ∑ j : Fin N, ((if i = j then B^2 else 0) + δ) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (sq_nonneg _)
      rw [integral_finsetSum _ (fun j _ => hij i j)]
      exact Finset.sum_le_sum fun j _ => hpt i j
    _ = _ := by
      simp [Finset.sum_add_distrib]
      field_simp

theorem symm_cov (hs : 0 ≤ s) {P : Measure (Config d N)}
    (hsym : IsSymmetric P) (g : Trace d T → ℝ) (hg : Measurable g)
    (hN : 2 ≤ N) {i j : Fin N} (hij : i ≠ j) :
    (∫ Z, g (pathOf (odeField s 1) T Z i) * g (pathOf (odeField s 1) T Z j) ∂P) =
    ∫ Z, g (pathOf (odeField s 1) T Z (Fin.castLE hN 0)) *
      g (pathOf (odeField s 1) T Z (Fin.castLE hN 1)) ∂P := by
  have hinj : Function.Injective ![i, j] := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [Ne.symm hij]
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair _ _ (Fin.castLE_injective hN) hinj
  have hm : Measurable fun Z : Config d N => Z ∘ σ := by fun_prop
  conv_rhs => rw [← hsym σ]
  have hgm : Measurable (fun Z : Config d N => g (pathOf (odeField s 1) T Z (Fin.castLE hN 0)) *
      g (pathOf (odeField s 1) T Z (Fin.castLE hN 1))) :=
    (hg.comp (trace_meas hs T _)).mul (hg.comp (trace_meas hs T _))
  rw [integral_map hm.aemeasurable hgm.aestronglyMeasurable]
  simp [trace_equiv, hσ]

variable {γ : Phase d → Trace d T}
theorem empirical_of_labels (hs : 0 ≤ s) (hγ : Measurable γ)
    (Q : (n : ℕ) → Measure (Config d n)) [∀ n, IsProbabilityMeasure (Q n)]
    (hsym : ∀ n, IsSymmetric (Q n)) (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
    (h : FixedLabelsLaw (fun n => n) (fun _ => odeField s 1) T Q μ γ) :
    EqPaths (fun n => n) (fun _ => odeField s 1) T Q μ γ := by
  intro φ ε hε
  let c := ∫ z, φ (γ z) ∂μ
  let g := fun p : Trace d T => φ p - c
  let B := ‖φ‖ + |c|
  have hg : Measurable g := φ.continuous.measurable.sub measurable_const

  have hb (p) : |g p| ≤ B :=
    (abs_sub _ _).trans (add_le_add_left (φ.norm_coe_le_norm p) _)
  let ψ : BoundedContinuousFunction (Fin 2 → Trace d T) ℝ :=
    { toFun := fun p => g (p 0) * g (p 1)
      continuous_toFun := by unfold g; fun_prop
      map_bounded' := by
        have hle (p : Fin 2 → Trace d T) : |g (p 0) * g (p 1)| ≤ B ^ 2 := by
          rw [abs_mul, sq]
          exact mul_le_mul (hb _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (hb (p 0)))
        exact ⟨B ^ 2 + B ^ 2, fun x y => by
          rw [Real.dist_eq]; exact (abs_sub _ _).trans (add_le_add (hle _) (hle _))⟩ }
  have hmean : (∫ z, g (γ z) ∂μ) = 0 := by
    have hi : Integrable (fun z => φ (γ z)) μ :=
      Integrable.of_bound (φ.continuous.measurable.comp hγ).aestronglyMeasurable _
        (ae_of_all _ fun z => φ.norm_coe_le_norm _)
    unfold g
    rw [integral_sub hi (integrable_const c), integral_const, probReal_univ, one_smul, sub_self]
  have hcov : (∫ z, ψ (fun i => γ (z i)) ∂(Measure.pi fun _ : Fin 2 => μ)) = 0 := by
    let f : Phase d × Phase d → ℝ := fun z => g (γ z.1) * g (γ z.2)
    have hf : Measurable f := ((hg.comp hγ).comp measurable_fst).mul
      ((hg.comp hγ).comp measurable_snd)
    have e : (∫ z, f z ∂μ.prod μ) = 0 := by
      rw [show f = (fun z => (g ∘ γ) z.1 * (g ∘ γ) z.2) from rfl,
        integral_prod_mul]
      simp [hmean]
    rw [← Impl.LaneF.restore_map_pair_pi μ (show (0:Fin 2) ≠ 1 by decide),
      integral_map (by fun_prop) hf.aestronglyMeasurable] at e
    exact e

  let E := fun n => {Z : Config d n | ε <
    |(n:ℝ)⁻¹ * ∑ i, φ (pathOf (odeField s 1) T Z i) - c|}
  suffices ht : Tendsto (fun n => (Q n).real (E n)) atTop (𝓝 0) by
    have he (n) : ENNReal.ofReal ((Q n).real (E n)) = Q n (E n) := ofReal_measureReal
    simpa only [he, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  let δ := η * ε ^ 2 / 2
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_ge_atTop 2, h 2 (by decide) ψ δ hδ,
    (tendsto_const_div_atTop_nhds_zero_nat (B ^ 2)).eventually_lt_const hδ]
    with n hn hn' hlim
  let X := fun i (Z : Config d n) => g (pathOf (odeField s 1) T Z i)
  have hc (i j) (hij : i ≠ j) : (∫ z, X i z * X j z ∂Q n) ≤ δ := by
    specialize hn' hn
    rw [hcov, sub_zero] at hn'
    unfold X
    rw [symm_cov hs (hsym n) _ hg hn hij]
    exact (le_abs_self _).trans hn'
  obtain ⟨hi,hv⟩ := variance_bound (show 0 < n by omega) X
    (fun i => hg.comp (trace_meas hs T i)) B (fun i z => hb _) δ hδ.le hc
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z => sq_nonneg _) hi (ε ^ 2)
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have e (Z) : (n:ℝ)⁻¹ * ∑ i, X i Z =
      (n:ℝ)⁻¹ * ∑ i, φ (pathOf (odeField s 1) T Z i) - c := by
    simp [X, g, Finset.sum_sub_distrib, mul_sub, inv_mul_cancel_left₀ hn0]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  apply lt_of_mul_lt_mul_right _ (sq_nonneg ε)
  calc
    _ ≤ (Q n).real {Z | ε^2 ≤ ((n:ℝ)⁻¹ * ∑ i, X i Z)^2} * ε^2 :=
      mul_le_mul_of_nonneg_right (measureReal_mono fun Z hz => by
        simp only [mem_ofPred_eq, e]
        rw [← sq_abs (_ - c)]
        exact pow_le_pow_left₀ hε.le (le_of_lt hz) _) (sq_nonneg _)
    _ ≤ B^2 / n + δ := by linarith
    _ < _ := by dsimp [δ] at *; linarith

