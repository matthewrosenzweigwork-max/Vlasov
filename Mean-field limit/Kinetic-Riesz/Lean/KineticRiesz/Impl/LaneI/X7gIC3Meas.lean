module

public import KineticRiesz.Impl.LaneI.X7gIC3Bnd
public import KineticRiesz.Impl.LaneE.N6TopOne
public import KineticRiesz.Frozen.Shared.spatialDensity
public import KineticRiesz.Frozen.Shared.Phase
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Order.Interval.Set.ProjIcc

/-!
# X7g IC.3b, integrability of the slab integrand

The integrand `p ↦ ∑ᵢⱼ A(p)ᵢⱼ ∂ⱼΨᵢ(p)` of `rowDivPair (serreField s f T) Ψ` is jointly measurable in `p = (t,x)`
(the stress entries are iterated parametric integrals of a jointly continuous function), bounded uniformly in `t`,
and vanishes outside the compact set `[0,T] × closedBall 0 R`; hence it is integrable.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC3Meas

open MeasureTheory Set Metric KineticRiesz KineticRiesz.Impl.LaneI.X7gIC2 KineticRiesz.Impl.LaneI.X7gIC3
  KineticRiesz.Impl.LaneI.X7gIC3Aux KineticRiesz.Impl.LaneI.X7gIC3Fub KineticRiesz.Impl.LaneI.X7gIC3Stress1
  KineticRiesz.Impl.LaneI.X7gIC3Bnd KineticRiesz.Impl.LaneI.X7gIC3Alg

variable {d : ℕ}

theorem measurable_rho {F : ℝ × Phase d → ℝ} (hF : Continuous F) :
    Measurable fun p : ℝ × Pos d => ∫ v : Pos d, F (p.1, (p.2, v)) := by
  have hG : Continuous fun q : (ℝ × Pos d) × Pos d => F (q.1.1, (q.1.2, q.2)) :=
    hF.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  exact (hG.stronglyMeasurable.integral_prod_right').measurable

theorem measurable_phase_entry {F : ℝ × Phase d → ℝ} (hF : Continuous F) (i j : Fin (d + 1)) :
    Measurable fun p : ℝ × Pos d => phaseMat (fun v => F (p.1, (p.2, v))) i j := by
  have hG : Continuous fun q : (ℝ × Pos d) × Pos d =>
      augVec q.2 i * augVec q.2 j * F (q.1.1, (q.1.2, q.2)) :=
    (((continuous_augVec i).comp continuous_snd).mul ((continuous_augVec j).comp continuous_snd)).mul
      (hF.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  simp only [phaseMat, Matrix.of_apply]
  exact (hG.stronglyMeasurable.integral_prod_right').measurable

theorem measurable_stress_entry (s : ℝ) {F : ℝ × Phase d → ℝ} (hF : Continuous F) (k l : Fin d) :
    Measurable fun p : ℝ × Pos d =>
      serreStress s (spatialDensity (fun w => F (p.1, w))) p.2 k l := by
  have hρ := measurable_rho hF
  have c1 : Continuous fun q : ((ℝ × Pos d) × ℝ) × Pos d => q.1.1.1 :=
    continuous_fst.comp (continuous_fst.comp continuous_fst)
  have c2 : Continuous fun q : ((ℝ × Pos d) × ℝ) × Pos d => q.1.1.2 :=
    continuous_snd.comp (continuous_fst.comp continuous_fst)
  have c3 : Continuous fun q : ((ℝ × Pos d) × ℝ) × Pos d => q.1.2 :=
    continuous_snd.comp continuous_fst
  have c4 : Continuous fun q : ((ℝ × Pos d) × ℝ) × Pos d => q.2 := continuous_snd
  have hK : Measurable fun q : ((ℝ × Pos d) × ℝ) × Pos d =>
      ker s k l q.2 * (spatialDensity (fun w => F (q.1.1.1, w)) (q.1.1.2 + (1 - q.1.2) • q.2) *
        spatialDensity (fun w => F (q.1.1.1, w)) (q.1.1.2 - q.1.2 • q.2)) := by
    refine ((measurable_ker s k l).comp measurable_snd).mul (Measurable.mul ?_ ?_)
    · exact hρ.comp (c1.prodMk (c2.add ((continuous_const.sub c3).smul c4))).measurable
    · exact hρ.comp (c1.prodMk (c2.sub (c3.smul c4))).measurable
  have hG1 : Measurable fun r : (ℝ × Pos d) × ℝ => ∫ y : Pos d,
      ker s k l y * (spatialDensity (fun w => F (r.1.1, w)) (r.1.2 + (1 - r.2) • y) *
        spatialDensity (fun w => F (r.1.1, w)) (r.1.2 - r.2 • y)) :=
    (hK.stronglyMeasurable.integral_prod_right').measurable
  have hG2 : Measurable fun p : ℝ × Pos d => ∫ u in Ioc (0 : ℝ) 1, ∫ y : Pos d,
      ker s k l y * (spatialDensity (fun w => F (p.1, w)) (p.2 + (1 - u) • y) *
        spatialDensity (fun w => F (p.1, w)) (p.2 - u • y)) :=
    (hG1.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable
  exact measurable_const.mul hG2

theorem measurable_pad_entry {α : Type*} [MeasurableSpace α] {S : α → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ k l, Measurable fun a => S a k l) (i j : Fin (d + 1)) :
    Measurable fun a => padSpatial (S a) i j := by
  induction i using Fin.cases with
  | zero =>
    simp only [padSpatial, Matrix.of_apply, Fin.cases_zero]
    exact measurable_const
  | succ k =>
    induction j using Fin.cases with
    | zero =>
      simp only [padSpatial, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero]
      exact measurable_const
    | succ l =>
      simp only [padSpatial, Matrix.of_apply, Fin.cases_succ]
      exact hS k l

theorem measurable_integrand (s : ℝ) {F : ℝ × Phase d → ℝ} (hF : Continuous F)
    {Ψ : ℝ × Pos d → Fin (d + 1) → ℝ} (hΨ : ∀ i, ContDiff ℝ 1 (fun p => Ψ p i)) :
    Measurable fun p : ℝ × Pos d => ∑ i, ∑ j, (phaseMat (fun v => F (p.1, (p.2, v))) +
        padSpatial (serreStress s (spatialDensity (fun w => F (p.1, w))) p.2)) i j *
          fderiv ℝ (fun q => Ψ q i) p (dirST j) := by
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  have hD : Continuous fun p : ℝ × Pos d => fderiv ℝ (fun q => Ψ q i) p (dirST j) :=
    ((hΨ i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine Measurable.mul ?_ hD.measurable
  simp only [Matrix.add_apply]
  exact (measurable_phase_entry hF i j).add
    (measurable_pad_entry (fun k l => measurable_stress_entry s hF k l) i j)

theorem rho_facts {φ : Phase d → ℝ} (hφs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφ0 : ∀ w, 0 ≤ φ w) {R C : ℝ} (hR : ∀ w, φ w ≠ 0 → ‖w‖ ≤ R) (hC : ∀ w, φ w ≤ C) :
    ContDiff ℝ 1 (spatialDensity φ) ∧ HasCompactSupport (spatialDensity φ) := by
  have hφbd : ∀ z, ‖iteratedFDeriv ℝ 0 φ z‖ ≤ C := fun z => by
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (hφ0 z)]
    exact hC z
  obtain ⟨hρ1', hρc, -, -⟩ := KineticRiesz.Impl.LaneE.N6Top.rho_deriv_le 0 hφs hR hφbd
  exact ⟨by simpa using hρ1', hρc⟩

/-- The uniform bound of a matrix entry of `A_{φ(x,·)} + diag(0, S(x))`. -/
noncomputable def Kb (s R C : ℝ) : ℝ :=
  (1 + R) ^ 2 * C * (volume : Measure (Pos d)).real (closedBall 0 R) +
    (1 / 2 : ℝ) * ((C * (volume : Measure (Pos d)).real (closedBall 0 R)) *
      (C * (volume : Measure (Pos d)).real (closedBall 0 R)) * ∫ y, hker (d := d) s R y)

theorem slice_bound {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < d) {φ : Phase d → ℝ}
    (hφs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφ0 : ∀ w, 0 ≤ φ w) {R C : ℝ}
    (hR : ∀ w, φ w ≠ 0 → ‖w‖ ≤ R) (hC : ∀ w, φ w ≤ C) (x : Pos d) (i j : Fin (d + 1)) :
    |(phaseMat (fun v => φ (x, v)) + padSpatial (serreStress s (spatialDensity φ) x)) i j| ≤
      Kb (d := d) s R C := by
  have hsd' : s < d := by linarith
  have hC' : ∀ w, |φ w| ≤ C := fun w => by rw [abs_of_nonneg (hφ0 w)]; exact hC w
  obtain ⟨hρ1, hρc⟩ := rho_facts hφs hφ0 hR hC
  have hρR : ∀ y, spatialDensity φ y ≠ 0 → ‖y‖ ≤ R := fun y hy => by
    by_contra h
    exact hy (rho_support hR (not_le.1 h))
  have hphase := phase_bound (h := fun v => φ (x, v)) (R := R) (C := C)
    (fun v hv => (norm_snd_le (x, v)).trans (hR _ hv)) (fun v => hC' _) i j
  have hS : ∀ k l, |serreStress s (spatialDensity φ) x k l| ≤
      (1 / 2 : ℝ) * ((C * (volume : Measure (Pos d)).real (closedBall 0 R)) *
        (C * (volume : Measure (Pos d)).real (closedBall 0 R)) * ∫ y, hker (d := d) s R y) :=
    fun k l => stress_bound hs0 hsd' hρ1.continuous hρc hρR (fun y => rho_bound hR hC' y) x k l
  have hHk : 0 ≤ ∫ y, hker (d := d) s R y := integral_nonneg fun y => hker_nonneg _ _ _
  have hSb : 0 ≤ (1 / 2 : ℝ) * ((C * (volume : Measure (Pos d)).real (closedBall 0 R)) *
        (C * (volume : Measure (Pos d)).real (closedBall 0 R)) * ∫ y, hker (d := d) s R y) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_self_nonneg _) hHk)
  have hpad : |padSpatial (serreStress s (spatialDensity φ) x) i j| ≤
      (1 / 2 : ℝ) * ((C * (volume : Measure (Pos d)).real (closedBall 0 R)) *
        (C * (volume : Measure (Pos d)).real (closedBall 0 R)) * ∫ y, hker (d := d) s R y) := by
    induction i using Fin.cases with
    | zero =>
      simp only [padSpatial, Matrix.of_apply, Fin.cases_zero, abs_zero]
      exact hSb
    | succ k =>
      induction j using Fin.cases with
      | zero =>
        simp only [padSpatial, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, abs_zero]
        exact hSb
      | succ l =>
        simp only [padSpatial, Matrix.of_apply, Fin.cases_succ]
        exact hS k l
  rw [Matrix.add_apply]
  exact (abs_add_le _ _).trans (add_le_add hphase hpad)

theorem padSpatial_zero :
    padSpatial (0 : Matrix (Fin d) (Fin d) ℝ) = (0 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) := by
  ext i j
  induction i using Fin.cases with
  | zero => simp [padSpatial]
  | succ k =>
    induction j using Fin.cases with
    | zero => simp [padSpatial]
    | succ l => simp [padSpatial]

theorem slice_zero {s : ℝ} {φ : Phase d → ℝ} {R : ℝ} (hR : ∀ w, φ w ≠ 0 → ‖w‖ ≤ R)
    {x : Pos d} (hx : R < ‖x‖) (i j : Fin (d + 1)) :
    (phaseMat (fun v => φ (x, v)) + padSpatial (serreStress s (spatialDensity φ) x)) i j = 0 := by
  have hρR : ∀ y, spatialDensity φ y ≠ 0 → ‖y‖ ≤ R := fun y hy => by
    by_contra h
    exact hy (rho_support hR (not_le.1 h))
  rw [phase_zero hR hx, stress_support hρR hx, padSpatial_zero]
  simp

theorem Kb_nonneg {s R C : ℝ} (hC : 0 ≤ C) : 0 ≤ Kb (d := d) s R C := by
  unfold Kb
  have hV : 0 ≤ (volume : Measure (Pos d)).real (closedBall 0 R) := measureReal_nonneg
  have hHk : 0 ≤ ∫ y, hker (d := d) s R y := integral_nonneg fun y => hker_nonneg _ _ _
  exact add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hC) hV)
    (mul_nonneg (by norm_num) (mul_nonneg (mul_self_nonneg _) hHk))

theorem slab_integrable {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < d) {b T : ℝ} (hb : 0 < b)
    (hTb : T ≤ b) {f : ℝ → Phase d → ℝ}
    (hfc : Continuous fun p : ℝ × Phase d => f (projIcc 0 b hb.le p.1 : ℝ) p.2)
    (hfs : ∀ u ∈ Icc (0 : ℝ) b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f u))
    (hf0 : ∀ u ∈ Icc (0 : ℝ) b, ∀ w, 0 ≤ f u w) {R C : ℝ}
    (hR : ∀ u ∈ Icc (0 : ℝ) b, ∀ w, f u w ≠ 0 → ‖w‖ ≤ R)
    (hC : ∀ u ∈ Icc (0 : ℝ) b, ∀ w, f u w ≤ C)
    {Ψ : ℝ × Pos d → Fin (d + 1) → ℝ} (hΨ : ∀ i, ContDiff ℝ 1 (fun p => Ψ p i))
    (hΨc : ∀ i, HasCompactSupport (fun p => Ψ p i)) :
    Integrable (fun p : ℝ × Pos d => ∑ i, ∑ j, serreField s f T p i j *
      fderiv ℝ (fun q => Ψ q i) p (dirST j)) := by
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) b := ⟨le_rfl, hb.le⟩
  have hC0 : 0 ≤ C := (hf0 0 h00 0).trans (hC 0 h00 0)
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ × Phase d → ℝ, ∀ p, F p = f (projIcc 0 b hb.le p.1 : ℝ) p.2 :=
    ⟨_, fun _ => rfl⟩
  have hFc : Continuous F := by
    have : F = fun p : ℝ × Phase d => f (projIcc 0 b hb.le p.1 : ℝ) p.2 := funext hFdef
    rw [this]
    exact hfc
  have hFeq : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, F (t, w) = f t w := fun t ht w => by
    rw [hFdef, projIcc_of_mem _ ht]
  -- bounds on the matrix-derivative products
  have hDb : ∀ i j : Fin (d + 1), ∃ B : ℝ, ∀ p : ℝ × Pos d,
      |fderiv ℝ (fun q => Ψ q i) p (dirST j)| ≤ B := fun i j => by
    have hc : Continuous fun p : ℝ × Pos d => fderiv ℝ (fun q => Ψ q i) p (dirST j) :=
      ((hΨ i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcs : HasCompactSupport fun p : ℝ × Pos d => fderiv ℝ (fun q => Ψ q i) p (dirST j) :=
      ((hΨc i).fderiv ℝ).comp_left (g := fun L : ℝ × Pos d →L[ℝ] ℝ => L (dirST j)) (by simp)
    obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support hcs
    exact ⟨B, fun p => by simpa [Real.norm_eq_abs] using hB p⟩
  choose Db hDb using hDb
  have hDb0 : ∀ i j, 0 ≤ Db i j := fun i j => (abs_nonneg _).trans (hDb i j 0)
  set Cg : ℝ := Kb (d := d) s R C * ∑ i, ∑ j, Db i j with hCg
  have hCg0 : 0 ≤ Cg :=
    mul_nonneg (Kb_nonneg hC0) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hDb0 i j)
  -- the measurable model of the integrand
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ × Pos d → ℝ, ∀ p, g p =
      if p.1 ∈ Ioo 0 T then ∑ i, ∑ j, (phaseMat (fun v => F (p.1, (p.2, v))) +
        padSpatial (serreStress s (spatialDensity (fun w => F (p.1, w))) p.2)) i j *
          fderiv ℝ (fun q => Ψ q i) p (dirST j) else 0 := ⟨_, fun _ => rfl⟩
  have hgm : Measurable g := by
    have : g = fun p : ℝ × Pos d => if p.1 ∈ Ioo 0 T then ∑ i, ∑ j, (phaseMat (fun v =>
        F (p.1, (p.2, v))) + padSpatial (serreStress s (spatialDensity (fun w => F (p.1, w))) p.2))
          i j * fderiv ℝ (fun q => Ψ q i) p (dirST j) else 0 := funext hgdef
    rw [this]
    exact Measurable.ite (measurable_fst measurableSet_Ioo) (measurable_integrand s hFc hΨ)
      measurable_const
  have hgeq : (fun p : ℝ × Pos d => ∑ i, ∑ j, serreField s f T p i j *
      fderiv ℝ (fun q => Ψ q i) p (dirST j)) = g := by
    funext p
    rw [hgdef]
    by_cases hp : p.1 ∈ Ioo (0 : ℝ) T
    · have ht : p.1 ∈ Icc (0 : ℝ) b := ⟨hp.1.le, hp.2.le.trans hTb⟩
      have e1 : (fun w => F (p.1, w)) = f p.1 := funext fun w => hFeq p.1 ht w
      have e2 : (fun v => F (p.1, (p.2, v))) = fun v => f p.1 (p.2, v) :=
        funext fun v => hFeq p.1 ht _
      rw [if_pos hp, e1, e2]
      simp only [serreField, if_pos hp]
    · rw [if_neg hp]
      simp [serreField, hp]
  rw [hgeq]
  -- domination by the indicator of a compact set
  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ closedBall (0 : Pos d) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hind : Integrable ((Icc (0 : ℝ) T ×ˢ closedBall (0 : Pos d) R).indicator fun _ => Cg) :=
    (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_closedBall)).2
      (continuous_const.continuousOn.integrableOn_compact hK)
  refine hind.mono' hgm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  rw [hgdef]
  by_cases hp : p.1 ∈ Ioo (0 : ℝ) T
  · rw [if_pos hp]
    have ht : p.1 ∈ Icc (0 : ℝ) b := ⟨hp.1.le, hp.2.le.trans hTb⟩
    have hφe : ∀ w, F (p.1, w) = f p.1 w := fun w => hFeq p.1 ht w
    have e1 : (fun w => F (p.1, w)) = f p.1 := funext hφe
    have e2 : (fun v => F (p.1, (p.2, v))) = fun v => f p.1 (p.2, v) := funext fun v => hφe _
    rw [e1, e2]
    by_cases hx : R < ‖p.2‖
    · have h0 : ∀ i j, (phaseMat (fun v => f p.1 (p.2, v)) +
          padSpatial (serreStress s (spatialDensity (f p.1)) p.2)) i j = 0 := fun i j =>
        slice_zero (hR p.1 ht) hx i j
      simp only [h0, zero_mul, Finset.sum_const_zero, norm_zero]
      exact indicator_nonneg (fun _ _ => hCg0) p
    · have hpK : p ∈ Icc (0 : ℝ) T ×ˢ closedBall (0 : Pos d) R :=
        ⟨⟨hp.1.le, hp.2.le⟩, by rw [mem_closedBall_zero_iff]; exact not_lt.1 hx⟩
      rw [indicator_of_mem hpK, Real.norm_eq_abs]
      calc |∑ i, ∑ j, (phaseMat (fun v => f p.1 (p.2, v)) +
            padSpatial (serreStress s (spatialDensity (f p.1)) p.2)) i j *
              fderiv ℝ (fun q => Ψ q i) p (dirST j)|
          ≤ ∑ i, ∑ j, Kb (d := d) s R C * Db i j := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (slice_bound hs0 hsd (hfs p.1 ht) (hf0 p.1 ht) (hR p.1 ht)
              (hC p.1 ht) p.2 i j) (hDb i j p) (abs_nonneg _) (Kb_nonneg hC0)
        _ = Cg := by
            rw [hCg, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  · rw [if_neg hp, norm_zero]
    exact indicator_nonneg (fun _ _ => hCg0) p

end KineticRiesz.Impl.LaneI.X7gIC3Meas
