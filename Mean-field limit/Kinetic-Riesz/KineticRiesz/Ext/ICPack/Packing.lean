module
public import KineticRiesz.Ext.ICMatrix.Basic
public import KineticRiesz.Ext.ICPack.Positive
public import KineticRiesz.Ext.ICPack.Mass

/-! Finite disjoint packing by ellipsoids adapted to a continuous
positive semidefinite field. Ellipsoid shapes are frozen on open
patches. The dimensional constant is independent of eccentricity. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped ENNReal NNReal Function Topology
open Filter MeasureTheory Set Metric
namespace KineticRiesz.Pro.IC
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

theorem ic_packing
    (hfactor : ∀ A : Mat, A.PosSemidef → A.det ≠ 0 → ∃ T : X ≃L[ℝ] X, A = icGram T)
    (A : X → Mat) (hc : Continuous A) (hp : ∀ y, (A y).PosSemidef)
    {s a : ℝ} (hs : 0 < s) (ha : 0 < a)
    (h : ENNReal.ofReal a < ∫⁻ x, ENNReal.ofReal ((A x).det ^ s)) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
      (x : ι → X) (r : ι → ℝ) (T : ι → X ≃L[ℝ] X),
      let E := fun i => (fun z => x i + r i • T i z) '' ball (0 : X) 1
      (∀ i, 0 < r i) ∧ (∀ i, 0 < (icGram (T i)).det) ∧
      (∀ i, ∀ y ∈ E i, (A y - (1 / 2 : ℝ) • icGram (T i)).PosSemidef) ∧
      Pairwise (Disjoint on E) ∧
      a < 2 * ∑ i, volume.real (E i) * (icGram (T i)).det ^ s := by
  let f := fun y => (A y).det ^ s
  have hf : Continuous f :=
    hc.matrix_det.rpow_const (fun _ => Or.inr hs.le)
  let Q := fun (T : X ≃L[ℝ] X) (y : X) => 0 < (icGram T).det ∧
    (A y - (1/2 : ℝ) • icGram T).PosSemidef ∧ f y ≤ 2 * (icGram T).det ^ s
  have hQ (x : X) (hx : 0 < f x) : ∃ T, ∀ᶠ y in 𝓝 x, Q T y := by
    have hd : (A x).det ≠ 0 := by
      intro h0
      simp only [f,h0,Real.zero_rpow hs.ne',lt_self_iff_false] at hx
    have hd' := lt_of_le_of_ne (hp x).det_nonneg (Ne.symm hd)
    obtain ⟨T,hT⟩ := hfactor _ (hp x) hd
    obtain ⟨U,hU,hxU,hD⟩ := icPSD_near A hc hp x hd'
    refine ⟨T,?_⟩
    have hv : ∀ᶠ y in 𝓝 x, f y < 2 * f x :=
      hf.continuousAt.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hU.mem_nhds hxU,hv] with y hy hfy
    unfold Q
    rw [← hT]
    exact ⟨hd',hD y hy,hfy.le⟩
  obtain ⟨ι,hι,hι',x,r,T,hr,hvalid,hdj,hmass⟩ := ic_mass_finite f hf.measurable Q hQ ha h
  refine ⟨ι,hι,hι',x,r,T,?_⟩
  intro E
  let B := fun i => icEllClosed (x i) (r i) (T i)
  have hsub (i : ι) : E i ⊆ B i := image_mono ball_subset_closedBall
  have hpos (i : ι) : 0 < (icGram (T i)).det :=
    (hvalid i _ ⟨0,mem_closedBall_self zero_le_one,rfl⟩).1
  refine ⟨hr,hpos,fun i y hy => (hvalid i y (hsub i hy)).2.1,?_,?_⟩
  · exact fun i j hij => Disjoint.mono (hsub i) (hsub j) (hdj hij)
  · have hnon (i : ι) : 0 ≤ volume.real (E i) * (icGram (T i)).det ^ s :=
      mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hpos i).le s)
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha.le).mp ?_
    refine hmass.trans_le ?_
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (by norm_num) (hnon i))]
    refine Finset.sum_le_sum fun i _ => ?_
    change volume.withDensity (fun y => ENNReal.ofReal (f y)) (B i) ≤ _
    have hB : IsCompact (B i) := icEllClosed_compact _ _ _
    rw [withDensity_apply _ hB.measurableSet]
    refine le_trans (b := ∫⁻ _ in B i, ENNReal.ofReal (2 * (icGram (T i)).det ^ s)) ?_ ?_
    · exact lintegral_mono_ae ((ae_restrict_mem hB.measurableSet).mono
        (fun y hy => ENNReal.ofReal_le_ofReal (hvalid i y hy).2.2))
    · rw [setLIntegral_const, show 2 * (volume.real (E i) * (icGram (T i)).det ^ s) =
          (2 * (icGram (T i)).det ^ s) * volume.real (E i) by ring,
        ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.rpow_nonneg (hpos i).le s))]
      have hv : volume (B i) = volume (E i) := icEllClosed_volume _ _ _
      rw [measureReal_def, ← hv, ENNReal.ofReal_toReal hB.measure_lt_top.ne]

#print axioms ic_packing
end KineticRiesz.Pro.IC
