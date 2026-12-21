module
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillPattern
public import KineticRiesz.Impl.LaneG.FailEntLabelCount
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal
variable {d N n : ℕ}

theorem pair_separation_any_group {r : ℝ} {Z : Config d (2*n)}
    (h : ∀ i : Fin n, r ≤
      |lastCoord (Z (finProdFinEquiv (0,i))).1 - lastCoord (Z (finProdFinEquiv (1,i))).1|)
    {i j : Fin (2*n)} (hij : i ≠ j) (hg : grpIdx (m := 2) i = grpIdx (m := 2) j) :
    r ≤ |lastCoord (Z i).1 - lastCoord (Z j).1| := by
  let e : Fin 2 × Fin n ≃ Fin (2*n) := finProdFinEquiv
  let I := (e.symm i).1
  let J := (e.symm j).1
  let u := (e.symm i).2
  have hi : e (I,u) = i := e.apply_symm_apply i
  have hj : e (J,u) = j := by rw [show u = (e.symm j).2 from hg]; exact e.apply_symm_apply j
  have hIJ : I ≠ J := by intro he; apply hij; rw [← hi,← hj,he]
  have hI : (I : ℕ) = 0 ∨ (I : ℕ) = 1 := by have := I.isLt; omega
  rcases hI with hI | hI
  · have h0 : I = 0 := Fin.ext hI
    have h1 : J = 1 := by
      apply Fin.ext
      have hJ0 : J ≠ 0 := by simpa [h0,ne_comm] using hIJ
      have hJv : (J : ℕ) ≠ 0 := fun e => hJ0 (Fin.ext e)
      have := J.isLt
      omega
    rw [← hi,← hj,h0,h1]
    exact h u
  · have h1 : I = 1 := Fin.ext hI
    have h0 : J = 0 := by
      apply Fin.ext
      have hJ1 : J ≠ 1 := by simpa [h1,ne_comm] using hIJ
      have hJv : (J : ℕ) ≠ 1 := fun e => hJ1 (Fin.ext e)
      have := J.isLt
      omega
    rw [← hi,← hj,h1,h0,abs_sub_comm]
    exact h u

/-- The same partner submeasure used in the good/bad label split has a
vanishing potential bound from the retained axial variables. This lemma
keeps its exact finite sampling weight; the asymptotic step is separate. -/
theorem bad_part_filled_lintegral {f : Phase d → ℝ} (hf : IsProbDensity f) (hd : 0 < d)
    (Q : Measure (Config d N)) [IsProbabilityMeasure Q] (hQ : Q ≪ prodLaw f N)
    (I : Finset (Fin d)) (u : ℝ) {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hk : 2 ≤ N) (B : Finset (Equiv.Perm (Fin N)))
    (hSep : ∀ᵐ Z ∂Q, ∀ σ ∈ B,
      r ≤ |lastCoord (Z (σ (Fin.castLE hk 0))).1 - lastCoord (Z (σ (Fin.castLE hk 1))).1|) :
    let H := fillLaw (prodLaw f N) (fun Z i => roundX I u (Z i)) Q
    (∫⁻ Z : Config d 2, ENNReal.ofReal (rieszPotential s ((Z 0).1-(Z 1).1))
      ∂(labelPart hk H B)) ≤
      permWeight N * ↑B.card * ENNReal.ofReal (r^(-s)/s) := by
  intro H
  have := LaneE.prodLaw_isProbabilityMeasure hf N
  let T : Config d N → Config d N := fun Z i => roundX I u (Z i)
  have hT : Measurable T := Measurable.of_eval fun i =>
    (measurable_roundX I u).comp (measurable_pi_apply i)
  have hAc := hQ.map hT
  have : IsProbabilityMeasure H := isProbabilityMeasure_fillLaw hT hAc
  let v : Config d 2 → ℝ≥0∞ := fun Z => ENNReal.ofReal (rieszPotential s ((Z 0).1-(Z 1).1))
  have hv : Measurable v := ENNReal.measurable_ofReal.comp
    ((Impl.LaneF.restore_measurable_rieszPotential s).comp
      ((measurable_pi_apply (0 : Fin 2)).fst.sub (measurable_pi_apply (1 : Fin 2)).fst))
  let R : Config d N → (Fin N → ℝ) := fun Z i => lastCoord (Z i).1
  have hR : Measurable R := Measurable.of_eval fun i =>
    measurable_lastCoord.comp (measurable_pi_apply i).fst
  have hm : H.map R = Q.map R := map_axial_eq_fill
    (measurable_roundX I u) (lastCoord_roundX I u) hAc
  let M := ENNReal.ofReal (r^(-s)/s)
  have hB (σ : Equiv.Perm (Fin N)) (hσ : σ ∈ B) :
      (∫⁻ Z, v Z ∂(H.map (fun Z i => Z (σ (Fin.castLE hk i))))) ≤ M := by
    let k₀ := σ (Fin.castLE hk 0)
    let k₁ := σ (Fin.castLE hk 1)
    let A : Set (Fin N → ℝ) := {z | r ≤ |z k₀-z k₁|}
    have hA : MeasurableSet A := measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((measurable_pi_apply k₀).sub (measurable_pi_apply k₁)))
    have hQr : ∀ᵐ Z ∂(Q.map R), Z ∈ A :=
      (ae_map_iff hR.aemeasurable hA).2 (hSep.mono fun Z hZ => hZ σ hσ)
    have hHr : ∀ᵐ Z ∂H, R Z ∈ A := by
      apply ae_of_ae_map hR.aemeasurable
      rw [hm]
      exact hQr
    have hMap : Measurable (fun (Z : Config d N) (i : Fin 2) => Z (σ (Fin.castLE hk i))) :=
      Measurable.of_eval fun i => measurable_pi_apply _
    rw [lintegral_map hv hMap]
    exact (lintegral_mono_ae (hHr.mono fun Z hZ => ENNReal.ofReal_le_ofReal
      (partner_potential_le_axial hd hs hr hZ))).trans_eq (by rw [lintegral_const,measure_univ,mul_one])
  change (∫⁻ Z, v Z ∂(labelPart hk H B)) ≤ permWeight N * ↑B.card * M
  rw [labelPart,lintegral_smul_measure,lintegral_finsetSum_measure,smul_eq_mul,mul_assoc]
  gcongr
  calc
    _ ≤ ∑ _σ ∈ B, M := Finset.sum_le_sum hB
    _ = _ := by simp [nsmul_eq_mul]

end KineticRiesz.Impl.LaneH.GibbsUltra
