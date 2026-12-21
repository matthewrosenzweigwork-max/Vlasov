module
public import KineticRiesz.Pro.MainCTransport
public import KineticRiesz.Pro.MainCUstatL1

/-! Lift a projected pair kernel to the ordered U-statistic. This
retains the exact full Newton vector and the prescribed pair normalization. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneB.LemStats
variable {N : ℕ}

noncomputable def pairStatistic (U : ℝ × Phase d × Phase d → ℝ) (p : ℝ × Config d N) : ℝ :=
  ustat (fun x y => U (p.1,x,y)) p.2

noncomputable def takePair (d : ℕ) (q : Fin N × Fin N) :
    (ℝ × Config d N) →L[ℝ] (ℝ × Phase d × Phase d) :=
  let eval := fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase d) i).comp
    (ContinuousLinearMap.snd ℝ ℝ (Config d N))
  (ContinuousLinearMap.fst ℝ ℝ (Config d N)).prod ((eval q.1).prod (eval q.2))

theorem pairStatistic_lip (hU : LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) U) (N : ℕ) :
    LocallyLipschitzOn (Icc (0:ℝ) T ×ˢ univ) (pairStatistic (N := N) U) := by
  let S := Icc (0:ℝ) T ×ˢ (univ : Set (Config d N))
  let J := Icc (0:ℝ) T ×ˢ (univ : Set (Phase d × Phase d))
  let eval := fun (q : Fin N × Fin N) (p : S) => (⟨takePair d q p.val, p.2.1, mem_univ _⟩ : J)
  have h1 (q) : LocallyLipschitz (eval q) := by
    have hh := (takePair d q).lipschitz
    exact (show LipschitzWith ‖takePair d q‖₊ (eval q) from fun x y => hh x.val y.val).locallyLipschitz
  have h2 (s : Finset (Fin N × Fin N)) :
      LocallyLipschitz (fun p : S => ∑ q ∈ s, U (eval q p)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact LocallyLipschitz.const _
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hm : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
      exact hm.locallyLipschitz.comp ((hU.restrict.comp (h1 a)).prodMk ih)
  have hm : ContDiff ℝ 1 (fun u : ℝ => ((N:ℝ)-1)⁻¹ * u) := by fun_prop
  exact locallyLipschitzOn_iff_restrict.mpr
    (hm.locallyLipschitz.comp (h2 (Finset.univ.filter fun p => p.1 ≠ p.2)))

noncomputable def pairForceError (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ)
    (U : ℝ × Phase d × Phase d → ℝ) (t : ℝ) (Z : Config d N) : ℝ :=
  ((N:ℝ)-1)⁻¹ * ∑ q ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2),
    fderiv ℝ U (t,Z q.1,Z q.2) (0,(newtonField K Z - meanField K (f t) Z) q.1,
      (newtonField K Z - meanField K (f t) Z) q.2)

theorem pairStatistic_material (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ) {t : ℝ}
    (Z : Config d N) {R : Phase d → Phase d → ℝ}
    (h : ∀ i j : Fin N, i ≠ j → DifferentiableAt ℝ U (t,Z i,Z j) ∧
      pairM K f U t (Z i,Z j) = R (Z i) (Z j)) :
    material K (pairStatistic U) t Z = ustat R Z + pairForceError K f U t Z := by
  let S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2)
  have hd (q : Fin N × Fin N) (hq : q ∈ S) :
      HasFDerivAt (fun p => U (takePair d q p))
        ((fderiv ℝ U (t,Z q.1,Z q.2)).comp (takePair d q)) (t,Z) :=
    (h q.1 q.2 (Finset.mem_filter.mp hq).2).1.hasFDerivAt.comp (t,Z) (takePair d q).hasFDerivAt
  have hD := (HasFDerivAt.fun_sum hd).const_smul (((N:ℝ)-1)⁻¹)
  unfold material
  rw [show fderiv ℝ (pairStatistic U) (t,Z) = _ from hD.fderiv]
  simp only [smul_apply, smul_eq_mul, sum_apply,
    ContinuousLinearMap.comp_apply, ustat, pairForceError, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg (((N:ℝ)-1)⁻¹ * ·) (Finset.sum_congr rfl fun q hq => ?_)
  rw [← (h q.1 q.2 (Finset.mem_filter.mp hq).2).2, pairM, ← map_add]
  congr 1
  change ((1:ℝ),newtonField K Z q.1,newtonField K Z q.2) = _
  ext1
  · simp
  · ext1
    · change newtonField K Z q.1 = meanField K (f t) Z q.1 + (newtonField K Z - meanField K (f t) Z) q.1
      rw [Pi.sub_apply,add_sub_cancel]
    · change newtonField K Z q.2 = meanField K (f t) Z q.2 + (newtonField K Z - meanField K (f t) Z) q.2
      rw [Pi.sub_apply,add_sub_cancel]

#print axioms pairStatistic_lip
#print axioms pairStatistic_material
end KineticRiesz.Pro.MainC
