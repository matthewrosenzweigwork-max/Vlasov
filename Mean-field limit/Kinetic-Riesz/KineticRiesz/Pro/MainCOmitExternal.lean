module
public import KineticRiesz.Pro.MainCOmitSplit
public import KineticRiesz.Pro.MainCOmitMoment
public import KineticRiesz.Pro.MainCOmitBad
public import KineticRiesz.Pro.MainCOmitBadPow
public import KineticRiesz.Pro.MainCOmitBound
public import KineticRiesz.Impl.LaneC.LemFieldderVelJacU
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents KineticRiesz.Impl.LaneC.ShiftsAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ H α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

noncomputable def outsiders (i j : Fin N) :=
  Finset.univ.filter fun k => k ≠ i ∧ k ≠ j

noncomputable def outerField (i j : Fin N) (L : Phase d → Phase d → Pos d)
    (x : Phase d) (Z : Config d N) : Pos d :=
  ∑ k ∈ outsiders i j, L x (Z k)

theorem outerField_meta (i j : Fin N) {L : Phase d → Phase d → Pos d}
    (hL : Measurable (Function.uncurry L)) :
    Measurable (Function.uncurry (outerField i j L)) ∧
    (∀ x Z y, outerField i j L x (Function.update Z i y) = outerField i j L x Z) ∧
    (∀ x Z y, outerField i j L x (Function.update Z j y) = outerField i j L x Z) := by
  refine ⟨?_,?_,?_⟩
  · change Measurable (fun p : Phase d × Config d N => ∑ k ∈ outsiders i j, L p.1 (p.2 k))
    refine Finset.measurable_sum _ (fun k _ => ?_)
    exact hL.comp (show Measurable (fun p : Phase d × Config d N => (p.1,p.2 k)) by fun_prop)
  · intro x Z y
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Function.update_of_ne (Finset.mem_filter.mp hk).2.1]
  · intro x Z y
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Function.update_of_ne (Finset.mem_filter.mp hk).2.2]

theorem outerField_cost (i j : Fin N) {L : Phase d → Phase d → Pos d}
    (hL : Measurable (Function.uncurry L)) (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ∫⁻ y, ‖L x y‖ₑ ∂μ ≤ ENNReal.ofReal C) (x : Phase d) :
    ∫⁻ Z, ‖outerField i j L x Z‖ₑ ∂Measure.pi (fun _ => μ) ≤ ENNReal.ofReal (N*C) := by
  have hm : Measurable (fun y => ‖L x y‖ₑ) :=
    (hL.comp (show Measurable (fun y : Phase d => (x,y)) by fun_prop)).enorm
  let P := Measure.pi (fun _ : Fin N => μ)
  let G := fun k (Z : Config d N) => ‖L x (Z k)‖ₑ
  have hG (k : Fin N) : Measurable (G k) := hm.comp (measurable_pi_apply k)
  have h₁ (k : Fin N) : (∫⁻ Z, G k Z ∂P) ≤ ENNReal.ofReal C :=
    (lintegral_pi_single μ k hm).trans_le (h x)
  calc
    _ ≤ ∫⁻ Z, ∑ k ∈ outsiders i j, G k Z ∂P := by
      refine lintegral_mono fun Z => ?_
      exact enorm_sum_le (outsiders i j) (fun k => L x (Z k))
    _ = ∑ k ∈ outsiders i j, ∫⁻ Z, G k Z ∂P := lintegral_finsetSum _ (fun k _ => hG k)
    _ ≤ ∑ _ ∈ outsiders i j, ENNReal.ofReal C := Finset.sum_le_sum (fun k _ => h₁ k)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg N),ENNReal.ofReal_natCast]
      have hx : (outsiders i j).card ≤ N := by simpa using Finset.card_le_univ (outsiders i j)
      exact mul_le_mul_left (Nat.cast_le.mpr hx) _

theorem field_split (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {i j : Fin N} (hij : i ≠ j) (Z : Config d N) :
    let L := fun x y : Phase d => K (x.1-y.1) - vlasovForce K (f t) x.1
    let F := Lsharp K χ r₀ M N δ H α (f t)
    (DeltaK K (f t) Z i = ((N:ℝ)-1)⁻¹ • (L (Z i) (Z j) + outerField i j L (Z i) Z)) ∧
    (DeltaK K (f t) Z i - Bfield K χ r₀ M δ H α f Zf Finset.univ Z i j t t =
      ((N:ℝ)-1)⁻¹ • (L (Z i) (Z j) + outerField i j (fun x y => L x y - F x y) (Z i) Z)) := by
  intro L F
  let S := Finset.univ.filter fun k => k ≠ i
  have he : outsiders i j = S.erase j := by ext; simp [outsiders,S,and_comm]
  have h0 : DeltaK K (f t) Z i = ((N:ℝ)-1)⁻¹ • (L (Z i) (Z j) + outerField i j L (Z i) Z) := by
    rw [outerField,he,Finset.add_sum_erase S (fun k => L (Z i) (Z k)) (by simp [S,hij.symm])]
    rfl
  refine ⟨h0,?_⟩
  simp only [h0,Bfield,flowAt_self hZ,outerField,Finset.sum_sub_distrib,←smul_sub,←add_sub_assoc]
  rfl

#print axioms outerField_cost
#print axioms field_split
end KineticRiesz.Pro.MainC
