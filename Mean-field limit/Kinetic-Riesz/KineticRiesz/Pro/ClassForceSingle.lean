module
public import KineticRiesz.Pro.ClassMoment
public import KineticRiesz.Pro.ClassAct
public import KineticRiesz.Pro.ClassTripleRest

/-! A single full angular force has conditional exponent 8/5. Extract the
one-variable estimate by applying TC-14 to an auxiliary singleton product. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class.Triple
open KineticRiesz.Impl.LaneB.LemStats
variable {E : Type*} [MeasurableSpace E] {N : ℕ}
variable {μ ν ρ : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
variable {F : E → E → E → ℝ} {p : ℝ}

open KineticRiesz.LaneF KineticRiesz.Impl.LaneA.ThClass
variable {d q : ℕ} {hq : 2 * q ≤ d} {s : ℝ}

lemma single_force (hs0 : 0 ≤ s) (hq : 2 * q ≤ d)
    (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (K : Set (Pos d)) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) (R M W : ℝ) (hM : 0 ≤ M) :
    ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ (n N : ℕ) (side : Fin n → Fin q → ℕ) (f₀ : Phase d → ℝ)
      (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (t : ℝ) (j : Fin n) (z : Phase d),
      Measurable (compDens f₀ Ψ j t) → IsProbabilityMeasure (densMeas (compDens f₀ Ψ j t)) →
      (∀ y, compDens f₀ Ψ j t y ≤ M) → (∀ y, compDens f₀ Ψ j t y ≠ 0 → ‖y.2‖ ≤ R) →
      (∀ y, compDens f₀ Ψ j t y ≠ 0 → y.1 ∈ K ∧ ∀ l, δ ≤ planeRadius q hq l y.1) →
      (n : ℝ) * gridWeight N side j ≤ W → z.1 ∈ K → (∀ l, δ ≤ planeRadius q hq l z.1) →
      ∫⁻ y, ‖centeredKernel f₀ N side Ψ (angAvgForce s q hq) j t z y‖ₑ ^ ((8:ℝ)/5)
          ∂densMeas (compDens f₀ Ψ j t) ≤ ENNReal.ofReal Cst := by
  have hdim : (2:ℝ) ≤ ((d - q : ℕ) : ℝ) := by exact_mod_cast hp
  obtain ⟨C,hC,h⟩ := cond_moment_le d q s hs0 hq hp K hK δ hδ R M W (8/5) hM
    (by norm_num) (by norm_num) (by linarith)
  refine ⟨C,hC,?_⟩
  intro n N side f₀ Ψ t j z hf hprob hfM hfR hfK hw hzK hzδ
  let w := (n : ℝ) * gridWeight N side j
  let f := compDens f₀ Ψ j t
  let m := densMeas f
  have hw' : ‖w‖ ≤ W := by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ w by unfold w gridWeight; positivity)]
    exact hw
  have hb := h 1 (fun _ => f) (fun _ => w) {0} z (fun _ => hf) (fun _ => hprob)
    (fun _ => hfM) (fun _ => hfR) (fun _ => hfK) (fun _ => hw') hzK hzδ
  simp only [Nat.cast_one,inv_one,one_smul,Finset.sum_singleton,ENNReal.one_rpow,one_mul] at hb
  let g := centeredKernel f₀ N side Ψ (angAvgForce s q hq) j t z
  have hg : Measurable g :=
    (((measurable_angAvgForce_right s q hq z.1).comp measurable_fst).sub measurable_const).const_smul w
  have : IsProbabilityMeasure m := hprob
  have he := (measurePreserving_eval (fun _ : Fin 1 => m) 0).lintegral_comp
    (hg.enorm.pow_const ((8:ℝ)/5))
  exact he.symm.trans_le hb

lemma center_aux {J : Phase d → Phase d → Pos d} (hm : Measurable (Function.uncurry J))
    (m : Measure (Phase d)) [IsProbabilityMeasure m] (w : ℝ) :
    let G := fun x y => w • (J x y - ∫ z, J x z ∂m)
    Measurable (Function.uncurry G) ∧ ∀ x, Integrable (J x) m →
        Integrable (G x) m ∧ ∫ y, G x y ∂m = 0 := by
  have hi : Measurable (fun x => ∫ y, J x y ∂m) := hm.stronglyMeasurable.integral_prod_right'.measurable
  constructor
  · exact (hm.sub (hi.comp measurable_fst)).const_smul w
  · intro x hx
    refine ⟨(hx.sub (integrable_const _)).smul w, ?_⟩
    change ∫ y, w • (J x y - ∫ z, J x z ∂m) ∂m = 0
    rw [integral_smul,integral_sub hx (integrable_const _),integral_const,probReal_univ,one_smul,sub_self,smul_zero]


theorem centered_data {n : ℕ} (f₀ : Phase d → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (t : ℝ) (j : Fin n) (J : Pos d → Pos d → Pos d)
    (hm : Measurable (fun p : Pos d × Pos d => J p.1 p.2))
    [IsProbabilityMeasure (densMeas (compDens f₀ Ψ j t))] :
    Measurable (Function.uncurry (centeredKernel f₀ N side Ψ J j t)) ∧
      ∀ x : Phase d, Integrable (fun y : Phase d => J x.1 y.1) (densMeas (compDens f₀ Ψ j t)) →
        Integrable (centeredKernel f₀ N side Ψ J j t x) (densMeas (compDens f₀ Ψ j t)) ∧
        ∫ y, centeredKernel f₀ N side Ψ J j t x y ∂densMeas (compDens f₀ Ψ j t) = 0 := by
  have h : Measurable (fun p : Phase d × Phase d => (p.1.1,p.2.1)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  exact center_aux (J := fun x y : Phase d => J x.1 y.1) (hm.comp h)
    (densMeas (compDens f₀ Ψ j t)) ((n : ℝ) * gridWeight N side j)

#print axioms single_force
#print axioms centered_data
end KineticRiesz.Pro.Class.Triple
