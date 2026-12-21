module
public import KineticRiesz.Pro.ClassOrder
public import KineticRiesz.Pro.ClassTripleBase
public import KineticRiesz.Pro.ClassOmitDyad
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
variable {d n q N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}

open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.ThClass
variable {T Tst s c₀ b r L : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {Q : ℝ → Config d n → ℝ}

open KineticRiesz.Impl.LaneP.LemEst KineticRiesz.Impl.LaneA
variable {φ φf χ : ℝ → ℝ} {bst t H : ℝ}

theorem ordered_le {B : ℝ} (hB : 0 ≤ B) (f : Fin n → Fin n → ℝ)
    (hf : ∀ i j, i ≠ j → f i j ≤ B) : ordered f ≤ n * B := by
  rw [ordered]
  rcases Nat.eq_zero_or_pos n with hn|hn
  · subst n; simp
  have hn' : 0 < (n:ℝ) := by positivity
  rw [inv_mul_le_iff₀ hn']
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, B := by
      refine Finset.sum_le_sum fun i _ => le_trans
        (Finset.sum_le_sum (g := fun _ => B) (fun j hj => hf i j (Finset.mem_erase.mp hj).1.symm)) ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => hB)
    _ = _ := by simp

theorem ordered_lintegral {E : Type*} [MeasurableSpace E] (μ : Fin n → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)] {B : ℝ} (hB : 0 ≤ B)
    (F : Fin n → Fin n → E → E → ℝ)
    (hm : ∀ i j, Measurable (Function.uncurry (F i j)))
    (hF : ∀ i j x y, 0 ≤ F i j x y)
    (hb : ∀ i j, i ≠ j → ∀ᵐ x ∂μ i, ∫⁻ y, ENNReal.ofReal (F i j x y) ∂μ j ≤ ENNReal.ofReal B) :
    let G := fun z : Fin n → E => ordered (fun i j => F i j (z i) (z j))
    Measurable G ∧ (∀ z, 0 ≤ G z) ∧
      (∫⁻ z, ENNReal.ofReal (G z) ∂Measure.pi μ) ≤ ENNReal.ofReal (n * B) := by
  have hp (i j) : Measurable (fun z : Fin n → E => F i j (z i) (z j)) :=
    (hm i j).comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j) :
      Measurable (fun z : Fin n → E => (z i,z j)))
  have hb' (i j) (hij : i ≠ j) :
      ∫⁻ z, ENNReal.ofReal (F i j (z i) (z j)) ∂Measure.pi μ ≤ ENNReal.ofReal B := by
    have h := (Triple.mp_pair μ hij).lintegral_comp (hm i j).ennreal_ofReal
    refine le_trans h.le ?_
    rw [lintegral_prod _ (hm i j).ennreal_ofReal.aemeasurable]
    exact (lintegral_mono_ae (hb i j hij)).trans_eq (by rw [lintegral_const,measure_univ,mul_one])
  intro G
  refine ⟨measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
      Finset.measurable_fun_sum _ fun j _ => hp i j),
    fun z => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hF i j _ _),?_⟩
  unfold G ordered
  have hh (z : Fin n → E) :
      ENNReal.ofReal ((n:ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.univ.erase i, F i j (z i) (z j)) =
      ENNReal.ofReal ((n:ℝ)⁻¹) * ∑ i, ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (F i j (z i) (z j)) := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_sum_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => hF i j _ _)]
    exact congrArg _ (Finset.sum_congr rfl fun i _ =>
      ENNReal.ofReal_sum_of_nonneg (fun j _ => hF i j _ _))
  simp_rw [hh]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ (fun i _ => Finset.measurable_fun_sum _ fun j _ => (hp i j).ennreal_ofReal)]
  have he := ENNReal.ofReal_le_ofReal (ordered_le (n := n) hB (fun _ _ => B) (fun _ _ _ => le_rfl))
  rw [ordered,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => hB)] at he
  refine le_trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => ?_)) he
  rw [lintegral_finsetSum _ (fun j _ => (hp i j).ennreal_ofReal),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => hB)]
  exact Finset.sum_le_sum fun j hj => hb' i j (Finset.mem_erase.mp hj).1.symm

#print axioms ordered_lintegral
end KineticRiesz.Pro.Class
