module
public import KineticRiesz.Pro.PrManyGoodSelected
public import KineticRiesz.Pro.ClassOverlap

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open KineticRiesz.LaneF KineticRiesz.LaneG KineticRiesz.Pro.Class
open KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneG.FailEnt
open MeasureTheory Set Filter Topology ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

variable {d q n N k : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ}
variable {c u t η : ℝ} {side : Fin n → Fin q → ℕ}

theorem selected_kl_from_blocks (e : Fin N ≃ Vertex side) (b : Fin k ↪ Fin N)
    (hsel : Function.Injective (fun i => (e (b i)).1)) {R : Measure (Config d n)}
    [IsProbabilityMeasure R] (hR : IsSymmetric R)
    (hμ : IsProbabilityMeasure (densMeas μ)) (hk : 0 < k) {B : ℝ≥0∞}
    (hkl : klDiv R (prodLaw μ n) ≤ B) :
    klDiv (R.map (selected e b)) (prodLaw μ k) ≤ B / ((n/k:ℕ):ℝ≥0∞) := by
  have hkn : k ≤ n := by
    simpa using (Fintype.card_le_of_injective (fun i => (e (b i)).1) hsel)
  have hh := KineticRiesz.Impl.LaneA.ThClass.nat_div_mul_klDiv_marg_le hkn R hR (densMeas μ)
  have he : KineticRiesz.Impl.LaneA.ThClass.lawOf R (Fin.castLE hkn) =
      R.map (selected e b) :=
    KineticRiesz.Impl.LaneA.ThClass.lawOf_eq R hR hsel (Fin.castLE_injective hkn)
  have hh' : ((n/k:ℕ):ℝ≥0∞) * klDiv (R.map (selected e b)) (prodLaw μ k) ≤ B := by
    have hmid : ((n/k:ℕ):ℝ≥0∞) *
         klDiv (KineticRiesz.Impl.LaneA.ThClass.lawOf R (Fin.castLE hkn)) (prodLaw μ k) ≤ B :=
      hh.trans hkl
    rwa [he] at hmid
  apply (ENNReal.le_div_iff_mul_le
    (Or.inl (by exact_mod_cast (Nat.div_pos hkn hk).ne')) (Or.inl (ENNReal.natCast_ne_top _))).2
  simpa only [mul_comm] using hh'

/-- Averaging the good/repeated-grid split produces the literal left marginal
of the symmetrized normalized retained measure, with O(1/n) repeated weights. -/
theorem symm_label_kl (g : Fin N → Fin n) (hk : k ≤ N) (m : ℕ)
    (hfib : ∀ x, (Finset.univ.filter fun y => g y = g x).card ≤ m)
    (P : Measure (Config d N)) [IsProbabilityMeasure P] (ν : Measure (Config d k))
    [IsProbabilityMeasure ν] {K J : ℝ≥0∞}
    (hgood : ∀ b : Fin k ↪ Fin N, Function.Injective (fun i => g (b i)) →
      klDiv (P.map (fun Z i => Z (b i))) ν ≤ K)
    (hbad : ∀ b : Fin k ↪ Fin N, klDiv (P.map (fun Z i => Z (b i))) ν ≤ J) :
    ∃ p : ℝ≥0∞, p * ↑(N - 1) ≤ (k:ℝ≥0∞) * k * m ∧
      klDiv (margLE k hk (KineticRiesz.Impl.LaneG.Failure.symmLaw P)) ν ≤ K + p*J := by
  classical
  let ι := Equiv.Perm (Fin N)
  let b (σ : ι) : Fin k ↪ Fin N :=
    ⟨fun i => σ (Fin.castLE hk i),σ.injective.comp (Fin.castLE_injective hk)⟩
  let B := Finset.univ.filter fun σ : ι =>
    ∃ a z : Fin k, a ≠ z ∧ g (σ (Fin.castLE hk a)) = g (σ (Fin.castLE hk z))
  refine ⟨(Fintype.card ι : ℝ≥0∞)⁻¹ * B.card,?_,?_⟩
  · have hcount : B.card * (N-1) ≤ k*k*m*Fintype.card ι := by
      refine (card_repeated_mul_le g m hfib k hk).trans ?_
      simp only [ι,Fintype.card_perm,Fintype.card_fin]
      gcongr <;> omega
    have hcast : (B.card:ℝ≥0∞) * ↑(N-1) ≤ k*k*m*(Fintype.card ι:ℝ≥0∞) := by exact_mod_cast hcount
    have hnn : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [mul_assoc]
    refine (mul_le_mul_right hcast _).trans_eq ?_
    rw [mul_comm _ (Fintype.card ι : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel hnn
      (ENNReal.natCast_ne_top _),one_mul]
  · let Q (σ : ι) := P.map (fun Z i => Z (b σ i))
    have hQ (σ : ι) : IsProbabilityMeasure (Q σ) :=
      (Measure.isProbabilityMeasure_map_iff (show Measurable (fun Z : Config d N => fun i => Z (b σ i))
        from measurable_pi_iff.mpr fun _ => measurable_pi_apply _).aemeasurable).2 inferInstance
    rw [margLE_symmLaw, Finset.card_univ]
    refine avg_label_kl B Q ν (fun σ hσ => hgood (b σ) ?_) (fun σ _ => hbad (b σ))
    intro i j hij
    exact of_not_not fun h => hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,j,h,hij⟩)

theorem gridFiber_bound (e : Fin N ≃ Vertex side) {M : ℕ}
    (hcard : ∀ i, Fintype.card (GridIdx (side i)) ≤ M) :
    ∀ x : Fin N, (Finset.univ.filter (fun y => (e y).1 = (e x).1)).card ≤ M := by
  intro x
  let i := (e x).1
  let G := fun a : GridIdx (side i) => e.symm ⟨i,a⟩
  refine le_trans ?_ (hcard i)
  calc
    _ ≤ (Finset.univ.image G).card := by
      apply Finset.card_le_card
      intro y hy
      have hy' : (e y).1 = i := (Finset.mem_filter.mp hy).2
      obtain ⟨⟨j,a⟩,he⟩ := e.symm.surjective y
      subst y
      rw [Equiv.apply_symm_apply] at hy'
      change j = i at hy'
      subst j
      exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
    _ ≤ _ := Finset.card_image_le.trans_eq Finset.card_univ

end KineticRiesz.Pro.PrMany
