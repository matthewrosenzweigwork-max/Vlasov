module

public import KineticRiesz.Pro.TopSplit

/-! # Step 2a, integrated form
The derivative of the density is the sum of a bounded real number and
one integral of a compactly supported, twice differentiable linear
functional applied to the two top jets. The functional can be used
directly with the vector-valued variation of constants formula. -/

set_option autoImplicit false

@[expose] public section
namespace KineticRiesz.Pro.Top

open MeasureTheory Set Metric Filter Topology MvPolynomial
open KineticRiesz.Impl.LaneN.Packet KineticRiesz.Impl.LaneO.Packet
open KineticRiesz.Impl.LaneH.Packet.TopCarrier KineticRiesz.Impl.LaneSF.Packet.TopOrder
open KineticRiesz.Impl.LaneSF.Packet.CoeffC2
open KineticRiesz.Impl.LaneM.Packet.TopEvalBound KineticRiesz.Impl.LaneM.Packet.TopAffine
open scoped ContDiff Nat

variable {d m : ℕ} {K : ℝ} {Y W : Phase d → Pos d} {G : Phase d → ℝ}

theorem ck_linear {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : X → E} (h : CkBOn 2 K f) :
    CkBOn 2 (‖L‖ * K) (fun x => L (f x)) := by
  refine ⟨L.contDiff.comp h.1, fun i hi x => ?_⟩
  exact (L.norm_iteratedFDeriv_comp_left
    ((h.1.of_le (by exact_mod_cast hi)).contDiffAt (x := x)) le_rfl).trans
    (mul_le_mul_of_nonneg_left (h.2 i hi x) (norm_nonneg _))

theorem ck_sum {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι]
    (f : ι → X → E) (A : ι → ℝ) (h : ∀ i, CkBOn 2 (A i) (f i)) :
    CkBOn 2 (∑ i, A i) (fun x => ∑ i, f i x) := by
  refine ⟨ContDiff.sum fun i _ => (h i).1, fun j hj x => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => ((h i).1.of_le (by exact_mod_cast hj)).contDiffAt)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (h i).2 j hj x)

theorem ck_add {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : X → E} {A B : ℝ}
    (h : CkBOn 2 A f) (k : CkBOn 2 B g) : CkBOn 2 (A+B) (fun x => f x + g x) := by
  refine ⟨h.1.add k.1, fun j hj x => ?_⟩
  change ‖iteratedFDeriv ℝ j (f+g) x‖ ≤ A+B
  rw [iteratedFDeriv_add_apply (i := j) ((h.1.of_le (by exact_mod_cast hj)).contDiffAt)
    ((k.1.of_le (by exact_mod_cast hj)).contDiffAt)]
  exact (norm_add_le _ _).trans (add_le_add (h.2 j hj x) (k.2 j hj x))

theorem Low.eval_cont (h : Low m K Y W G) (y : Pos d) (q : TPoly d) :
    Continuous (fun ξ => eval (genValPh Y G (ξ,W (ξ,y))) q) := by
  have hgen : ∀ v, Continuous (fun ξ => genValPh Y G (ξ,W (ξ,y)) v) := by
    intro v
    by_cases hv : twt v ≤ 1
    · exact (gen_bound h.one h.smooth h.y4 h.det h.datum h.g3 (h.ws y) (h.w2 y) v hv).1.continuous
    have hs : ∀ (H : Phase d → ℝ), ContDiff ℝ ∞ H → ∀ L : List (Fin d), ContDiff ℝ ∞
        (fun q : Phase d => pdList L (fun z => H (q.1,z)) q.2) := by
      intro H hc L
      induction L with
      | nil => exact hc
      | cons i L ih =>
        let F := fun q : Phase d => pdList L (fun z => H (q.1,z)) q.2
        have hd : ContDiff ℝ ∞ F := ih
        have he : (fun q : Phase d => pdList (i :: L) (fun z => H (q.1,z)) q.2) =
            fun q => fderiv ℝ F q ((0 : Pos d),eV i) := by
          funext q
          exact fderiv_slice (hd.differentiable (by simp)) q.1 q.2 _
        rw [he]
        exact (hd.fderiv_right le_rfl).clm_apply contDiff_const
    have hu := continuous_id.prodMk (h.ws y).continuous
    cases v with
    | bv l i => simp [twt] at hv
    | dv => simp [twt] at hv
    | gv L => exact (hs G h.datum L).continuous.comp hu
    | pv a L hL =>
      exact (hs (fun p => inner ℝ (eV a) (Y p))
        (contDiff_const.inner ℝ h.smooth) L).continuous.comp hu
  induction q using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p v hp => simp only [map_mul, eval_X]; exact hp.mul (hgen v)

theorem matrix_sum_bound {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι ι' : Type} [Fintype ι] [Fintype ι']
    (T : ι → ι' → E) (C : ℝ) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f : ι → ι' → X → ℝ, (∀ i j, CkBOn 2 C (f i j)) →
      CkBOn 2 B (fun x => ∑ i, ∑ j, f i j x • T i j) := by
  let b := fun i j => ContinuousLinearMap.toSpanSingleton ℝ (T i j)
  refine ⟨∑ i, ∑ j, ‖b i j‖ * C, by positivity, ?_⟩
  intro f h
  exact ck_sum (fun i x => ∑ j, b i j (f i j x)) _ fun i =>
    ck_sum (fun j x => b i j (f i j x)) _ fun j => ck_linear (b i j) (h i j)

/-- A whole array of coefficients assembled into a linear functional on the jet pair. -/
theorem array_contraction (m n : ℕ) (hn : 2 ≤ n) (K : ℝ)
    (π : TopPair d m →L[ℝ] PTen d n)
    (A : Fin d → (Fin n → Fin d) → TPoly d)
    (ha : ∀ a σ, A a σ ∈ supported ℝ {v : TVar d | twt v ≤ 1})
    (hh : ∀ a σ, IsWeightedHomogeneous (tgdeg (d := d)) (A a σ) 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Y W : Phase d → Pos d) (G : Phase d → ℝ), Low m K Y W G →
      ∀ y : Pos d, ∃ L : Pos d → TopPair d m →L[ℝ] ℝ, CkBOn 2 B L ∧
        (∀ ξ ∉ Prod.fst '' tsupport G, L ξ = 0) ∧
        ∀ ξ T, π T = iteratedFDeriv ℝ n Y (ξ,W (ξ,y)) →
          L ξ T = eval (genValPh Y G (ξ,W (ξ,y)))
            (∑ a : Fin d, ∑ σ : Fin n → Fin d, A a σ * X (topVar hn a σ)) := by
  obtain ⟨C, hC, hA⟩ := array_bound m n K A ha hh
  let L := fun a σ => (component a σ).comp π
  obtain ⟨B,hB,hs⟩ := matrix_sum_bound (X := Pos d) L C hC
  refine ⟨B, hB, ?_⟩
  intro Y W G h y
  let f := fun a σ ξ => eval (genValPh Y G (ξ,W (ξ,y))) (A a σ)
  refine ⟨fun ξ => ∑ a, ∑ σ, f a σ ξ • L a σ, hs f (fun a σ => (hA Y W G h y a σ).1), ?_, ?_⟩
  · intro ξ hξ
    exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun σ _ => by
      rw [show f a σ ξ = 0 from (hA Y W G h y a σ).2 ξ hξ, zero_smul]
  · intro ξ T hT
    simp only [L, f, sum_apply,
      smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      map_sum, map_mul, eval_X, hT, top_value _ _ _ h.smooth]

#print axioms array_contraction

end KineticRiesz.Pro.Top
end
