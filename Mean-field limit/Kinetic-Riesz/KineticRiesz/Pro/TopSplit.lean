module

public import KineticRiesz.Pro.TopCoeff

/-! # Step 2a of the packet proof
Only the two top derivatives of Y enter the differentiated density
formula without a uniform bound. Their coefficients and the support
of the remainder are controlled independently of the top derivatives. -/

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

theorem norm_e (i : Fin d) : ‖eV i‖ = 1 :=
  KineticRiesz.Impl.LaneP.InvMatrixC2S0.norm_single_one i

theorem Low.rest_gen (h : Low m K Y W G) (ξ y : Pos d) (v : TVar d)
    (hw : twt v ≤ m) (ht : ¬ KineticRiesz.Impl.LaneH.Packet.TopCarrier.IsTop m v) :
    |genValPh Y G (ξ,W (ξ,y)) v| ≤
      max K (16 * ((d ! : ℝ) * (2 ^ 2) ^ (d + d) * 8 ^ d) ^ 6 * K ^ (18 * d + 5)) := by
  by_cases hv : twt v ≤ 1
  · have hb := gen_bound h.one h.smooth h.y4 h.det h.datum h.g3 (h.ws y) (h.w2 y) v hv
    refine le_max_of_le_right ?_
    simpa using hb.2 0 (by omega) ξ
  apply le_max_of_le_left
  cases v with
  | bv l i => simp [twt] at hv
  | dv => simp [twt] at hv
  | gv L =>
    change L.length ≤ m at hw
    have hg : ContDiff ℝ ∞ (fun w => G (ξ,w)) := h.datum.comp (contDiff_const.prodMk contDiff_id)
    change |pdList L (fun w => G (ξ,w)) (W (ξ,y))| ≤ K
    rw [pdList_eq_iteratedFDeriv _ hg, ← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simp only [norm_e, Finset.prod_const_one, mul_one]
    exact (LaneA.LocalUniq.norm_iteratedFDeriv_slice_le h.datum ξ L.length _).trans (h.gb _ hw _)
  | pv a L hL =>
    change L.length - 1 ≤ m at hw
    change ¬ (L.length = m ∨ L.length = m + 1) at ht
    change |pdList L (coordFn a (fun w => Y (ξ,w))) (W (ξ,y))| ≤ K
    rw [pdList_slice_eq_iteratedFDeriv Y h.smooth, ← Real.norm_eq_abs]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_e, one_mul]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simp only [norm_zero_single, Finset.prod_const_one, mul_one]
    exact h.yb _ (by omega) (by omega) _

theorem rest_bound (m k : ℕ) (hk : k ≤ m) (K : ℝ)
    (R : TPoly d) (hR : R ∈ supported ℝ {v : TVar d | twt v ≤ k ∧
       ¬ KineticRiesz.Impl.LaneH.Packet.TopCarrier.IsTop m v}) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Y W : Phase d → Pos d) (G : Phase d → ℝ), Low m K Y W G →
      ∀ ξ y, |eval (genValPh Y G (ξ,W (ξ,y))) R| ≤ B := by
  obtain ⟨C, -, hC⟩ := eval_bound d R _ hR
  let A := max K (16 * ((d ! : ℝ) * (2 ^ 2) ^ (d + d) * 8 ^ d) ^ 6 * K ^ (18 * d + 5))
  refine ⟨max 0 (C * A ^ R.totalDegree), le_max_left _ _, ?_⟩
  intro Y W G h ξ y
  exact (hC _ A (h.one.trans (le_max_left _ _)) (fun v hv =>
    h.rest_gen ξ y v (hv.1.trans hk) hv.2)).trans (le_max_right _ _)

/-- Uniform bound for every component in one of the two finite arrays. -/
theorem array_bound (m n : ℕ) (K : ℝ) (A : Fin d → (Fin n → Fin d) → TPoly d)
    (ha : ∀ a σ, A a σ ∈ supported ℝ {v : TVar d | twt v ≤ 1})
    (hh : ∀ a σ, IsWeightedHomogeneous (tgdeg (d := d)) (A a σ) 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Y W : Phase d → Pos d) (G : Phase d → ℝ), Low m K Y W G →
      ∀ y a σ,
        CkBOn 2 B (fun ξ => eval (genValPh Y G (ξ,W (ξ,y))) (A a σ)) ∧
        (∀ ξ ∉ Prod.fst '' tsupport G, eval (genValPh Y G (ξ,W (ξ,y))) (A a σ) = 0) := by
  choose C N _ hC using fun a σ => coeffC2_holds d (A a σ) (ha a σ) (hh a σ)
  obtain ⟨B,hB⟩ := (Set.finite_range (fun i : Fin d × (Fin n → Fin d) =>
    C i.1 i.2 * K ^ N i.1 i.2)).bddAbove
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro Y W G h y a σ
  have hb := hC a σ K Y G _ h.one h.smooth h.y4 h.det h.datum h.compact h.g3 (h.ws y) (h.w2 y)
  exact ⟨ckBOn_mono hb.1 ((hB ⟨(a,σ), rfl⟩).trans (le_max_right _ _)), hb.2⟩

/-- Evaluation of a w-coordinate as a linear functional on the full tensor. -/
noncomputable def component {n : ℕ} (a : Fin d) (σ : Fin n → Fin d) :
    PTen d n →L[ℝ] ℝ :=
  (innerSL ℝ (eV a)).comp
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Phase d) (Pos d)
      (fun q => ((0 : Pos d), eV (σ q))))

theorem top_value {n : ℕ} (hn : 2 ≤ n) (a : Fin d) (σ : Fin n → Fin d)
    (hY : ContDiff ℝ ∞ Y) (G : Phase d → ℝ) (ξ w : Pos d) :
    genValPh Y G (ξ,w) (topVar hn a σ) = component a σ (iteratedFDeriv ℝ n Y (ξ,w)) := by
  change pdList (List.ofFn σ) (coordFn a (fun v => Y (ξ,v))) w =
    inner ℝ (eV a) (iteratedFDeriv ℝ n Y (ξ,w) (fun q => ((0 : Pos d), eV (σ q))))
  rw [pdList_slice_eq_iteratedFDeriv Y hY]
  have aux : ∀ (L : List (Fin d)) (k : ℕ) (f : Fin k → Fin d), L.length = k → List.ofFn f = L →
      iteratedFDeriv ℝ L.length Y (ξ,w) (fun q => ((0 : Pos d), eV (L.get q))) =
      iteratedFDeriv ℝ k Y (ξ,w) (fun q => ((0 : Pos d), eV (f q))) := by
    intro L k f hk hf
    subst k
    have he : L.get = f := by
      apply List.ofFn_injective
      simpa using hf.symm
    rw [he]
  rw [aux _ _ σ (by simp) rfl]

#print axioms rest_bound
#print axioms array_bound
#print axioms top_value
end KineticRiesz.Pro.Top
end
