module
public import KineticRiesz.Pro.ClassOmitCenter
public import KineticRiesz.Pro.ClassOmitCont
public import KineticRiesz.Pro.ClassOmitOrdered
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

def omittedK (s : ℝ) (hq : 2*q ≤ d) (f₀ : Phase d → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (t bst : ℝ) (φ ψ : ℝ → ℝ)
    (S : Finset ℕ) (j : Fin n) (x y : Phase d) : Pos d :=
  centeredKernel f₀ N side Ψ (angAvgForce s q hq) j t x y -
    centeredKernel f₀ N side Ψ (dyadicPiece s q hq ψ 1) j t x y -
      ∑ k ∈ S, centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ (bst/2^k)) j t x y

theorem omit_meas (s : ℝ) (hq : 2*q ≤ d) (f₀ : Phase d → ℝ)
    (N : ℕ) (side : Fin n → Fin q → ℕ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d)
    (t bst : ℝ) {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (S : Finset ℕ) (j : Fin n) [IsProbabilityMeasure (densMeas (compDens f₀ Ψ j t))] :
    Measurable (Function.uncurry (omittedK s hq f₀ N side Ψ t bst φ ψ S j)) := by
  have h := fun J => Triple.centered_data f₀ N side Ψ t j J
  exact (((h _ (measurable_angAvgForce_joint s q hq)).1.sub
    (h _ (measurable_dyadicPiece s q hq hψ 1)).1).sub
      (Finset.measurable_fun_sum _ fun k _ => (h _
        (measurable_dyadicPiece s q hq hφ (bst/2^k))).1))

theorem omit_near (hq : 2*q ≤ d) (hs0 : 0 ≤ s) (hp : 2 ≤ d - q)
    {K : Set (Pos d)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) {M W : ℝ}
    (hM : 0 ≤ M) (hW : 0 ≤ W) (hbst : 0 < bst) (hbst' : bst ≤ 1/2)
    (hφ : Continuous φ) (hφs : ∀ r, φ r ≠ 0 → r ∈ Icc (1/2:ℝ) 2)
    {a : ℝ} (ha : 0 < a) (ha' : a < ((d-q:ℕ):ℝ) - (((d-q:ℕ):ℝ)/2 + orbitExcess d q s)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n N : ℕ) (side : Fin n → Fin q → ℕ) (f₀ : Phase d → ℝ)
      (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (t : ℝ),
      let f := fun i => compDens f₀ Ψ i t
      let μ := fun i => densMeas (f i)
      (∀ i, IsProbabilityMeasure (μ i)) → (∀ i, Continuous (f i)) →
      (∀ i z, f i z ≤ M) →
      (∀ i z, f i z ≠ 0 → z.1 ∈ K ∧ (∀ j, δ ≤ planeRadius q hq j z.1) ∧ ‖z‖ ≤ R) →
      (∀ i, (n:ℝ) * gridWeight N side i ≤ W) →
      (∀ i j, i ≠ j → ∀ᵐ x ∂μ i, Integrable (fun y : Phase d => angAvgForce s q hq x.1 y.1) (μ j)) →
      ∀ (ψ : ℝ → ℝ), Continuous ψ → (∃ δ, 0 < δ ∧ ∀ u < δ, ψ u = 0) →
      ∀ (S U : Finset ℕ) (r : ℝ), 0 < r → Disjoint U S →
      (∀ k, k ∉ U ∪ S → bst/2^k ≤ r) →
      (∀ z, 0 < z → ψ z + ∑' k : ℕ, φ (z/(bst/2^k)) = 1 + ∑ k ∈ U, φ (z/(bst/2^k))) →
      ∀ (G : ℝ), 0 ≤ G →
      ∃ F : Config d n → ℝ, Measurable F ∧ (∀ z, 0 ≤ F z) ∧
      (∫⁻ z, ENNReal.ofReal (F z) ∂Measure.pi μ ≤ ENNReal.ofReal (n * (G * (C * r^a)))) ∧
      ∀ z : Config d n, ∀ A : Fin n → Pos d →L[ℝ] ℝ, (∀ i, ‖A i‖ ≤ G) →
      |ordered (fun i j => A i (omittedK s hq f₀ N side Ψ t bst φ ψ S j (z i) (z j)))| ≤ F z := by
  obtain ⟨C,hC,h⟩ := omit_raw hq hs0 hp hK hδ (R := R) hM hbst hbst' hφ hφs ha ha'
  refine ⟨W * (C+C),by positivity,?_⟩
  intro n N side f₀ Ψ t f μ hprob hc hm hs hw hi ψ hψ hδψ S U r hr hUS hkeep hpart G hG
  let g := omittedK s hq f₀ N side Ψ t bst φ ψ S
  let H := fun j x y => G * ‖g j x y‖
  have hg (j) : Measurable (Function.uncurry (g j)) :=
    omit_meas s hq f₀ N side Ψ t bst hφ hψ S j
  have hbound (i j) (hij : i ≠ j) : ∀ᵐ x ∂μ i, ∫⁻ y, ENNReal.ofReal (H j x y) ∂μ j ≤
      ENNReal.ofReal (G * (W * (C+C) * r^a)) := by
    filter_upwards [hi i j hij,ae_densMeas_of (hc i).measurable (hs i)] with x hix hx
    have hI (k : ℕ) : Integrable (fun y : Phase d => dyadicPiece s q hq φ (bst/2^k) x.1 y.1) (μ j) :=
      integral_compact_dens (hc j) (R := R) (fun y hy => (hs j y hy).2.2)
        (continuous_J_fixed (J := dyadicPiece s q hq φ (bst/2^k))
          (dyadic_continuous _ _ (by positivity) hφ hφs) x)
    have hJ : Integrable (fun y : Phase d => dyadicPiece s q hq ψ 1 x.1 y.1) (μ j) :=
      integral_compact_dens (hc j) (R := R) (fun y hy => (hs j y hy).2.2)
        (continuous_J_fixed (J := dyadicPiece s q hq ψ 1) (far_continuous _ _ one_pos hψ hδψ) x)
    have hb := h (hc j).measurable (hm j)
      (fun z hz => ⟨(hs j z hz).1,(hs j z hz).2.1,(norm_snd_le _).trans (hs j z hz).2.2⟩)
      x.1 hx.1 hx.2.1 ψ S r hr U hUS hkeep hpart
    unfold H
    simp_rw [ENNReal.ofReal_mul hG]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_assoc W,add_mul]
    exact mul_le_mul' le_rfl (omit_center_bound
      (mul_nonneg (Nat.cast_nonneg _) (ThClassFb.gridWeight_nonneg _ _ _)) (hw j)
      (by positivity : 0 ≤ C * r^a) S _ _
      (fun k y => dyadicPiece s q hq φ (bst/2^k) x.1 y.1) hix hJ (fun k _ => hI k) hb)
  obtain ⟨hF,hF0,hF1⟩ := ordered_lintegral μ (by positivity : 0 ≤ G * (W * (C+C) * r^a))
    (fun _ j => H j) (fun _ j => measurable_const.mul (hg j).norm)
    (fun _ _ _ _ => mul_nonneg hG (norm_nonneg _)) hbound
  refine ⟨_,hF,hF0,hF1,fun z A hA => ?_⟩
  unfold ordered
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => ?_))) (by positivity)
  rw [← Real.norm_eq_abs]
  exact ((A i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA i) (norm_nonneg _))

#print axioms omit_near
end KineticRiesz.Pro.Class
