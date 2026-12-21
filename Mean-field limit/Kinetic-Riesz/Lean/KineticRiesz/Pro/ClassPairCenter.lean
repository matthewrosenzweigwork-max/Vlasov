module

public import KineticRiesz.Pro.ClassPairContinuous
public import KineticRiesz.Impl.LaneA.LemEstFlowMP
public import KineticRiesz.Frozen.LemMom.IsCentered

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst

variable {d n q : ℕ} {hq : 2*q ≤ d} {Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

open KineticRiesz.Impl.LaneA.LemEstPicClass

theorem integral_const_cutScore {t H : ℝ} {χ : ℝ → ℝ} {μ : Measure (Phase d)}
    [IsProbabilityMeasure μ] (f₀ h : Phase d → ℝ) (i : Fin n) (z : Phase d)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (w : ℝ)
    {F : Phase d → Pos d} (hF : Integrable F μ) :
    Integrable (fun y => cutScore f₀ h χ H Ψ i t z (w • (F y - ∫ y', F y' ∂μ))) μ ∧
      ∫ y, cutScore f₀ h χ H Ψ i t z (w • (F y - ∫ y', F y' ∂μ)) ∂μ = 0 := by
  let A := fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i t (z.1,v))) z.2
  let G := fun y => w • (F y - ∫ y', F y' ∂μ)
  have hG : Integrable G μ := (hF.sub (integrable_const _)).smul w
  have h0 : ∫ y, G y ∂μ = 0 := by
    unfold G
    rw [integral_smul, integral_sub hF (integrable_const _), integral_const, probReal_univ, one_smul, sub_self, smul_zero]
  by_cases hz : 0 < compDens f₀ Ψ i t z
  · simp only [cutScore, hz, ↓reduceIte]
    refine ⟨(A.integrable_comp hG).const_mul _, ?_⟩
    erw [integral_const_mul, A.integral_comp_comm hG, h0, map_zero, mul_zero]
  · simp [cutScore,hz]

theorem pair_symm (s : ℝ) (hq : 2*q ≤ d) (f₀ h : Phase d → ℝ) (χ : ℝ → ℝ) (H : ℝ)
    (φ : ℝ → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d)
    (b : ℝ) (i j : Fin n) (t : ℝ) (z z' : Phase d) :
    pairKernel s hq f₀ h χ H φ N side Ψ b i j t z z' =
      pairKernel s hq f₀ h χ H φ N side Ψ b j i t z' z := by
  unfold pairKernel
  exact add_comm _ _

theorem pair_integral_zero_of (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (hb : BumpWith q hq c₀ h f₀) (i j : Fin n)
    {χ : ℝ → ℝ} {H : ℝ} (hχ : Continuous χ) (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0)
    (hH : 0 ≤ H) {b : ℝ} {φ : ℝ → ℝ}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst)
    (hd : ContDiffOn ℝ 2 (fun z => h (Ψ j t 0 z)) {z | 0 < h (Ψ j t 0 z)})
    [IsProbabilityMeasure (densMeas (compDens f₀ Ψ j t))] (z : Phase d)
    (hp' : Integrable (pairKernel s hq f₀ h χ H φ N side Ψ b i j t z) (densMeas (compDens f₀ Ψ j t)))
    (hJ' : Integrable (fun y : Phase d => dyadicPiece s q hq φ b z.1 y.1) (densMeas (compDens f₀ Ψ j t))) :
    Integrable (pairKernel s hq f₀ h χ H φ N side Ψ b i j t z) (densMeas (compDens f₀ Ψ j t)) ∧
    ∫ y, pairKernel s hq f₀ h χ H φ N side Ψ b i j t z y ∂densMeas (compDens f₀ Ψ j t) = 0 := by

  have ht0 := ht.1.trans ht.2
  obtain ⟨_,R,hreg⟩ := hΨ.regular
  have hR := (hreg j t ht).2.2
  let J := dyadicPiece s q hq φ b
  let K := fun x => centeredKernel f₀ N side Ψ J i t (x,0) z
  have hgc := hb.1.continuous.comp (hΨ.flow_continuous j t ht 0 ⟨le_rfl, ht0⟩)
  have h2 := integral_cutScore_zero hb hχ hχ0 hH j K hgc hd hR
  obtain ⟨h1i,h1⟩ := integral_const_cutScore (χ := χ) (H := H) (t := t)
    f₀ h i z Ψ ((n : ℝ) * gridWeight N side j) hJ'
  let F := fun y => cutScore f₀ h χ H Ψ i t z (centeredKernel f₀ N side Ψ J j t z y)
  let G := fun y => cutScore f₀ h χ H Ψ j t y (K y.1)
  let μ := densMeas (compDens f₀ Ψ j t)
  change Integrable F μ at h1i
  change (∫ y, F y ∂μ) = 0 at h1
  change (∫ y, G y ∂μ) = 0 at h2
  have he : pairKernel s hq f₀ h χ H φ N side Ψ b i j t z = fun y => F y + G y := by
    funext y
    rfl
  refine ⟨hp', ?_⟩
  rw [he] at hp' ⊢
  have h2i : Integrable G μ :=
    (hp'.sub h1i).congr (ae_of_all _ fun y => add_sub_cancel_left (F y) (G y))
  exact (integral_add h1i h2i).trans (by rw [h1,h2,add_zero])


theorem cont_clamp_fixed {F : ℝ → Phase d → Phase d → ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst)
    (z : Phase d) (hc : Continuous (fun x : ℝ × Phase d × Phase d =>
      F (clampT Tst x.1) x.2.1 x.2.2)) : Continuous (F t z) := by
  have h0 : Continuous (fun y => F (clampT Tst t) z y) :=
    hc.comp (by fun_prop : Continuous (fun y : Phase d => (t,z,y)))
  rwa [clampT_of_mem ht] at h0

theorem continuous_J_fixed {J : Pos d → Pos d → Pos d} (hJ : Continuous (Function.uncurry J))
    (z : Phase d) : Continuous (fun y : Phase d => J z.1 y.1) :=
  hJ.comp (continuous_const.prodMk continuous_fst)

theorem pair_integral_zero (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (hb : BumpWith q hq c₀ h f₀) (i j : Fin n)
    (hg : ∀ l, Continuous (fun p : ℝ × Phase d => h (Ψ l (clampT Tst p.1) 0 p.2)))
    {χ : ℝ → ℝ} {H : ℝ} (hχ : Continuous χ) (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0)
    (hH : 0 ≤ H) {b : ℝ} (hb' : 0 < b) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hsupp : ∀ r, φ r ≠ 0 → r ∈ Icc (1/2 : ℝ) 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst)
    (hd : ContDiffOn ℝ 2 (fun z => h (Ψ j t 0 z)) {z | 0 < h (Ψ j t 0 z)})
    [IsProbabilityMeasure (densMeas (compDens f₀ Ψ j t))] (z : Phase d) :
    Integrable (pairKernel s hq f₀ h χ H φ N side Ψ b i j t z) (densMeas (compDens f₀ Ψ j t)) ∧
    ∫ y, pairKernel s hq f₀ h χ H φ N side Ψ b i j t z y ∂densMeas (compDens f₀ Ψ j t) = 0 := by
  have ht0 := ht.1.trans ht.2
  obtain ⟨_,R,hreg⟩ := hΨ.regular
  have hm := (hreg j t ht).1.continuous
  have hR := (hreg j t ht).2.2
  let J := dyadicPiece s q hq φ b
  have hJ : Continuous (Function.uncurry J) := dyadic_continuous s hq hb' hφ hsupp
  have hp : Continuous (pairKernel s hq f₀ h χ H φ N side Ψ b i j t z) :=
    cont_clamp_fixed (F := pairKernel s hq f₀ h χ H φ N side Ψ b i j) ht z
       (pair_continuous hΨ hb ht0 i j hg hχ hχ0 hH hb' hφ hsupp)
  have hp' := integral_compact_dens hm hR hp
  have hJ' : Integrable (fun y : Phase d => J z.1 y.1) (densMeas (compDens f₀ Ψ j t)) :=
    integral_compact_dens hm hR (continuous_J_fixed (J := J) hJ z)
  exact pair_integral_zero_of (b := b) (φ := φ) hΨ hb i j hχ hχ0 hH ht hd z hp' hJ'

end KineticRiesz.Pro.Class
