module
public import KineticRiesz.Pro.ClassPairCenter
public import KineticRiesz.Pro.ClassOmitDyad

/-! The continuity and centering proofs of ClassDyadicContinuous,
ClassPairContinuous and ClassPairCenter also work for the far remainder.
Here only vanishing below some strictly positive scale is used. -/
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

open Metric

theorem far_continuous (s : ℝ) (hq : 2*q ≤ d) {b : ℝ} (hb : 0 < b) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hsupp : ∃ δ, 0 < δ ∧ ∀ r < δ, φ r = 0) :
    Continuous (fun x : Pos d × Pos d => dyadicPiece s q hq φ b x.1 x.2) := by
  obtain ⟨δ,hδ,hzero⟩ := hsupp
  let F := fun (x : Pos d × Pos d) (α : Fin q → ℝ) =>
    φ (gridDist q hq x.1 x.2 / b) • rieszForce s (x.1 - planeRotation q hq α x.2)
  have hD : Continuous (fun p : (Pos d × Pos d) × (Fin q → ℝ) => gridDist q hq p.1.1 p.1.2 / b) :=
    ((continuous_gridDist q hq).comp continuous_fst).div_const _
  have hf : Continuous (Function.uncurry F) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : gridDist q hq p.1.1 p.1.2 / b < δ
    · refine (continuousAt_const (y := (0 : Pos d))).congr ?_
      filter_upwards [hD.continuousAt.eventually (gt_mem_nhds hp)] with y hy
      have hz : φ (gridDist q hq y.1.1 y.1.2 / b) = 0 := by
        exact hzero _ hy
      simp [Function.uncurry, F, hz]
    · have hg : 0 < gridDist q hq p.1.1 p.1.2 := by
        have h := (le_div_iff₀ hb).mp (not_lt.mp hp)
        exact (mul_pos hδ hb).trans_le h
      have hn : p.1.1 - planeRotation q hq p.2 p.1.2 ≠ 0 :=
        norm_pos_iff.mp (hg.trans_le (gridDist_le_dist_rot q hq p.1.1 p.1.2 p.2))
      have hr : Continuous (fun y : (Pos d × Pos d) × (Fin q → ℝ) =>
          y.1.1 - planeRotation q hq y.2 y.1.2) :=
        continuous_fst.fst.sub ((continuous_planeRotation_joint q hq).comp
          (continuous_snd.prodMk continuous_fst.snd))
      exact (hφ.comp hD).continuousAt.smul
        ((contDiffAt_rieszForce s hn (n := 0)).continuousAt.comp (x := p) (g := rieszForce s) (f := fun y : (Pos d × Pos d) × (Fin q → ℝ) => y.1.1 - planeRotation q hq y.2 y.1.2) hr.continuousAt)
  let A := Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi))
  have hA : IsCompact A := isCompact_univ_pi fun _ => isCompact_Icc
  have h := continuous_parametric_integral_of_continuous (μ := volume) (f := F) hf hA
  refine (h.const_smul (((2 * Real.pi) ^ q)⁻¹)).congr ?_
  intro x
  simp only [Pi.smul_apply, F, integral_smul, dyadicPiece, angAvgForce, A]
  exact smul_comm _ _ _

theorem far_pair_continuous (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (hb : BumpWith q hq c₀ h f₀) (ht : 0 ≤ Tst) (i j : Fin n)
    (hg : ∀ l, Continuous (fun p : ℝ × Phase d => h (Ψ l (clampT Tst p.1) 0 p.2)))
    {χ : ℝ → ℝ} {H : ℝ} (hχ : Continuous χ) (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0)
    (hH : 0 ≤ H) {b : ℝ} (hb' : 0 < b) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hsupp : ∃ δ, 0 < δ ∧ ∀ r < δ, φ r = 0) :
    Continuous (fun x : ℝ × Phase d × Phase d =>
      pairKernel s hq f₀ h χ H φ N side Ψ b i j (clampT Tst x.1) x.2.1 x.2.2) := by
  let J := dyadicPiece s q hq φ b
  have hJ : Continuous (Function.uncurry J) := far_continuous s hq hb' hφ hsupp
  have hk := fun l => centered_continuous hΨ hb ht l (hg l) hJ
  have hA := fun l => cutScore_continuous hΨ hb ht l (hg l) hχ hχ0 hH
  have hterm (i j : Fin n) : Continuous (fun x : ℝ × Phase d × Phase d =>
      cutScore f₀ h χ H Ψ i (clampT Tst x.1) x.2.1
        (centeredKernel f₀ N side Ψ J j (clampT Tst x.1) x.2.1 x.2.2)) :=
    (hA i).comp (continuous_fst.prodMk (continuous_snd.fst.prodMk (hk j)))
  have hrev := (hterm j i).comp
    (by fun_prop : Continuous (fun x : ℝ × Phase d × Phase d => (x.1,x.2.2,x.2.1)))
  exact (hterm i j).add hrev

theorem far_pair_zero (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (hb : BumpWith q hq c₀ h f₀) (i j : Fin n)
    (hg : ∀ l, Continuous (fun p : ℝ × Phase d => h (Ψ l (clampT Tst p.1) 0 p.2)))
    {χ : ℝ → ℝ} {H : ℝ} (hχ : Continuous χ) (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0)
    (hH : 0 ≤ H) {b : ℝ} (hb' : 0 < b) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hsupp : ∃ δ, 0 < δ ∧ ∀ r < δ, φ r = 0)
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
  have hJ : Continuous (Function.uncurry J) := far_continuous s hq hb' hφ hsupp
  have hp : Continuous (pairKernel s hq f₀ h χ H φ N side Ψ b i j t z) :=
    cont_clamp_fixed (F := pairKernel s hq f₀ h χ H φ N side Ψ b i j) ht z
       (far_pair_continuous hΨ hb ht0 i j hg hχ hχ0 hH hb' hφ hsupp)
  have hp' := integral_compact_dens hm hR hp
  have hJ' : Integrable (fun y : Phase d => J z.1 y.1) (densMeas (compDens f₀ Ψ j t)) :=
    integral_compact_dens hm hR (continuous_J_fixed (J := J) hJ z)
  exact pair_integral_zero_of (b := b) (φ := φ) hΨ hb i j hχ hχ0 hH ht hd z hp' hJ'


#print axioms far_pair_zero
end KineticRiesz.Pro.Class
