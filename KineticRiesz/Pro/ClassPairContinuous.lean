module

public import KineticRiesz.Pro.ClassScoreContinuous
public import KineticRiesz.Pro.ClassScoreCenter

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

theorem centered_continuous (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (hb : BumpWith q hq c₀ h f₀) (ht : 0 ≤ Tst) (j : Fin n)
    (hg : Continuous (fun p : ℝ × Phase d => h (Ψ j (clampT Tst p.1) 0 p.2)))
    {J : Pos d → Pos d → Pos d} (hJ : Continuous (Function.uncurry J)) :
    Continuous (fun x : ℝ × Phase d × Phase d =>
      centeredKernel f₀ N side Ψ J j (clampT Tst x.1) x.2.1 x.2.2) := by
  let f := fun u => compDens f₀ Ψ j (clampT Tst u)
  have hf : Continuous (Function.uncurry f) := by
    have he := (show ContDiff ℝ ((1 : ℕ∞) : WithTop ℕ∞) expNegInvGlue from expNegInvGlue.contDiff).continuous
    simp only [f, bump_eq hb]
    exact continuous_const.mul (he.comp hg)
  obtain ⟨_,R,hreg⟩ := hΨ.regular
  have hm := dyadic_mean_cont hf (fun _ _ => bump_nonneg hb _) (R := R)
    (fun u => (hreg j _ (clampT_mem ht u)).2.2) hJ
  have h1 : Continuous (fun x : ℝ × Phase d × Phase d => J x.2.1.1 x.2.2.1) :=
    hJ.comp (continuous_snd.fst.fst.prodMk continuous_snd.snd.fst)
  have h2 := hm.comp (by fun_prop : Continuous (fun x : ℝ × Phase d × Phase d => (x.1,x.2.1.1)))
  exact (h1.sub h2).const_smul ((n:ℝ) * gridWeight N side j)

theorem pair_continuous (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (hb : BumpWith q hq c₀ h f₀) (ht : 0 ≤ Tst) (i j : Fin n)
    (hg : ∀ l, Continuous (fun p : ℝ × Phase d => h (Ψ l (clampT Tst p.1) 0 p.2)))
    {χ : ℝ → ℝ} {H : ℝ} (hχ : Continuous χ) (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0)
    (hH : 0 ≤ H) {b : ℝ} (hb' : 0 < b) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hsupp : ∀ r, φ r ≠ 0 → r ∈ Icc (1/2 : ℝ) 2) :
    Continuous (fun x : ℝ × Phase d × Phase d =>
      pairKernel s hq f₀ h χ H φ N side Ψ b i j (clampT Tst x.1) x.2.1 x.2.2) := by
  let J := dyadicPiece s q hq φ b
  have hJ : Continuous (Function.uncurry J) := dyadic_continuous s hq hb' hφ hsupp
  have hk := fun l => centered_continuous hΨ hb ht l (hg l) hJ
  have hA := fun l => cutScore_continuous hΨ hb ht l (hg l) hχ hχ0 hH
  have hterm (i j : Fin n) : Continuous (fun x : ℝ × Phase d × Phase d =>
      cutScore f₀ h χ H Ψ i (clampT Tst x.1) x.2.1
        (centeredKernel f₀ N side Ψ J j (clampT Tst x.1) x.2.1 x.2.2)) :=
    (hA i).comp (continuous_fst.prodMk (continuous_snd.fst.prodMk (hk j)))
  have hrev := (hterm j i).comp
    (by fun_prop : Continuous (fun x : ℝ × Phase d × Phase d => (x.1,x.2.2,x.2.1)))
  exact (hterm i j).add hrev

theorem integral_compact_dens {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Phase d → ℝ} {R : ℝ} (hf : Continuous f)
    (hR : ∀ z, f z ≠ 0 → ‖z‖ ≤ R) {F : Phase d → E} (hF : Continuous F) :
    Integrable F (densMeas f) := by
  rw [densMeas, integrable_withDensity_iff_integrable_smul' hf.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal']
  refine ((hf.max continuous_const).smul hF).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Phase d) R) ?_)
  intro z hz
  exact mem_closedBall_zero_iff.mpr (hR z (fun he => hz (by simp [he])))

end KineticRiesz.Pro.Class
