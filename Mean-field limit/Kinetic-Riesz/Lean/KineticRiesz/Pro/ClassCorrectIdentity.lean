module

public import KineticRiesz.Pro.ClassPairContinuous
public import KineticRiesz.Pro.ClassWindow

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

theorem traj_clamp_cont (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i : Fin n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst) (z : Phase d) :
    Continuous (fun u : ℝ => Ψ i t (clampT Tst u) z) := by
  have hc : ContinuousOn (fun u => Ψ i t u z) (Icc (0 : ℝ) Tst) :=
    fun u hu => (hΨ.flow_ode i z t ht u hu).continuousWithinAt
  exact hc.comp_continuous (continuous_clampT Tst) (clampT_mem (ht.1.trans ht.2))

/-- TC-3, the material derivative of the actual frozen triangular average
along the two independent comparison flows (eq:identity, lines 4099–4107).
The interval includes its endpoints. -/
theorem correction_identity (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (hb : BumpWith q hq c₀ h f₀) (i j : Fin n)
    (hg : ∀ l, Continuous (fun p : ℝ × Phase d => h (Ψ l (clampT Tst p.1) 0 p.2)))
    {χ : ℝ → ℝ} {H : ℝ} (hχ : Continuous χ) (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0)
    (hH : 0 ≤ H) {b : ℝ} (hb' : 0 < b) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hsupp : ∀ r, φ r ≠ 0 → r ∈ Icc (1/2 : ℝ) 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (Tst - Real.sqrt b)) (z z' : Phase d) :
    HasDerivWithinAt (fun u =>
      avgU s hq f₀ h χ H φ N side Ψ b i j u (Ψ i t u z) (Ψ j t u z'))
      (avgV s hq f₀ h χ H φ N side Ψ b i j t z z' -
        pairKernel s hq f₀ h χ H φ N side Ψ b i j t z z')
      (Icc (0 : ℝ) (Tst - Real.sqrt b)) t := by
  let τ := Real.sqrt b
  have hτ : 0 < τ := Real.sqrt_pos.mpr hb'
  have hsub : Icc (0 : ℝ) (Tst - τ) ⊆ Icc (0 : ℝ) Tst :=
    Icc_subset_Icc_right (sub_le_self _ hτ.le)
  have ht' := hsub ht
  let F := fun u : ℝ => pairKernel s hq f₀ h χ H φ N side Ψ b i j (clampT Tst u)
    (Ψ i t (clampT Tst u) z) (Ψ j t (clampT Tst u) z')
  have hF : Continuous F := (pair_continuous hΨ hb (ht'.1.trans ht'.2) i j hg hχ hχ0 hH hb' hφ hsupp).comp
    (continuous_id.prodMk ((traj_clamp_cont hΨ i ht' z).prodMk (traj_clamp_cont hΨ j ht' z')))
  have hsum : ∀ u ∈ Icc 0 (Tst-τ), ∀ v ∈ uIcc 0 τ, u + v ∈ Icc (0 : ℝ) Tst := by
    intro u hu v hv
    rw [uIcc_of_le hτ.le] at hv
    exact ⟨add_nonneg hu.1 hv.1, by linarith [hu.2,hv.2]⟩
  have hval : F t = pairKernel s hq f₀ h χ H φ N side Ψ b i j t z z' := by
    unfold F
    rw [clampT_of_mem ht', hΨ.flow_id i t ht', hΨ.flow_id j t ht']; rfl
  have hV : avgV s hq f₀ h χ H φ N side Ψ b i j t z z' =
      τ⁻¹ * ∫ v in (0 : ℝ)..τ, F (t+v) := by
    unfold avgV
    congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    unfold F transKernel
    rw [clampT_of_mem (hsum t ht v hv)]
  have hU (u) (hu : u ∈ Icc 0 (Tst-τ)) :
      avgU s hq f₀ h χ H φ N side Ψ b i j u (Ψ i t u z) (Ψ j t u z') =
      ∫ v in (0 : ℝ)..τ, (1-v/τ)*F (u+v) := by
    unfold avgU
    refine intervalIntegral.integral_congr fun v hv => ?_
    have huv := hsum u hu v hv
    have hcomp (k) (y : Phase d) : Ψ k u (u+v) (Ψ k t u y) = Ψ k t (u+v) y :=
      congrFun (hΨ.flow_comp k t ht' u (hsub hu) (u+v) huv) y
    unfold F transKernel
    rw [clampT_of_mem huv, hcomp, hcomp]
  rw [hV, ← hval]
  exact (triangular_derivative hF hτ t).hasDerivWithinAt.congr hU (hU t ht)

end KineticRiesz.Pro.Class
