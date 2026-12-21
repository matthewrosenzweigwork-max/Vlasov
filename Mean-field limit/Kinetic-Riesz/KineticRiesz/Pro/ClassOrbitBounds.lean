module

public import KineticRiesz.Pro.ClassOrbit
public import KineticRiesz.Impl.LaneF.DyadicMeans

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

theorem movePair_bound (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i j : Fin n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst)
    {F : ℝ × Phase d × Phase d → ℝ} (hF : Continuous F)
    {w : ℝ → ℝ} (hw : Continuous w) (τ : ℝ) :
    ∃ C : ℝ, ∀ z, compDens f₀ Ψ i t z ≠ 0 → ∀ z', compDens f₀ Ψ j t z' ≠ 0 →
      ∀ u ∈ Ioc 0 τ, ‖w u * F (movePair Tst t Ψ i j (u,z,z'))‖ ≤ C := by
  obtain ⟨_,R,hreg⟩ := hΨ.regular
  have hcomp := (isCompact_Icc (a := (0 : ℝ)) (b := Tst)).prod
    ((isCompact_closedBall (0 : Phase d) R).prod (isCompact_closedBall (0 : Phase d) R))
  have hc : Continuous (fun p : ℝ × ℝ × Phase d × Phase d => w p.1 * F p.2) := by fun_prop
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := 0) (b := τ)).prod hcomp).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨C, fun _ hz _ hz' u hu => hC (u,_) ⟨Ioc_subset_Icc_self hu,
    movePair_mem hΨ i j ht (fun k v hv => (hreg k v hv).2.2) hz hz' u⟩⟩

theorem comp_aene (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i : Fin n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Tst) :
    ∀ᵐ z ∂densMeas (compDens f₀ Ψ i t), compDens f₀ Ψ i t z ≠ 0 := by
  obtain ⟨_,_,hreg⟩ := hΨ.regular
  exact ae_densMeas_of (hreg i t ht).1.continuous.measurable (fun _ hx => hx)

end KineticRiesz.Pro.Class
