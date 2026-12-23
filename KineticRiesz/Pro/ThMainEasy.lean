module

public import KineticRiesz.Pro.ThMainSelect
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

open KineticRiesz.Impl.LaneE
variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

theorem bumps_easy (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ) - 1)
    (hf : IsRotationAdmissible s q hq f) (hsq : s ≤ (d:ℝ) - 2 ∨ q = 0) :
    Bumps s q hq f := by
  obtain ⟨g, v, hgv⟩ := X5a.x5a_approx hq hf
  obtain ⟨u, hgu, hpb⟩ := C4.c4_cut_seq hq hf hsq g v hgv
  obtain ⟨-, hgf, -, -, -, hu, -, hmass, -⟩ := id hgu
  let μ (j : ℕ) := fun z => u j z / ∫ z, u j z
  have hb (j) : BumpForm q hq (μ j) := (hpb j).2
  have hp (j) := bump_props (hb j)
  have hle (j) : ∀ᵐ z, (∫ x, u j x) * μ j z ≤ f z := by
    filter_upwards [hgf] with z hz
    rw [show μ j z = _ from rfl, mul_div_cancel₀ _ (hpb j).1.ne', ← hz]
    exact (hu j).2.2.2.2 z
  obtain ⟨a, ha, ha1, ht, h⟩ := shrink (fun j => (hpb j).1) hmass (fun j => (hp j).1) hle
  refine ⟨μ,a,hb,ha,ha1,ht,h,?_⟩
  intro T _ hT
  obtain ⟨Φ,hΦ,huq,Ψ,hc,hsol,hpath,htv⟩ :=
    X5s.x5_preCutoff hd hs0 hs hq hf g u hgu T hT
  refine ⟨Φ,hΦ,huq,Ψ,hc,hsol.mono fun _ hj => hj.1,?_,hpath,htv⟩
  obtain ⟨-, -, -, -, hconv, -, -⟩ :=
    X5c.x5c_applimit hd hs0 hs hq hf g u hgu T Φ hΦ Ψ hc (by
      filter_upwards [hsol, X5s.x5s_lifespan hd hs0 hs hq hf g u hgu T Φ hΦ] with j hj hl
      obtain ⟨A,hA,⟨L,hL⟩,-⟩ := X5s.exists_good hs0 (by linarith : s+1 < d)
        (hp j).1.1 (hp j).2.2 hl
      refine ⟨hj.1,L,fun t ht => ?_⟩
      specialize hL t ht
      unfold pushDensity at hL
      rw [hj.2.1 _ hA t ht] at hL
      exact hL)
  intro ε hε
  filter_upwards [hconv ε hε] with j hj using fun t ht z _ => hj t ht z

