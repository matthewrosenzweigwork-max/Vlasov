module

public import KineticRiesz.Ext.KRDJFlow.Trunc
public import KineticRiesz.Impl.LaneE.CriterionMeas

/-! A countable open cover of the survivor set by strictly separated
truncated flows. The trajectory is identified with the given particlePath
using the checked uniqueness result. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped NNReal
namespace KineticRiesz.Pro.DJ
open KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ}


theorem safe_solution (c : ℝ) {R : ℝ} (hR : 0 < R) {K : Pos d → Pos d}
    (X : GlobalFlow (pairField (N := N) c (truncK R K))) {T : ℝ} {z : Config d N}
    (hz : z ∈ X.safe R T) :
    IsCFSolution (pairField c K) T z (fun t => X.X t z) :=
  isCFSolution_of_flow_sep c hR K (X.zero z) (fun t _ => (X.deriv z t).hasDerivWithinAt)
    (fun t ht i j hij => (hz t ht i j hij).le)

theorem particlePath_eq_safe (c : ℝ) {R : ℝ} (hR : 0 < R) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hKb : KernelBounds s CK K) (hs : 0 ≤ s)
    (X : GlobalFlow (pairField (N := N) c (truncK R K))) {T : ℝ} {z : Config d N}
    (hz : z ∈ X.safe R T) (t : Icc (0:ℝ) T) :
    particlePath (pairField c K) T z t = X.X t z :=
  particlePath_eq_of_isCFSolution c hK2 hKb hs (safe_solution c hR X hz) t

theorem survival_eq_iUnion (c : ℝ) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hKb : KernelBounds s CK K) (hs : 0 ≤ s)
    (X : ∀ n : ℕ, GlobalFlow (pairField (N := N) c (truncK ((n:ℝ)+1) K))) (T : ℝ) :
    {z | SurvivesOn (pairField c K) T z} = ⋃ n : ℕ, (X n).safe ((n:ℝ)+1) T := by
  ext z
  constructor
  · rintro ⟨Z,hZ⟩
    obtain ⟨R,hR,hsep⟩ := IsCFSolution.exists_isSep hZ
    obtain ⟨n,hn⟩ := exists_nat_gt R
    let r := (n:ℝ) + 1
    have hr : R < r := by unfold r; linarith
    have hr1 := hR.trans hr.le
    have hr0 := zero_lt_one.trans_le hr1
    obtain ⟨_,hL₀⟩ := exists_lipschitz_truncK hK2 hKb hs hr1
    obtain ⟨_,hL⟩ := pairField_truncK_lipschitz (N := N) c hL₀
    have hEq : EqOn Z (fun t => (X n).X t z) (Icc 0 T) :=
      flow_eqOn_of_isCFSolution c hr0 hL ((X n).zero z)
        (fun t _ => ((X n).deriv z t).continuousAt.continuousWithinAt)
        (fun t _ => ((X n).deriv z t).hasDerivWithinAt) hZ
        (fun t ht => IsSep.mono (zero_le_one.trans hR) hr.le (hsep t ht))
    refine mem_iUnion.mpr ⟨n,fun t ht => ?_⟩
    change (X n).X t z ∈ sepZone r
    rw [← show Z t = (X n).X t z from hEq ht]
    intro i j hij
    have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr (hZ.2.1 t ht i j hij))
    exact (hsep t ht i j hij).trans_lt (mul_lt_mul_of_pos_right hr hpos)
  · intro hz
    obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    exact ⟨_,safe_solution c (by positivity : (0:ℝ) < (n:ℝ)+1) (X n) hn⟩

#print axioms particlePath_eq_safe
#print axioms survival_eq_iUnion
end KineticRiesz.Pro.DJ
