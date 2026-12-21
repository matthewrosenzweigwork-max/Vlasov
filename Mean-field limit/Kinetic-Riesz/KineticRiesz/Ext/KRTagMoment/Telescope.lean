module
public import KineticRiesz.Ext.KRTagMoment.Cost
public import KineticRiesz.Ext.SMean.Telescope
public import KineticRiesz.Ext.SMean.Costs
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct

variable {d N : ℕ} {T : ℝ≥0} {K : Pos d → Pos d} {f : ℝ → Phase d → ℝ}
    {χ : Pos d → ℝ} {Kl : ℕ → Pos d → Pos d}
local notation "I" => Icc (0:ℝ) T

def dShell (K : Pos d → Pos d) (χ : Pos d → ℝ) (f : ℝ → Phase d → ℝ)
    (T : ℝ≥0) (l : ℕ) (t : Icc (0:ℝ) T) :=
  drift (dyadicPiece K χ ((1/2:ℝ)^l)) (f t)

theorem force_averaged {L : Pos d → Pos d} {ρ : Phase d → ℝ}
    (hN : 2 ≤ N) (Z : Config d N) (i : Fin N) :
    Real.sqrt N • errorForce L ρ Z i = averaged i (drift L ρ) Z := by
  rw [errorForce_eq L ρ hN,smul_smul,← div_eq_mul_inv]
  rfl

theorem force_telescope (hχ : IsRadialCutoff χ) {lo hi : ℕ} (hl : lo ≤ hi)
    {ρ : Phase d → ℝ} (hint : ∀ x, Integrable (fun p : Phase d => ρ p • K (x-p.1)))
    (Kl : ℕ → Pos d → Pos d) (hN : 2 ≤ N) (Z : Config d N) (i : Fin N) :
    Real.sqrt N • errorForce K ρ Z i - Real.sqrt N • errorForce (Kl lo) ρ Z i -
      ∑ l ∈ Finset.Ico lo hi, averaged i (drift (dyadicPiece K χ ((1/2:ℝ)^l)) ρ) Z =
      averaged i (fun x y => drift (truncated K χ lo) ρ x y - drift (Kl lo) ρ x y) Z +
        averaged i (drift (short K χ hi) ρ) Z := by
  rw [force_averaged hN,force_averaged hN]
  simp only [averaged,← Finset.smul_sum,← smul_sub,← smul_add]
  rw [Finset.sum_comm (s:=Finset.Ico lo hi), ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [drift_telescope hχ hint Kl hl]
  abel
#print axioms force_telescope
end KineticRiesz.Pro.Tagged
