module

public import KineticRiesz.Pro.ThMainSingle
public import KineticRiesz.Pro.CutRow

/-! The above-Coulomb approximating sequence, including path laws and total variation. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF

variable {d q : ℕ}

theorem bumps_above {s : ℝ} (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2*q ≤ d) (hp : 2 ≤ d - q)
    {f₀ : Phase d → ℝ} (hf : IsRotationAdmissible s q hq f₀)
    (horb : orbitExcess d q s < 1 / 4) (hgt : (d : ℝ) - 2 < s) :
    Bumps s q hq f₀ :=
  bumps_of_rows hd hs0 hs hf hgt
    (fun hT hε => Impl.LaneE.C4.single_bump hd hs0 hs hq hp hf horb hgt hT hε)

#print axioms bumps_above
end KineticRiesz.Pro.ThMain
