module
public import KineticRiesz.Ext.KRFluct.Paths
public import KineticRiesz.Ext.KRTight.IID

/-! Fixed-time tightness under the product measure, manuscript lines 3346–3362. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct
variable {d : ℕ} {q : ℝ} {T : ℝ≥0}

local instance : MeasurableSpace (Hq d q) := borel _
local instance : BorelSpace (Hq d q) := ⟨rfl⟩

theorem iid_eta_tight (hq : (d:ℝ) < q) (t : Icc (0:ℝ) T) (f : ℝ → Phase d → ℝ)
    [IsProbabilityMeasure (densMeas (f t))] :
    IsTightMeasureSet (Set.range (fun N => (prodLaw (f t) N).map (eta hq f N t))) := by
  let g := fun z => atom hq z - mean hq (f t)
  have hg : StronglyMeasurable g :=
    ((atom_cont hq).sub continuous_const).stronglyMeasurable
  have hb (z : Phase d) : ‖g z‖ ≤ ‖atom hq 0‖ + ‖mean hq (f t)‖ :=
    (norm_sub_le _ _).trans (add_le_add_left (norm_atom hq z).le _)
  have h0 : (∫ z, g z ∂densMeas (f t)) = 0 := by
    dsimp only [g]
    rw [integral_sub (integrable_atom hq _) (integrable_const _), integral_const,
      probReal_univ, one_smul, mean, sub_self]
  change IsTightMeasureSet (Set.range fun N => (Measure.pi (fun _ : Fin N => densMeas (f t))).map (centeredSum g N))
  exact centeredSum_tight (densMeas (f t)) hg hb h0

#print axioms iid_eta_tight
end KineticRiesz.Pro.Fluct
