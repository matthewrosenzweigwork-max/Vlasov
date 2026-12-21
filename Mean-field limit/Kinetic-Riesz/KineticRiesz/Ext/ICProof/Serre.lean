module
public import KineticRiesz.Ext.ICSerre.Continuous
public import KineticRiesz.Ext.ICMatrix.Flat
public import KineticRiesz.Ext.ICProof.SmoothedDual
public import KineticRiesz.Ext.ICProof.Fatou

/-! The audited compact-support estimate, on the original space-time coordinates.
The same constant from the continuous case works after regularization.
See the handback for the comparison with Serre's Theorem 2.2. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace KineticRiesz.Pro.IC

theorem serre : KineticRiesz.Crosswalk.IC1Probe.serreIC1Stmt := by
  apply flat_to_serre
  intro d hd
  obtain ⟨C, hC, h⟩ := continuous_serre d hd
  refine ⟨C,hC,?_⟩
  intro A M ha hc hp ht
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
  refine determinant_fatou ha (one_div_pos.mpr hd') (fun k => ?_)
  exact h _ M (smoothMat_cont _ ha) (smoothMat_compact _ hc)
    (smoothMat_psd _ ha hp) (smoothMat_bound ha hc ht _)

#print axioms serre
end KineticRiesz.Pro.IC
