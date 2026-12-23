module
public import KineticRiesz.Ext.KRObs.Grid
public import KineticRiesz.Ext.KRObs.Smooth
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal
namespace KRObs
open KineticRiesz KineticRiesz.LaneH
variable {d : ℕ}

def scaleA (h : ℝ) (p : Active d) : Active d := (h • p.1,p.2)
def scaleP (h : ℝ) (z : Phase d) : Phase d := (h • z.1,z.2)
def scaleZ (h : ℝ) (z : Duo d) : Duo d := (scaleP h z.1, scaleP h z.2)
def side (V : Bool) (h : ℝ) : ℝ := if V then 1 else h

@[fun_prop] theorem meas_A (h : ℝ) : Measurable (scaleA (d := d) h) := by unfold scaleA; fun_prop
@[fun_prop] theorem meas_P (h : ℝ) : Measurable (scaleP (d := d) h) := by unfold scaleP; fun_prop
@[fun_prop] theorem meas_Z (h : ℝ) : Measurable (scaleZ (d := d) h) := by unfold scaleZ; fun_prop

theorem scaleA_inv {h : ℝ} (hh : h ≠ 0) (p : Active d) : scaleA h (scaleA h⁻¹ p) = p := by
  simp [scaleA,smul_inv_smul₀ hh]
theorem scaleZ_inv {h : ℝ} (hh : h ≠ 0) (z : Duo d) : scaleZ h (scaleZ h⁻¹ z) = z := by
  simp [scaleZ,scaleP,smul_inv_smul₀ hh]
theorem scale_broken (h : ℝ) (p : Active d) :
    scaleZ h (broken 1 p) = broken h (scaleA h p) := by
  simp [scaleZ,scaleP,scaleA,broken,smul_add,mul_smul]

theorem agree_scale {V : Bool} {I : Finset (Fin d)} {z y : Duo d}
    (he : agree V I z y) (h : ℝ) : agree V I (scaleZ h z) (scaleZ h y) := by
  cases V <;> simp only [agree,scaleZ,scaleP,Bool.false_eq_true,↓reduceIte] at he ⊢
  · refine ⟨he.1,he.2.1,fun j hj => ?_,fun j hj => ?_⟩
    · simp only [PiLp.smul_apply,he.2.2.1 _ hj]
    · simp only [PiLp.smul_apply,he.2.2.2 _ hj]
  exact ⟨by rw [he.1], by rw [he.2.1], he.2.2⟩

def addX (C : Pos d) (z : Duo d) : Duo d :=
  ((C+z.1.1,z.1.2),(C+z.2.1,z.2.2))

@[simp] theorem tau_addX (C : Pos d) (z : Duo d) : tau (addX C z) = tau z := by
  have H (x y : Pos d) : lastCoord (x+y) = lastCoord x + lastCoord y := by
    simp [lastCoord,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; split <;> simp
  simp [tau,addX,H]

theorem recover_addX (V : Bool) (I : Finset (Fin d)) (C : Pos d) (z : Duo d) :
    recover V I (addX C z) = (C,0) + recover V I z := by
  simp only [recover,tau_addX]
  cases V
  · simp only [addX,Bool.false_eq_true,↓reduceIte,Prod.mk_add_mk,
      zero_add,Prod.mk.injEq,and_true]
    ext j
    simp only [mix,PiLp.add_apply,PiLp.sub_apply]
    split <;> ring
  simp only [addX,↓reduceIte,Prod.mk_add_mk,zero_add]
  rw [show diff (C+z.1.1) (C+z.2.1) = diff z.1.1 z.2.1 by unfold diff; module]
  simp only [Prod.mk.injEq,and_true]
  unfold half; module

theorem recover_delta (V : Bool) (I : Finset (Fin d)) (p : Active d) (e : Duo d) :
    recover V I (broken 1 p + e) = p + delta V I (p.2,e) := by
  rw [show broken 1 p + e = addX p.1 (broken 1 (0,p.2) + e) by
    rcases e with ⟨⟨_,_⟩,⟨_,_⟩⟩; simp [broken, addX,Prod.mk_add_mk,add_assoc]]
  rw [recover_addX,delta]
  change _ = p + (recover V I _ - (0,p.2))
  conv_rhs => lhs; rw [show p = (p.1,0) + (0,p.2) by simp [Prod.mk_add_mk]]
  abel

end KRObs
