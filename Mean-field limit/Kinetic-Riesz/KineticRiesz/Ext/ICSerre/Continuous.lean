module
public import KineticRiesz.Ext.ICSerre.Packed
public import KineticRiesz.Ext.ICPack.Packing

/-! Continuous compactly supported positive semidefinite matrix fields. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal ContDiff Function
namespace KineticRiesz.Pro.IC

theorem continuous_serre (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (A : EuclideanSpace ℝ (Fin (d+1)) → Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (M : ℝ),
      Continuous A → HasCompactSupport A → (∀ p, (A p).PosSemidef) → testBound A M →
      (∫⁻ p, ENNReal.ofReal ((A p).det ^ ((1 : ℝ)/d))) ≤
        ENNReal.ofReal (C * M ^ (1 + (1 : ℝ)/d)) := by
  let X := EuclideanSpace ℝ (Fin (d+1))
  let V := volume.real (ball (0:X) 1)
  let H := volume.real (ball (0:X) (1/8))
  have hV : 0 ≤ V := measureReal_nonneg
  have hH : 0 ≤ H := measureReal_nonneg
  refine ⟨2 * V * (16/H) ^ (1 + 1/(d:ℝ)), by positivity, ?_⟩
  intro A M hA hs hp h
  by_contra! hh
  obtain ⟨a,_,hlt,hgt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hh
  have ha : 0 < a := ENNReal.ofReal_pos.mp (bot_le.trans_lt hlt)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (Nat.lt_of_succ_le hd)
  obtain ⟨ι,hι,hι',x,r,T,hr,hdet,hc,hdisj,hbig⟩ :=
    ic_packing (fun _ hA hd => ic_factor hA hd) A hA hp
      (by positivity : 0 < (1:ℝ)/d) ha hgt
  have hsmall := ic_packed_bound hd hA hs hp h x r T hr hdet hc hdisj
  exact (not_lt.mpr hsmall) (((ENNReal.ofReal_lt_ofReal_iff ha).mp hlt).trans hbig)

#check continuous_serre
#print axioms continuous_serre
end KineticRiesz.Pro.IC
