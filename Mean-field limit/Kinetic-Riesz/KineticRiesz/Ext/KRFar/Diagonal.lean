module
public import KineticRiesz.Ext.KRTight.OnePair
public import KineticRiesz.Ext.KRTight.CutFinite
public import KineticRiesz.Ext.KRTag.Impulse
public import KineticRiesz.Ext.KRTag.Observe
public import KineticRiesz.Ext.KRFluct.Transfer
public import KineticRiesz.Ext.KRFluct.Param
public import KineticRiesz.Frozen.LaneE.IsSmoothTruncation
public import KineticRiesz.Frozen.LaneE.IsPhaseCutoff

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged.FarField
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct

variable {d k m N : ℕ} {T : ℝ≥0} {K A : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {ψ : Phase d → ℝ} {R C : ℝ}

/-- If every simultaneous diverging choice of radii works, the radius may be
chosen before the number of particles. -/
theorem diagonal {p : ℝ → ℕ → Prop}
    (h : ∀ r : ℕ → ℝ, Tendsto r atTop atTop → ∀ᶠ n in atTop, p (r n) n) :
    ∀ᶠ R in atTop, ∀ᶠ n in atTop, p R n := by
  by_contra he
  simp only [eventually_atTop, not_exists, not_forall] at he
  choose R hr hb using fun j : ℕ => he j
  choose N hn hbad using hb
  let k : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (N 0 0) (fun j m => N (j+1) (m+1))
  have ke : ∀ j, k (j+1) = N (j+1) (k j+1) := fun _ => rfl
  have hk : StrictMono k := strictMono_nat_of_lt_succ fun j => by
    rw [ke]
    exact hn _ _
  have hkbad (j) : ¬p (R j) (k j) := by
    cases j with
    | zero => exact hbad 0 0
    | succ j => rw [ke]; exact hbad _ _
  classical
  let r (n : ℕ) : ℝ := @dite ℝ (∃ j : ℕ, k j = n) (Classical.propDecidable _) (fun hx => R hx.choose) (fun _ => (n:ℝ))
  have heq (j) : r (k j) = R j := by
    have hj : ∃ i, k i = k j := ⟨j,rfl⟩
    unfold r
    rw [dite_eq_left hj,hk.injective hj.choose_spec]
  have ht : Tendsto r atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    obtain ⟨j,hj⟩ := exists_nat_gt a
    filter_upwards [eventually_ge_atTop (k j),eventually_ge_atTop j] with n hn hn'
    unfold r
    split
    · rename_i hx
      have hle : j ≤ hx.choose := hk.le_iff_le.mp (hx.choose_spec.symm ▸ hn)
      exact (hj.le.trans (by exact_mod_cast hle : (j:ℝ) ≤ hx.choose)).trans (hr _)
    · exact hj.le.trans (by exact_mod_cast hn')
  obtain ⟨j,hj⟩ := (hk.tendsto_atTop.eventually (h r ht)).exists
  rw [heq] at hj
  exact hkbad j hj

#print axioms diagonal
end KineticRiesz.Pro.Tagged.FarField

