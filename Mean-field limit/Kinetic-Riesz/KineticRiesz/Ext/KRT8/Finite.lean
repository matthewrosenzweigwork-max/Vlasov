module
public import KineticRiesz.Ext.KRT8.Tag

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.T8

open KineticRiesz.Fluct
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}

/-- Simultaneous convergence in measure of finitely many responses. No independence
between coordinates is required. This includes the empty family. -/
theorem responses_tendsto {A B E : Type} [NormedAddCommGroup B] [NormedAddCommGroup E]
    (R : A → B → E) {C : ℝ} (hc : 0 ≤ C)
    (hR : ∀ a x y, ‖R a x - R a y‖ ≤ C * ‖x-y‖)
    (Z : Ω → Fin k → A) {X : ℕ → Ω → Fin k → B} {Y : Ω → Fin k → B}
    (ht : ∀ i, TendstoInMeasure P (fun n ω => X n ω i) atTop (fun ω => Y ω i)) :
    TendstoInMeasure P (fun n ω i => R (Z ω i) (X n ω i)) atTop
      (fun ω i => R (Z ω i) (Y ω i)) := by
  refine tendstoInMeasure_iff_norm.mpr fun ε hε => ?_
  let δ := (ε/2)/(C+1)
  have hd : 0 < δ := by unfold δ; positivity
  let H (i : Fin k) (n : ℕ) := {ω | δ ≤ ‖X n ω i - Y ω i‖}
  have h (i : Fin k) : Tendsto (fun n => P (H i n)) atTop (𝓝 0) :=
    tendstoInMeasure_iff_norm.mp (ht i) δ hd
  have hu : Tendsto (fun n => ∑ i, P (H i n)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun i _ => h i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => bot_le) fun n => ?_
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le P fun i => H i n)
  intro ω hω
  by_contra hω'
  change ε ≤ ‖(fun i => R (Z ω i) (X n ω i)) - fun i => R (Z ω i) (Y ω i)‖ at hω
  refine (not_le_of_gt (show ε / 2 < ε by linarith))
    (hω.trans ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_))
  have hδ : ‖X n ω i - Y ω i‖ < δ :=
    lt_of_not_ge fun hle => hω' (mem_iUnion.mpr ⟨i, hle⟩)
  refine (hR (Z ω i) _ _).trans ((mul_le_mul_of_nonneg_left hδ.le hc).trans ?_)
  unfold δ
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith


#print axioms responses_tendsto
end KineticRiesz.Pro.T8
