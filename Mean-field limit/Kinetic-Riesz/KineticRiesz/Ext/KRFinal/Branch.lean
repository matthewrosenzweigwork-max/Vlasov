module
public import KineticRiesz.Ext.KRFinal.Cells
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Round
open MeasureTheory Set Metric Filter Topology KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal
variable {d : ℕ}
open KineticRiesz.LaneH
open KRCycles KineticRiesz.Impl.LaneG.Round
variable {n : ℕ}

variable {δ : FailData d} {s a b c u V R lam : ℝ} {j : ℕ}

def deviation (s lam a : ℝ) (o : Bool) (X : (Fin n → Param d) → Config d (2*n))
    (q : Fin n → Param d) (i : Fin n) : KRObs.Duo d :=
  KRObs.err (stepH a (2*n)) ((coord o (q i)).1) (output s lam a o X q i)

def spread (a : ℝ) (o : Bool) (q q' : Fin n → Param d) : ℝ :=
  dist (KRObs.normalize (stepH a (2*n)) (coords o q).1)
    (KRObs.normalize (stepH a (2*n)) (coords o q').1)

structure Precise (s lam a R σ L₀ : ℝ) (o : Bool)
    (X : (Fin n → Param d) → Config d (2*n)) (S : Set (Fin n → Param d)) : Prop where
  box : ∀ q ∈ S, ∀ i, within (q i) o (stepH a (2*n)) R
  size : ∀ q ∈ S, ∀ i, ‖deviation s lam a o X q i‖ ≤ σ
  diff : ∀ q ∈ S, ∀ q' ∈ S, (coords o q).2 = (coords o q').2 → ∀ i,
    dist (deviation s lam a o X q i) (deviation s lam a o X q' i) ≤ L₀ * spread a o q q'

theorem controlled (hd : 2 ≤ d) (hδ : IsFailData d s δ)
    (hs : 0 < s ∧ s < d) (hl : 0 < lam)
    {o W : Bool} {I : Finset (Fin d)} {H η σ : ℝ} {K : Set (KRObs.Active d)}
    (hB : Barrier δ s j o W I H K η)
    (hh : 0 < stepH a (2*n)) (hh1 : stepH a (2*n) ≤ 1)
    (hu : 0 < width u a b (2*n) W) (hσ : 0 < σ) (hη : σ ≤ η)
    {E : ℕ → ℝ} (he : E (2*n) = H * σ)
    {X : (Fin n → Param d) → Config d (2*n)} (hm : Measurable X)
    (hx : Precise s lam a R σ η o X (event δ j a b c u E V R n)) :
    let S := event δ j a b c u E V R n
    KRObs.outcome (Measure.pi (fun _ : Fin n => remLaw δ)) W I (activeWeight δ j o) K
      (budget j) (stepH a (2*n)) (width u a b (2*n) W) (coords o '' S)
        (output s lam a o X ∘ back o) := by
  intro S
  have := rem_prob hd hδ
  have hmS : MeasurableSet S := event_meas hd hδ j n
  have hcore : ∀ q ∈ S, ∀ i, q i ∈ core δ j := fun q hq i => (hq.1 i).1
  refine hB.run _ hh hh1 hu hσ hη (measurable_image hd hδ j o hmS hcore)
    ((output_meas hs hl a o hm).comp (measurable_back _)) ?_ ?_ ?_ ?_
  · rintro _ ⟨q,hq,rfl⟩ i
    exact ⟨q i,hcore _ hq i,rfl⟩
  · rintro _ ⟨q,hq,rfl⟩ i
    rw [← he]
    exact cleared (hq.1 i) (hx.box q hq i) W hh
  · rintro _ ⟨q,hq,rfl⟩ i
    rw [Function.comp_apply,back_coords _ (hcore q hq)]
    exact hx.size q hq i
  rintro _ ⟨q,hq,rfl⟩ _ ⟨q',hq',rfl⟩ e i
  rw [Function.comp_apply,Function.comp_apply,back_coords _ (hcore q hq),back_coords _ (hcore q' hq')]
  exact hx.diff q hq q' hq' e i
end KineticRiesz.Pro.Round
