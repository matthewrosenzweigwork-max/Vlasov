module
public import KineticRiesz.Ext.KRCycles.Branch
public import KineticRiesz.Ext.KRObs.JitterMain
set_option autoImplicit false
public section
noncomputable section
namespace KRCycles
open KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneH KRObs
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Pro.Round KineticRiesz.Impl.LaneG.Round
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
variable {d : ℕ} {δ : FailData d} {s : ℝ}

theorem both (hd : 2 ≤ d) (hδ : IsFailData d s δ)
    (lam α a b : ℝ) (hα : 0 < α) (ha : 0 < a) (hb : α < b)
    (hp : α + ((d:ℝ)-1)*b < 1)
    (allowed : ℕ → (n : ℕ) → (Fin n → Param d) → Prop)
    (X : ℕ → (n : ℕ) → (Fin n → Param d) → Config d (2*n))
    (hpos : ∀ᶠ j in atTop, ∀ᶠ n in atTop,
       Measure.pi (fun _ : Fin n => params δ j) {ω | allowed j n ω} ≠ 0)
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ (o V : Bool) (I : Finset (Fin d)),
       ∃ K : Set (KRObs.Active d), IsCompact K ∧
        (∀ x ∈ K, (KRObs.axial x.2 ∧ KRObs.signOK (KRObs.broken 1 x)) ∧
          (ContinuousAt (activeWeight δ j o) x ∧ 0 < activeWeight δ j o x) ∧
          0 < failF δ s (KRObs.broken 0 x).1 ∧ 0 < failF δ s (KRObs.broken 0 x).2) ∧
        ∀ᶠ n in atTop,
         let u := width a α b (2*n) V
         let J := KRObs.J V I u (stepH α (2*n)) (activeLaw δ j o) K
         ((endpointLaw s lam α (roundCentralLaw (params δ j) (allowed j n) (X j n)) o).map
            fun x i => KRObs.obs V I u (x i)) ≤ ENNReal.ofReal (Real.exp (ε * (2*n : ℕ))) •
              (Measure.pi (fun _ : Fin n => J)).map pack) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ I,
      let Q := roundLawGen s lam α (params δ j) (allowed j n) (X j n)
      observedEntropy (roundX I ((((2*n:ℕ) : ℝ) ^ (-b)) / a)) Q (failF δ s) ≤
        ENNReal.ofReal (ε * (2*n:ℕ)) ∧
      observedEntropy (roundV I ((((2*n:ℕ) : ℝ) ^ (α-b)) / a)) Q (failF δ s) ≤
        ENNReal.ofReal (ε * (2*n:ℕ)) := by
  have h0 : 0 < (d:ℝ)-1 := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨p,hp₁,hp₂⟩ := exists_between hp
  have hp₀ := (add_pos hα (mul_pos h0 (hα.trans hb))).trans hp₁
  refine terminal hd hδ lam α a b p hα hp₀.le hp₂ allowed X hpos ?_
  intro ε hε
  filter_upwards [hbound ε hε] with j hj
  refine eventually_all.mpr fun V => eventually_all.mpr fun o => eventually_all.mpr fun I => ?_
  obtain ⟨K,hK,hx,h⟩ := hj o V I
  have H := actual_dom hd hδ hα ha hb hp₁ (j := j) (o := o) V I hK (fun x hk => (hx x hk).2)
    (KRObs.jitter_volume hd V I hK (fun x hk => (hx x hk).1))
  filter_upwards [H,h] with n hn hB
  let u := width a α b (2*n) V
  refine ⟨KRObs.J V I u (stepH α (2*n)) (activeLaw δ j o) K, ?_, hn, hB⟩
  exact Measure.map_mono Measure.restrict_le_self
    ((KRObs.measurable_observe V I u).comp (KRObs.measurable_broken _))

end KRCycles
end
