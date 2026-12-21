module
public import KineticRiesz.Ext.KRCycles.Bridge
public import KineticRiesz.Ext.KRObs.Grid
public import KineticRiesz.LaneG.FailureAssemblyEnergy
set_option autoImplicit false
public section
noncomputable section
namespace KRCycles
open KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
  KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Pro.Round
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
variable {d : ℕ} {δ : FailData d} {s : ℝ}
open KineticRiesz.LaneH KineticRiesz.Impl.LaneG.Round

theorem terminal (hd : 2 ≤ d) (hδ : IsFailData d s δ)
    (lam α a b p : ℝ) (hα : 0 < α) (hp : 0 ≤ p) (hp' : p < 1)
    (allowed : ℕ → (n : ℕ) → (Fin n → Param d) → Prop)
    (X : ℕ → (n : ℕ) → (Fin n → Param d) → Config d (2*n))
    (hpos : ∀ᶠ j in atTop, ∀ᶠ n in atTop,
       Measure.pi (fun _ : Fin n => params δ j) {ω | allowed j n ω} ≠ 0)
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ (V o : Bool) I,
       let D := KRObs.obs V I (if V then (((2*n:ℕ):ℝ)^(α-b))/a else (((2*n:ℕ):ℝ)^(-b))/a)
       let P := (densMeas (failF δ s)).map D
       ∃ J, J ≤ pairs δ j o (stepH α (2*n)) D ∧
         J ≤ ENNReal.ofReal (((2*n : ℕ) : ℝ)^p) • P.prod P ∧
         ((endpointLaw s lam α (roundCentralLaw (params δ j) (allowed j n) (X j n)) o).map
            fun x i => D (x i)) ≤ ENNReal.ofReal (Real.exp (ε * (2*n : ℕ))) •
              (Measure.pi (fun _ : Fin n => J)).map pack) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ I,
      let Q := roundLawGen s lam α (params δ j) (allowed j n) (X j n)
      observedEntropy (roundX I ((((2*n:ℕ) : ℝ) ^ (-b)) / a)) Q (failF δ s) ≤
        ENNReal.ofReal (ε * (2*n:ℕ)) ∧
      observedEntropy (roundV I ((((2*n:ℕ) : ℝ) ^ (α-b)) / a)) Q (failF δ s) ≤
        ENNReal.ofReal (ε * (2*n:ℕ)) := by
  intro ε hε
  have hq : 0 < ε / 4 := by positivity
  filter_upwards [hpos, hbound _ hq, marg_pair hd hδ hq hα] with j hj hb hm
  have := params_prob hd hδ j
  filter_upwards [hj, hb, hm, entropy_rate hq hp', eventually_ge_atTop 1] with n hn h hn' hr hn1 I
  let D := fun V => KRObs.obs V I
    (if V then (((2*n:ℕ):ℝ)^(α-b))/a else (((2*n:ℕ):ℝ)^(-b))/a)
  have ht (V : Bool) :
      observedEntropy (D V) (roundLawGen s lam α (params δ j) (allowed j n) (X j n))
        (failF δ s) ≤ ENNReal.ofReal (ε * (2*n:ℕ)) := by
    have m : Measurable (D V) := KRObs.measurable_obs _ _ _
    rw [show ε = 4 * (ε / 4) by ring]
    refine roundLaw_obs _ _ _ _ _ _ hn (isProbDensity_of_isCcProbDensity
      (isCcProbDensity_failF hd hδ)) m hq hp hn1 hr ?_
    intro o
    have := prob_active hd hδ j o
    obtain ⟨J,hJ,hD,hQ⟩ := h V o I
    refine ⟨J, ⟨?_, hD, ?_⟩,hQ⟩
    · refine (hJ univ).trans ?_
      unfold pairs
      rw [Measure.map_apply ((m.prodMap m).comp (KRObs.measurable_broken _)) MeasurableSet.univ,
        preimage_univ, measure_univ]
    · exact (add_le_add (Measure.map_mono hJ measurable_fst)
        (Measure.map_mono hJ measurable_snd)).trans (hn' o _ m)
  exact ⟨ht false, ht true⟩
end KRCycles
end
