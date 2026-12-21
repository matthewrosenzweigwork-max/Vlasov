module
public import KineticRiesz.Ext.KRRec.EnergyRate
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Recovery
variable {d N : ℕ}

open KineticRiesz.Impl.LaneG.Perturb KineticRiesz.LaneG
variable {s h ℓ c S δ lam : ℝ} {n : ℕ}

open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.Round
open InformationTheory ProbabilityTheory Real
variable {a b η R r : ℝ} {D : FailData d}
variable {B K F L U V : ℝ} {Q : Fin n → Param d} {W : Fin n → ℝ → Config d 2}
    {x : ℝ → Config d (2*n)}
    {X : (Fin n → Param d) → Config d (2*n)}
    {j : ℕ}


variable {u W₀ : ℝ} {E : ℕ → ℕ → ℝ}
    {Y : ℕ → (n : ℕ) → (Fin n → Param d) → Config d (2*n)}
    {P : ℕ → (n : ℕ) → Measure (Config d (2*n))}

theorem Setup.hT (T : Setup D s lam a b c η u E V W₀ R r K U Y) {φ : Pos d → ℝ} {L : ℝ≥0}
    (hφb : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (hφS : ∀ x, φ x + φ (srcS d x) ≤ 1)
    (hL : LipschitzWith L φ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      (∀ᵐ Z ∂(raw D s lam a b c u E V W₀ Y j n), SurvivesUniquelyOn (odeField s lam) 1 Z) ∧
      AEMeasurable (fun Z => particlePath (odeField s lam) 1 Z timeOne) (raw D s lam a b c u E V W₀ Y j n) ∧
      ∀ i : Fin (2*n), ∫ Z, φ ((particlePath (odeField s lam) 1 Z timeOne) i).1
        ∂(raw D s lam a b c u E V W₀ Y j n) ≤ 1/2 + ε := by
  intro ε hε
  filter_upwards [T.central_data] with j hj
  have hv := energy_rate T.H T.hlam T.hr T.hR (r/2 + (D.ρP + U)) L
  filter_upwards [hj,hv.eventually (ge_mem_nhds hε),T.ht,eventually_gt_atTop 0] with n hn he ht hn'
  obtain ⟨hp,hb⟩ := hn
  obtain ⟨h1,h2,h3⟩ := time_bound_eqTwoLaw T.H.hs (Or.inl ⟨T.H.hs,T.H.hsd⟩) T.hlam ht.hh.le
    (by omega : 0 < 2*n) _ hb hφb hφS hL
  exact ⟨h1,h2,fun i => (h3 i).trans (add_le_add_right he _)⟩

#print axioms Setup.hT

end KineticRiesz.Pro.Round.Recovery
