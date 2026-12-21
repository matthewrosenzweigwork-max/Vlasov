module

public import KineticRiesz.Pro.ThMainRows
public import KineticRiesz.Impl.LaneE.CriterionHellinger
public import KineticRiesz.LaneG.FailureFcirc
public import KineticRiesz.LaneG.FailureProduct
public import KineticRiesz.LaneG.FailureEnergy
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

open KineticRiesz.Impl.LaneG.Failure

theorem init_iid (hf : IsProbDensity f) : InitCond f (prodLaw f) := by
  have := restore_densMeas_isProb hf
  have he (k n : ℕ) : marg k n (prodLaw f (k+n)) = prodLaw f k :=
    restore_margLE_pi (densMeas f) (Nat.le_add_right k n)
  refine ⟨he 1, fun k _ => ?_⟩
  have : IsProbabilityMeasure (prodLaw f k) := by unfold prodLaw; infer_instance
  simp_rw [he, klDiv_self]
  exact tendsto_const_nhds

theorem iid_energy (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hf : IsProbDensity f) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    VlasovEnergyFinite s f ∧
     Tendsto (fun N => error s (vlasovEnergy s f) (prodLaw f N)) atTop (𝓝 0) := by
  obtain ⟨M, hM, hρ⟩ := spatialDensityL_bdd_of_cc hfc hfs
  refine tendsto_energy_prodLaw ?_ hf hfc.measurable hM (ae_of_all _ hρ)
    (kineticPart_ne_top_of_cc hfc hfs) (logMoment_ne_top_of_cc hfc hfs hf.1)
  rcases hs0.eq_or_lt with h|h
  · exact .inr ⟨h.symm, hd⟩
  exact .inl ⟨h, by linarith⟩

theorem iid_row (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hb : BumpForm q hq f) {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f T Φ)
    (hp : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N => prodLaw f N
      {Z | ε ≤ (N : ℝ≥0∞)⁻¹ * ∑ i, ⨆ t : Icc (0 : ℝ) T,
        edist (particlePath (odeField s 1) T Z t i) (Φ t (Z i))}) atTop (𝓝 0))
    (ht : Tracking (fun N => N) (fun _ => odeField s 1) T (prodLaw f) (fun t => Φ t))
    (hv : q = 0 → TVFixed (fun N => N) (fun _ => odeField s 1) T (prodLaw f)
      (fun t => pushDensity f Φ t)) :
    row s q f T hΦ (fun _ => prodDensity f) := by
  obtain ⟨hf,hfs,hfc⟩ := bump_props hb
  have := restore_densMeas_isProb hf
  have hπ (N : ℕ) : IsProbabilityMeasure (prodLaw f N) := by unfold prodLaw; infer_instance
  have hQ : (fun N => configMeas (prodDensity (N := N) f)) = prodLaw f :=
    funext fun N => (Impl.LaneE.Criterion.prodLaw_eq_withDensity hf N).symm
  unfold row
  have he (N) := congrFun hQ N
  simp only [he]
  refine ⟨?_, init_iid hf, (iid_energy hd hs0 hs hf hfs.continuous hfc).2,
    risk_of_tracking_prob hs0 (char_meas hΦ.flow_continuous) _ hp, ht, fun h => ⟨fun _ => trivial, hv h⟩⟩
  intro N
  have hh := isCcProbDensity_prodDens hf hfs hfc N
  exact ⟨hh.2.2.1, hπ N, prod_symm _ hf, hh.1, hh.2.1⟩

#print axioms iid_row
end KineticRiesz.Pro.ThMain
