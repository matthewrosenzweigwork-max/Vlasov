module
public import KineticRiesz.Pro.CorEqualAlongPlan
public import KineticRiesz.Pro.ThMainReduction
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid
open MeasureTheory Set Filter Topology Metric InformationTheory
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Pro.Class
open KineticRiesz.Pro.ThMain KineticRiesz.Impl.LaneG.Failure KineticRiesz.LaneG
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassPathMeas
variable {d q k : ℕ} {hq : 2*q ≤ d} {s T : ℝ} {f : Phase d → ℝ}
variable {Φ : ℝ → Phase d → Phase d} {I : ℕ → ℕ}

theorem assemble_along (hI : Tendsto I atTop atTop) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ) - 1)
    (f₀ : Phase d → ℝ) (hf₀ : IsRotationAdmissible s q hq f₀)
    (hb : Bumps s q hq f₀) (hr : CommonRows s q hq I)
    :
    ∃ Q : (N : ℕ) → Config d (I N) → ℝ,
      (∀ N, Measurable (Q N) ∧ (∀ Z, 0 ≤ Q N Z) ∧ IsProbabilityMeasure (configMeas (Q N)) ∧
        IsSymmetric (configMeas (Q N))) ∧
      InitAlong I f₀ (fun N => configMeas (Q N)) ∧
      (VlasovEnergyFinite s f₀ → EnergyAlong I s f₀ (fun N => configMeas (Q N))) ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T < rieszTMax s f₀ →
        ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s f₀ T Φ,
          (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
          (∀ N, AEMeasurable (particlePathC (odeField s 1) T) (configMeas (Q N))) ∧
          EqPaths I (fun _ => odeField s 1) T (fun N => configMeas (Q N)) (densMeas f₀)
            (charPathOf hΦ.flow_continuous) ∧
          FixedLabelsLaw I (fun _ => odeField s 1) T (fun N => configMeas (Q N))
            (densMeas f₀) (charPathOf hΦ.flow_continuous) ∧
          Tracking I (fun _ => odeField s 1) T (fun N => configMeas (Q N))
            (fun t => Φ t)) ∧
      (∀ N, LowerSemicontinuous (Q N)) ∧
      (Continuous f₀ → ∀ N, Continuous (Q N)) ∧
      (LocallyLipschitz f₀ → ∀ N, LocallyLipschitz (Q N)) ∧
      (∀ k : ℕ, ContDiff ℝ k f₀ → ∀ N, ContDiff ℝ k (Q N)) ∧
      (∀ (k : ℕ) (η : ℝ≥0), 0 < η → η ≤ 1 → LocHolderCk k η f₀ → ∀ N, LocHolderCk k η (Q N)) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → ∀ N, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Q N)) ∧
      (HasCompactSupport f₀ → ∀ N, HasCompactSupport (Q N)) :=
  by
  obtain ⟨u,a,P,hu,ha,ha1,hat,hle,hP,h1,hk,he,hϕ⟩  := plan_along hd hs0 hs hb hr
  have hf := hf₀.1
  have hμ (n) := (bump_props (hu n)).1
  have hμm (n) := (bump_props (hu n)).2.1.continuous.measurable
  choose w hw hwm hmix hreg using fun n => restored_regular hf₀ (hμ n)
    (bump_props (hu n)).2.1 (bump_props (hu n)).2.2 (ha n) (ha1 n) (hle n)

  let Q := fun n => mix (a n) (P n) (w n)
  have hpp (n) := (hP n).2.1
  have hps (n) := (hP n).2.2.1
  have hpm (n) := (hP n).2.2.2.1.continuous.measurable
  have hpn (n) := (hP n).1
  have hQ (n) : configMeas (Q n) = blend (a n) (configMeas (P n)) (prodLaw (w n) (I n)) :=
    mix_eq (ha n) (ha1 n) (hpm n) (hpn n) (hw n)
  have hQp (n) := mix_props (ha n) (ha1 n) (hpm n) (hpn n) (hps n) (hw n) (hwm n)
  have hQreg (n) := hreg n (I n) (P n) (hpn n) (hP n).2.2.2.1 (hP n).2.2.2.2
  have hμ' (n) := restore_densMeas_isProb (hμ n)
  have hw' (n) := restore_densMeas_isProb (hw n)
  have hw'' (n) : IsProbabilityMeasure (prodLaw (w n) (I n)) := by unfold prodLaw; infer_instance
  have hν := restore_densMeas_isProb hf
  have hbld (n) : blend (a n) (densMeas (u n)) (densMeas (w n)) = densMeas f₀ :=
    (blend_dens (ha n) (ha1 n) (hμm n) (hμ n).1 (hw n).1 (hmix n)).symm
  have hwr (n) : ENNReal.ofReal (1 - a n) • densMeas (w n) ≤ densMeas f₀ := by
    rw [← hbld n]
    exact fun S => le_add_self
  have hi : InitAlong I f₀ (fun n => configMeas (Q n)) := by
    simp_rw [hQ]
    exact init_blend_along (Q := fun n => configMeas (P n)) hμ hw hf ha ha1 hbld hat h1 hk
  refine ⟨Q,hQp,hi,?_,?_,fun n => (hQreg n).1,fun hc n => (hQreg n).2.1 hc,
    fun hl n => (hQreg n).2.2.1 hl,fun k hc n => (hQreg n).2.2.2.1 k hc,
    fun k η hη hη1 hh n => (hQreg n).2.2.2.2.1 k η hη hη1 hh,
    fun hc n => (hQreg n).2.2.2.2.2.1 hc,fun hc n => (hQreg n).2.2.2.2.2.2 hc⟩
  · intro hfin
    exact energy_blend_along hd hs0 hs hf₀ hfin ha1 hat (P := fun n => configMeas (P n))
      (fun n => densMeas (w n)) hwr hQ _ (vlasov_limit hf hμ ha ha1 hat hle hfin) he

  · intro T hT hT'
    obtain ⟨Φ,hΦ,huq,Ψ,hc,hΨ,hclose,hpath,hpr,hpt⟩ := hϕ T hT hT'
    have hp (n) : IsProbabilityMeasure (configMeas (Q n)) := (hQp n).2.2.1
    have hrisk : Tendsto (fun n => risk s (charPathOf hΦ.flow_continuous) (configMeas (Q n)))
        atTop (𝓝 0) := by
      simp_rw [hQ]
      exact risk_transfer_along hI hs0 hT hΦ hμ hc hΨ hpath (P := fun n => configMeas (P n))
        hps h1 hpr ha ha1 hat (fun n => prodLaw (w n) (I n))
    have hsym (n) : IsSymmetric (configMeas (Q n)) := (hQp n).2.2.2
    have hlabel := labels_along hI hs0 (char_meas _) (fun n => configMeas (Q n)) hsym hf hi hrisk
    refine ⟨Φ,hΦ,huq,fun n => Impl.LaneA.ThClassPathMeas.aemeasurable_particlePathC_ode hs0 T _,
      empirical_of_labels_along hI hs0 (char_meas _) _ hsym _ hlabel,hlabel,?_⟩
    have hl := track_transfer_along hI hμ hμm (P := fun n => configMeas (P n)) hps h1 hclose hpt
    have hs' := small_track_along hI hd hs0 hs hf₀ hT hΦ (b := fun n => 1-a n) (fun n => sub_pos.2 (ha1 n))
        (by simpa using hat.const_sub 1) (fun n => densMeas (w n)) hwr
    simp_rw [hQ]
    exact track_blend_along (R := fun n => prodLaw (w n) (I n)) ha1 hl hs'

end KineticRiesz.Pro.EqualGrid
