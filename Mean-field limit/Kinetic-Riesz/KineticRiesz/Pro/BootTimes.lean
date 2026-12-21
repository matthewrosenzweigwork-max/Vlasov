module
public import KineticRiesz.Pro.BootInputs

/-! # Fields, positions and support on the full integration interval
The velocity and position derivatives in the integral equation are measured
in the phase product norm. The coupling threshold is chosen after both the
density bootstrap constant and the constant in the variation formula. -/

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Packet
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
open KineticRiesz.Impl.LaneH.Packet KineticRiesz.Impl.LaneN.Packet
open KineticRiesz.Impl.LaneH.RemStab KineticRiesz.Impl.LaneH.G4b
open KineticRiesz.Impl.LaneD.SpatialDecay

variable {d : ℕ} {s κ T : ℝ} {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ}

variable {m : ℕ} {δ : ℝ}

theorem integration_interval (hm : 8 ≤ m) (hs : 0 < s ∧ s < d) (hδs : δ < s)
    (hc : HasCompactSupport f₀) (M : ℝ) (hM : 0 < M) :
    ∃ N R : ℝ, 0 ≤ N ∧ ∀ c > 0, ∀ᶠ k in 𝓝[>] (0 : ℝ),
      0 < k ∧ |k| * N / (s-δ) ≤ c ∧
      ∀ T > 0, ∀ f Φ, IsSmoothRieszSol s k f₀ 0 T f → IsSmoothCharFlow s k f 0 T Φ →
      ∀ t ∈ Icc 0 T, 1 < t → (∀ r ∈ Icc 0 t, CkB m (M*(1+r)^δ) (confDensity f r)) →
      (∀ u ∈ Icc 0 (t/(1+t)), CkB (m-1) (N*(1-u)^(-δ)) (confE s f u)) ∧
      (∀ u ∈ Icc 0 (t/(1+t)), ∀ (p : Phase d) (i : ℕ), 1 ≤ i → i ≤ m - 1 →
        ‖iteratedFDeriv ℝ i (shearedY Φ u) p‖ ≤ 3) ∧
      (∀ u ∈ Ico 0 (t/(1+t)), ∃ q : Phase d → ℝ, ContDiff ℝ ∞ q ∧
        (∀ a b : ℕ, ∃ D : ℝ, ∀ z : Phase d, ‖z‖ ^ b * ‖iteratedFDeriv ℝ a q z‖ ≤ D) ∧
        CkB m (M * (1-u)^(-δ)) (spatialDensity q) ∧
        tsupport (spatialDensity q) ⊆ closedBall 0 R ∧
        confE s f u = rieszFieldSmooth s q) := by
  obtain ⟨R,D,_,hD,hsup⟩ := uniform_support_of_boot hs hδs (show 2 ≤ m by omega) hc
  obtain ⟨k₁,hk₁,hsup'⟩ := hsup M hM
  obtain ⟨k₂,hk₂,hsmall⟩ := packet_small_interval d m s δ (D*M) hs hδs 1 zero_lt_one
  refine ⟨D*M,R,by positivity,?_⟩
  intro c hcp
  have hd := sub_pos.2 hδs
  have hk₃ : 0 < c * (s-δ) / (D*M+1) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hk₁,Ioo_mem_nhdsGT hk₂,Ioo_mem_nhdsGT hk₃] with k h1 h2 h3
  refine ⟨h1.1,?_,?_⟩
  · rw [abs_of_pos h1.1, div_le_iff₀ hd]
    linarith [h1.1,(lt_div_iff₀ (by positivity : 0 < D*M+1)).mp h3.2]
  intro T hT F Φ hF hΦ t ht ht1 hb
  have h := hsup' k h1 T hT F hF
  have hE := (h t ht hb).2
  obtain ⟨_,hτ,he,_⟩ := confT_inv ht.1
  have htτ := he.le.trans ht.2
  have ht' : 0 < t := by linarith
  have hY := hsmall k h2 hT hF hΦ (by positivity) hτ htτ hE
  refine ⟨hE,fun u hu => affine_perturbation hu.1 (hu.2.trans_lt hτ) (hY u hu),?_⟩
  intro u hu
  apply intermediate_datum hF hτ htτ _ _ u ⟨hu.1,hu.2.le⟩
  · rwa [he]
  · rw [he]
    intro r hr
    exact (h r ⟨hr.1,hr.2.trans ht.2⟩ (fun v hv => hb v ⟨hv.1,hv.2.trans hr.2⟩)).1

#print axioms integration_interval
end KineticRiesz.Pro.Packet
