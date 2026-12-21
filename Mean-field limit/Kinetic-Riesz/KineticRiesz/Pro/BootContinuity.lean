module

public import KineticRiesz.Impl.LaneH.Packet.Conformal
public import KineticRiesz.Impl.LaneO.Packet.FarKernel
public import KineticRiesz.Impl.LaneD.L4Boot
public import KineticRiesz.Impl.LaneD.SupCont
public import KineticRiesz.Impl.LaneN.Packet.Section0

/-! Conformal density norms in the original time variable. We take a maximum of the
operator norms in orders zero through m. Spatial decay on the given finite interval is
enough for continuity. No support or coupling-uniform estimate is used here.
Manuscript, lines 7297–7331 and 7587–7591. -/

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Packet
open Set Filter Topology
open scoped ContDiff
open KineticRiesz.Impl.LaneH.Packet KineticRiesz.Impl.LaneN.Packet
open KineticRiesz.Impl.LaneD.SpatialDecay KineticRiesz.Impl.LaneD.TimeCont

variable {d : ℕ}

/-- Density in the conformal position variable, indexed by the original time. -/
@[expose] def confDensity (f : ℝ → Phase d → ℝ) (t : ℝ) :=
  spatialDensity (scaleDatum ((1+t)⁻¹) (f t))

theorem confDensity_eq (f : ℝ → Phase d → ℝ) (t : ℝ) :
    confDensity f t = fun x => (1+t)^d • spatialDensity (f t) ((1+t) • x) := by
  funext x
  simp [confDensity, spatialDensity_scaleDatum, inv_pow, smul_eq_mul]

theorem scaled_norm {c : ℝ} (hc : 0 < c) (g : Pos d → ℝ) (j : ℕ) (x : Pos d) :
    ‖iteratedFDeriv ℝ j (fun y => g (c • y)) x‖ =
    ‖iteratedFDeriv ℝ j g (c • x)‖ * c ^ j := by
  apply le_antisymm (Impl.LaneO.Packet.norm_iteratedFDeriv_comp_smul_le hc g j x)
  have h := Impl.LaneO.Packet.norm_iteratedFDeriv_comp_smul_le (inv_pos.2 hc)
    (fun y => g (c • y)) j (c • x)
  simp only [smul_inv_smul₀ hc.ne', inv_smul_smul₀ hc.ne', inv_pow, ← div_eq_mul_inv] at h
  exact (le_div_iff₀ (pow_pos hc j)).1 h

theorem conf_norm {f : ℝ → Phase d → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : ContDiff ℝ ∞ (spatialDensity (f t))) (j : ℕ) (x : Pos d) :
    ‖iteratedFDeriv ℝ j (confDensity f t) x‖ =
      (1+t) ^ (d+j) * ‖iteratedFDeriv ℝ j (spatialDensity (f t)) ((1+t) • x)‖ := by
  have hp : 0 < 1 + t := by positivity
  have hc : ContDiff ℝ j (fun y : Pos d => spatialDensity (f t) ((1+t) • y)) :=
    (h.comp (contDiff_const_smul (1+t))).of_le (by exact_mod_cast le_top)
  rw [confDensity_eq, iteratedFDeriv_const_smul_apply' hc.contDiffAt,
    norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hp _), scaled_norm hp, pow_add]
  ring

@[expose] def orderSize (f : ℝ → Phase d → ℝ) (j : ℕ) (t : ℝ) :=
  (1+t) ^ (d+j) * (⨆ x, ‖iteratedFDeriv ℝ j (spatialDensity (f t)) x‖)

@[expose] def peak (f : ℝ → Phase d → ℝ) : ℕ → ℝ → ℝ
  | 0, t => orderSize f 0 t
  | m+1, t => max (peak f m t) (orderSize f (m+1) t)

theorem peak_le {f : ℝ → Phase d → ℝ} {m : ℕ} {t M : ℝ} :
    peak f m t ≤ M ↔ ∀ j ≤ m, orderSize f j t ≤ M := by
  induction m with
  | zero => simp [peak]
  | succ n ih =>
    rw [peak, max_le_iff, ih]
    constructor
    · rintro ⟨h,h'⟩ j hj
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact h'
      · exact h j (Nat.le_of_lt_succ hlt)
    · exact fun h => ⟨fun j hj => h j (hj.trans (Nat.le_succ _)),h _ le_rfl⟩

variable {s κ T : ℝ} {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ}

theorem sol_density_decay (hf : IsSmoothRieszSol s κ f₀ 0 T f) (n : ℕ) :
    DecayAllU (n : ℝ) (fun t : Icc (0:ℝ) T => spatialDensity (f t)) := by
  refine decayAll_spatialDensity (φ := fun t : Icc (0:ℝ) T => f t)
    (fun i => contDiff_slice i.2 hf.smooth) ?_ _
  intro k L
  obtain ⟨C,hC⟩ := hf.decay k L
  exact ⟨C,fun i z => hC i i.2 z k le_rfl⟩

theorem continuousOn_orderSize (hT : 0 < T) (hf : IsSmoothRieszSol s κ f₀ 0 T f) (j : ℕ) :
    ContinuousOn (orderSize f j) (Icc 0 T) := by
  let φ : Icc (0:ℝ) T → Phase d → ℝ := fun t => f t
  have hφ : ∀ i, ContDiff ℝ ∞ (φ i) := fun i => contDiff_slice i.2 hf.smooth
  have hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ i z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (φ i) z‖ ≤ C :=
    fun k L => by
      obtain ⟨C, hC⟩ := hf.decay k L
      exact ⟨C, fun i z => hC i i.2 z k le_rfl⟩
  have hρc : Continuous (fun p : Icc (0:ℝ) T × Pos d =>
      iteratedFDeriv ℝ j (spatialDensity (φ p.1)) p.2) :=
    continuous_iteratedFDeriv_vint (Nat.cast_nonneg _) j (phaseDecay_of_decay hφ hdec 1)
      (continuous_iteratedFDeriv_slice hT hf.smooth)
  have hρ : ContinuousOn (fun p : ℝ × Pos d =>
      ‖iteratedFDeriv ℝ j (spatialDensity (f p.1)) p.2‖) (Icc 0 T ×ˢ univ) := by
    have hmap : Continuous (fun p : ℝ × Pos d => (projIcc 0 T hT.le p.1,p.2)) :=
      (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
    refine (hρc.norm.comp hmap).continuousOn.congr ?_
    rintro ⟨t,x⟩ ⟨ht,-⟩
    simp [φ,projIcc_of_mem hT.le ht]
  obtain ⟨C,hC⟩ := (sol_density_decay hf 1).2 j
  have h := Impl.LaneD.SupCont.supCont
    (fun t x => ‖iteratedFDeriv ℝ j (spatialDensity (f t)) x‖) 0 T 0 C le_rfl hρ
    (fun t ht x => by simpa using hC ⟨t,ht⟩ x)
  unfold orderSize
  apply ContinuousOn.mul
  · fun_prop
  · simpa using h

theorem continuousOn_peak (hT : 0 < T) (hf : IsSmoothRieszSol s κ f₀ 0 T f) (m : ℕ) :
    ContinuousOn (peak f m) (Icc 0 T) := by
  induction m with
  | zero => exact continuousOn_orderSize hT hf 0
  | succ m ih => exact ih.sup (continuousOn_orderSize hT hf (m+1))

theorem peak_iff (hf : IsSmoothRieszSol s κ f₀ 0 T f) {t : ℝ} (ht : t ∈ Icc 0 T)
    {m : ℕ} {M : ℝ} :
    peak f m t ≤ M ↔ CkB m M (confDensity f t) := by
  have hp : 0 < 1+t := by linarith [ht.1]
  have hρ : ContDiff ℝ ∞ (spatialDensity (f t)) := (sol_density_decay hf 0).1 ⟨t,ht⟩
  rw [peak_le]
  constructor
  · intro h
    constructor
    · rw [confDensity_eq]
      exact ((contDiff_const (c := (1+t)^d)).smul (hρ.comp (contDiff_const_smul (1+t)))).of_le
        (WithTop.coe_le_coe.2 (le_top : (m : ℕ∞) ≤ ⊤))
    intro j hj x
    rw [conf_norm ht.1 hρ]
    obtain ⟨C,hC⟩ := (sol_density_decay hf 0).2 j
    have hb : BddAbove (range (fun y => ‖iteratedFDeriv ℝ j (spatialDensity (f t)) y‖)) := by
      refine ⟨C, ?_⟩
      rintro _ ⟨y, rfl⟩
      simpa using hC ⟨t,ht⟩ y
    exact (mul_le_mul_of_nonneg_left (le_ciSup hb _) (pow_nonneg hp.le _)).trans (h j hj)
  · intro h j hj
    rw [orderSize, ← le_div_iff₀' (pow_pos hp _)]
    refine ciSup_le fun x => (le_div_iff₀' (pow_pos hp _)).2 ?_
    have hh := h.2 j hj ((1+t)⁻¹ • x)
    rwa [conf_norm ht.1 hρ,smul_inv_smul₀ hp.ne'] at hh

#print axioms continuousOn_peak
#print axioms peak_iff
end KineticRiesz.Pro.Packet
