module

public import KineticRiesz.Impl.LaneD.L4JC
public import KineticRiesz.Impl.LaneD.L4Mol
public import KineticRiesz.Impl.LaneD.TimeCont

/-!
# lem:local, node L4 (L4Dens): the B-quantity of a transported density is continuous in time (lane D)

Source: proof of lem:local, l.9700-9706. Let `ρ_t` be the density of `f₀ ∘ Yi_t`, under the hypotheses of
`L4JC.jc_transport`. Then
- `t ↦ wq N m ρ_t` is continuous on `[0, T]` (L4Mol.continuousOn_wq);
- `|D^m ρ_t(x)[e_I]| ≤ wq N m ρ_t (1 + ‖x‖)^{-N}` (L4Mol.le_wq).
Route: the family `i ↦ f₀ ∘ Yi_i` over `ι = [0, T]` has uniform phase decay (L4JC.transport_decay,
SpatialDecay.phaseDecay_of_decay) and jointly continuous state derivatives (L4JC.jc_transport). So
`TimeCont.continuous_iteratedFDeriv_vint` gives joint continuity of `D^m ρ`, and `SpatialDecay.iteratedFDeriv_vint_bound`
gives its uniform decay.
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz

namespace KineticRiesz.Impl.LaneD.L4Dens

open KineticRiesz.Impl.LaneD.L4JC KineticRiesz.Impl.LaneD.L4Mol KineticRiesz.Impl.LaneD.SpatialDecay
  KineticRiesz.Impl.LaneD.TimeCont KineticRiesz.Impl.LaneD.CoordExp

variable {d : ℕ}

theorem wq_transport {f₀ : Phase d → ℝ} (hf₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C)
    {Y Yi H : ℝ → Phase d → Phase d} {G : ℝ → Pos d → Pos d} {T W a : ℝ} (hT : 0 ≤ T) (hW : 0 < W)
    (hY : ∀ t z, Y t z = z + ∫ r in (0 : ℝ)..t, H r (Y r z))
    (hYc : Continuous (fun p : ℝ × Phase d => Y p.1 p.2))
    (hHc : Continuous (fun p : ℝ × Phase d => H p.1 p.2))
    (hYic : Continuous (fun p : ℝ × Phase d => Yi p.1 p.2))
    (hinv : ∀ t, LeftInverse (Yi t) (Y t) ∧ RightInverse (Yi t) (Y t))
    (hYis : ∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Yi t))
    (hYib : ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ z, ‖iteratedFDeriv ℝ j (Yi t) z‖ ≤ C)
    (hwt : ∀ t ∈ Icc 0 T, ∀ z, 1 + ‖z‖ ≤ W * (1 + ‖Yi t z‖))
    (hHG : ∀ r p, H r p = (p.2, G r p.1)) (ha : ∀ r ∈ Icc 0 T, ∀ x, ‖G r x‖ ≤ a) (N m : ℕ) :
    ContinuousOn (fun t => wq (N : ℝ) m (spatialDensity (f₀ ∘ Yi t))) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, ∀ (I : Fin m → Fin d) x,
      |iteratedFDeriv ℝ m (spatialDensity (f₀ ∘ Yi t)) x (fun j => eb d (I j))| ≤
        wq (N : ℝ) m (spatialDensity (f₀ ∘ Yi t)) * (1 + ‖x‖) ^ (-(N : ℝ)) := by
  set Φ : Icc (0 : ℝ) T → Phase d → ℝ := fun i => f₀ ∘ Yi i with hΦ
  have hD := transport_decay hf₀ hdec hW hYis hYib hwt
  have hdecΦ : ∀ k L : ℕ, ∃ C : ℝ, ∀ i z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (Φ i) z‖ ≤ C := fun k L => by
    obtain ⟨C, hC⟩ := hD k L
    exact ⟨C, fun i z => hC i i.2 z⟩
  have hPD : PhaseDecay ((N + 1 : ℕ) : ℝ) Φ :=
    phaseDecay_of_decay (φ := Φ) (fun i => hf₀.comp (hYis i)) hdecΦ (N + 1)
  have hcΦ : ∀ k : ℕ, Continuous (fun p : Icc (0 : ℝ) T × Phase d => iteratedFDeriv ℝ k (Φ p.1) p.2) :=
    fun k => (jc_transport hf₀ hdec hT hW hY hYc hHc hYic hinv hYis hYib hwt hHG ha k).comp_continuous
      (continuous_subtype_val.prodMap continuous_id) (fun p => ⟨p.1.2, mem_univ _⟩)
  have hN1 : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcρ := continuous_iteratedFDeriv_vint hN1 m hPD hcΦ
  obtain ⟨C, hC⟩ := iteratedFDeriv_vint_bound hN1 m hPD
  have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  have hdec1 : ∀ t ∈ Icc 0 T, ∀ (I : Fin m → Fin d) x,
      |iteratedFDeriv ℝ m (spatialDensity (f₀ ∘ Yi t)) x (fun j => eb d (I j))| ≤
        C * (1 + ‖x‖) ^ (-((N : ℝ) + 1)) := fun t ht I x => by
    rw [← hcast]
    exact (abs_apply_eb_le m _ I).trans (hC ⟨t, ht⟩ x)
  have hcon : ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ m (spatialDensity (f₀ ∘ Yi p.1)) p.2)
      (Icc 0 T ×ˢ univ) := by
    refine (hcρ.comp ((continuous_projIcc (h := hT)).prodMap continuous_id)).continuousOn.congr
      fun p hp => ?_
    have hpr : projIcc 0 T hT p.1 = ⟨p.1, hp.1⟩ := projIcc_of_mem hT hp.1
    simp only [Function.comp_apply, Prod.map, id, hpr]
    rfl
  refine ⟨continuousOn_wq (Nat.cast_nonneg N) hcon hdec1, fun t ht I x => ?_⟩
  refine le_wq (C := C) (fun J y => ?_) I x
  refine (hdec1 t ht J y).trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg y]) (by linarith)
  · exact le_trans (abs_nonneg _) ((hdec1 t ht J 0).trans (by simp))

end KineticRiesz.Impl.LaneD.L4Dens
