module

public import KineticRiesz.Impl.LaneD.L4Mol
public import KineticRiesz.Impl.LaneD.FieldQuant
public import KineticRiesz.Impl.LaneD.ABound
public import KineticRiesz.Impl.LaneD.L4PtB
public import KineticRiesz.Impl.LaneD.L4Wt

/-!
# lem:local, node L4 (L4Field): field and density bounds from the B-quantity (lane D)

Source: proof of lem:local, l.9625-9631 and l.9612-9614.
- `field_le`: a weighted coordinate bound `A (1 + ‖x‖)^{-(d+2)}` on `D^{k+1} ρ_f` gives
  `‖D^k rieszFieldSmooth s (mollPhase χ f)‖ ≤ K_F 2^{d+2} d^{k+1} A`, with `K_F` depending only on `(d, s)`
  (FieldQuant + L4Mol.mol_bounds (a)).
- `wq_le_of_phase`: a phase bound `‖D^m f z‖ ≤ A (1 + ‖z‖)^{-(d+2+d+1)}` gives `wq (d+2) m ρ_f ≤ d^m A I_w`, with
  `I_w = ∫ (1 + ‖v‖)^{-(d+1)}`.
- `wq_comp_le`: the same bound for a transported density `f₀ ∘ Z` (ABound).
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz

namespace KineticRiesz.Impl.LaneD.L4Field

open KineticRiesz.Impl.LaneD.L4Mol KineticRiesz.Impl.LaneD.FieldQuant KineticRiesz.Impl.LaneD.ABound
  KineticRiesz.Impl.LaneD.L4Wt KineticRiesz.Impl.LaneD.L4PtB KineticRiesz.Impl.LaneD.CoordExp
  KineticRiesz.Impl.LaneH.MollKernel

variable {d : ℕ}

/-- The field of a mollified phase density is controlled by the weighted B-quantity one order up. -/
theorem field_le {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∃ KF : ℝ, 0 ≤ KF ∧ ∀ {χ : Pos d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → HasCompactSupport χ →
      (∀ x, 0 ≤ χ x) → (∫ x, χ x = 1) → tsupport χ ⊆ Metric.closedBall 0 1 →
      ∀ {f : Phase d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C) →
      ∀ (k : ℕ) (A : ℝ), 0 ≤ A →
      (∀ (I : Fin (k + 1) → Fin d) x, |iteratedFDeriv ℝ (k + 1) (spatialDensity f) x (fun j => eb d (I j))| ≤
        A * (1 + ‖x‖) ^ (-((d : ℝ) + 2))) →
      ∀ x, ‖iteratedFDeriv ℝ k (rieszFieldSmooth s (mollPhase χ f)) x‖ ≤
        KF * (2 ^ ((d : ℝ) + 2) * ((d : ℝ) ^ (k + 1) * A)) := by
  obtain ⟨KF, hKF, h⟩ := norm_iteratedFDeriv_rieszFieldSmooth_le (d := d) hs
  refine ⟨KF, hKF, fun {χ} hχ hχc hχ0 hχ1 hsupp {f} hf hdec k A hA0 hA x => ?_⟩
  obtain ⟨hφs, hφd⟩ := mollPhase_decay (χ := fun _ : Unit => χ) (f := fun _ : Unit => f)
    (fun _ => hχ0) (fun _ => hχ1) (fun _ => hsupp) (fun _ => hf)
    (fun k L => (hdec k L).imp fun C hC _ z => hC z)
  have hmb := (mol_bounds hχ hχc hχ0 hχ1 hsupp hf hdec hA0 (by linarith) hA).1
  exact h _ (hφs () ()) (fun k L => (hφd k L).imp fun C hC z => hC () () z) k _ hmb x

/-- A weighted phase bound on `D^m f` bounds the weighted B-quantity of its density. -/
theorem wq_le_of_phase {f : Phase d → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C) {m : ℕ} {A : ℝ}
    (hA0 : 0 ≤ A)
    (hA : ∀ z, ‖iteratedFDeriv ℝ m f z‖ ≤ A * (1 + ‖z‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) :
    wq ((d + 2 : ℕ) : ℝ) m (spatialDensity f) ≤
      (d : ℝ) ^ m * (A * ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) := by
  set N : ℝ := ((d + 2 : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  have hd0 : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  set Iw : ℝ := ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1)) with hIw
  have hpt : ∀ (I : Fin m → Fin d) (x : Pos d),
      (1 + ‖x‖) ^ N * |iteratedFDeriv ℝ m (spatialDensity f) x (fun j => eb d (I j))| ≤ A * Iw := by
    intro I x
    have hx0 : 0 < 1 + ‖x‖ := by positivity
    rw [iteratedFDeriv_spatialDensity_apply hf hdec m x, ← Real.norm_eq_abs]
    have hb : ∀ v : Pos d, ‖iteratedFDeriv ℝ m f (x, v)
        (fun j => ContinuousLinearMap.inl ℝ (Pos d) (Pos d) (eb d (I j)))‖ ≤
        A * (1 + ‖x‖) ^ (-N) * (1 + ‖v‖) ^ (-((d : ℝ) + 1)) := by
      intro v
      refine ((iteratedFDeriv ℝ m f (x, v)).le_opNorm _).trans ?_
      have hp : ∏ j : Fin m, ‖ContinuousLinearMap.inl ℝ (Pos d) (Pos d) (eb d (I j))‖ ≤ 1 :=
        (Finset.prod_eq_one fun j _ => by simp [Prod.norm_def]).le
      calc ‖iteratedFDeriv ℝ m f (x, v)‖ *
            ∏ j : Fin m, ‖ContinuousLinearMap.inl ℝ (Pos d) (Pos d) (eb d (I j))‖
          ≤ ‖iteratedFDeriv ℝ m f (x, v)‖ * 1 :=
            mul_le_mul_of_nonneg_left hp (norm_nonneg _)
        _ ≤ A * (1 + ‖((x, v) : Phase d)‖) ^ (-(N + ((d : ℝ) + 1))) := by rw [mul_one]; exact hA _
        _ ≤ A * ((1 + ‖x‖) ^ (-N) * (1 + ‖v‖) ^ (-((d : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (one_add_norm_rpow_prod_le hN0 hd0 x v) hA0
        _ = _ := by ring
    have hint := ((integrable_weight_d d).const_mul (A * (1 + ‖x‖) ^ (-N)))
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hint (ae_of_all _ hb))
      (by positivity)).trans (le_of_eq ?_)
    rw [integral_const_mul, ← mul_assoc, mul_comm ((1 + ‖x‖) ^ N), mul_assoc A, ← Real.rpow_add hx0,
      neg_add_cancel, Real.rpow_zero, mul_one]
  unfold wq
  calc ∑ I : Fin m → Fin d, ⨆ x : Pos d,
        (1 + ‖x‖) ^ N * |iteratedFDeriv ℝ m (spatialDensity f) x (fun j => eb d (I j))|
      ≤ ∑ _I : Fin m → Fin d, A * Iw := Finset.sum_le_sum fun I _ => ciSup_le fun x => hpt I x
    _ = _ := sum_const_coord m _

/-- The B-quantity of a transported density `f₀ ∘ Z`. -/
theorem wq_comp_le {f₀ : Phase d → ℝ} {Z : Phase d → Phase d}
    (hf₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀) (hZ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Z)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f₀ ∘ Z) z‖ ≤ C)
    {m : ℕ} {A₀ D W : ℝ} (hA₀ : 0 ≤ A₀) (hD : 0 ≤ D) (hW : 0 < W)
    (hf : ∀ i, i ≤ m → ∀ y, ‖iteratedFDeriv ℝ i f₀ y‖ ≤
      A₀ * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))))
    (hDb : ∀ l, 1 ≤ l → l ≤ m → ∀ z, ‖iteratedFDeriv ℝ l Z z‖ ≤ D ^ l)
    (hwt : ∀ z, 1 + ‖z‖ ≤ W * (1 + ‖Z z‖)) :
    wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (f₀ ∘ Z)) ≤
      (d : ℝ) ^ m * ((m.factorial * (A₀ * W ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1))) * D ^ m) *
        ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) := by
  have hL : (0 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1) := by positivity
  refine wq_le_of_phase (hf₀.comp hZ) hdec (by positivity) fun z => ?_
  have h := norm_iteratedFDeriv_transport_le hf₀ hZ hA₀ hW hL hf hDb hwt z
  calc ‖iteratedFDeriv ℝ m (f₀ ∘ Z) z‖ ≤ _ := h
    _ = _ := by ring

end KineticRiesz.Impl.LaneD.L4Field
