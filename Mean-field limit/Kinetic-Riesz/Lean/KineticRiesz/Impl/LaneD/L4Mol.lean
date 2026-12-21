module

public import KineticRiesz.Impl.LaneD.L4Quant
public import KineticRiesz.Impl.LaneD.ProjDeriv
public import KineticRiesz.Impl.LaneD.SupCont
public import KineticRiesz.Impl.LaneH.MollKernelPhase

/-!
# lem:local, node L4 step 3c-6 (L4Mol): the unmollified B-quantity controls BIneq's mollified `B_ρ` (lane D)

Source: proof of lem:local, l.9672-9700. The B-inequality (`L4PtC.l4_pt` / `L4PtK.l4_pt_k1`) is stated with
`B_ρ` for the mollified density `ρ̃ = χ ⋆ ρ`. Its left side is the velocity integral of `D^m(f₀ ∘ Z₀)`.
- `iteratedFDeriv_spatialDensity_apply`: `D^m ρ_f(x)[e] = ∫ D^m f(x, v)[inl ∘ e] dv`, which identifies l4_pt's left side.
- `wq N m ρ = Σ_I sup_x (1 + ‖x‖)^N |D^m ρ(x)[e_I]|` is the weighted B-quantity of the unmollified density.
  `le_wq` gives the pointwise weighted bound, and `continuousOn_wq` gives continuity in time (A's `supCont`).
- `mol_bounds`: a weighted coordinate bound `A (1 + ‖x‖)^{-N}` on `D^m ρ_f` gives the weighted full-norm bound
  `2^N d^m A (1 + ‖y‖)^{-N}` on `D^m ρ̃` (FieldQuant's input), and BIneq's sup and `L¹` hypotheses with
  `B_ρ = 2^N d^m A (1 + ∫(1 + ‖y‖)^{-N})`.
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz

namespace KineticRiesz.Impl.LaneD.L4Mol

open KineticRiesz.Impl.LaneD.CoordExp KineticRiesz.Impl.LaneD.FieldConv
  KineticRiesz.Impl.LaneD.SpatialDecay KineticRiesz.Impl.LaneD.ProjDeriv
  KineticRiesz.Impl.LaneD.L4Quant KineticRiesz.Impl.LaneD.SupCont KineticRiesz.Impl.LaneH.MollKernel

variable {d : ℕ}

/-- `D^m ρ_f(x)[e] = ∫ D^m f(x, v)[inl ∘ e] dv` for a smooth rapidly decreasing phase function. -/
theorem iteratedFDeriv_spatialDensity_apply {f : Phase d → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C) (m : ℕ) (x : Pos d)
    (e : Fin m → Pos d) :
    iteratedFDeriv ℝ m (spatialDensity f) x e =
      ∫ v, iteratedFDeriv ℝ m f (x, v) (fun j => ContinuousLinearMap.inl ℝ (Pos d) (Pos d) (e j)) := by
  have hdec' : ∀ k L : ℕ, ∃ C : ℝ, ∀ (_ : Unit) z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C :=
    fun k L => by obtain ⟨C, hC⟩ := hdec k L; exact ⟨C, fun _ => hC⟩
  have h := phaseDecay_of_decay (fun _ : Unit => hf) hdec' 0
  exact iteratedFDeriv_vint_apply (by simp) m h () x e

/-- The weighted B-quantity: `Σ_I sup_x (1 + ‖x‖)^N |D^m ρ(x)[e_I]|`. -/
@[expose] noncomputable def wq (N : ℝ) (m : ℕ) (ρ : Pos d → ℝ) : ℝ :=
  ∑ I : Fin m → Fin d, ⨆ x : Pos d, (1 + ‖x‖) ^ N * |iteratedFDeriv ℝ m ρ x (fun j => eb d (I j))|

theorem bddAbove_weighted {N C : ℝ} {g : Pos d → ℝ} (hg : ∀ x, |g x| ≤ C * (1 + ‖x‖) ^ (-N)) :
    BddAbove (range fun x : Pos d => (1 + ‖x‖) ^ N * |g x|) := by
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hp : 0 < 1 + ‖x‖ := by positivity
  calc (1 + ‖x‖) ^ N * |g x| ≤ (1 + ‖x‖) ^ N * (C * (1 + ‖x‖) ^ (-N)) :=
        mul_le_mul_of_nonneg_left (hg x) (Real.rpow_nonneg hp.le N)
    _ = C * ((1 + ‖x‖) ^ N * (1 + ‖x‖) ^ (-N)) := by ring
    _ = C := by rw [← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero, mul_one]

theorem iSup_weighted_nonneg {N : ℝ} {g : Pos d → ℝ} (hb : BddAbove (range fun x : Pos d => (1 + ‖x‖) ^ N * |g x|)) :
    0 ≤ ⨆ x : Pos d, (1 + ‖x‖) ^ N * |g x| :=
  (mul_nonneg (Real.rpow_nonneg (by positivity) N) (abs_nonneg _)).trans (le_ciSup hb 0)

theorem wq_nonneg {N C : ℝ} {m : ℕ} {ρ : Pos d → ℝ}
    (hdec : ∀ (I : Fin m → Fin d) x, |iteratedFDeriv ℝ m ρ x (fun j => eb d (I j))| ≤ C * (1 + ‖x‖) ^ (-N)) :
    0 ≤ wq N m ρ :=
  Finset.sum_nonneg fun I _ => iSup_weighted_nonneg (bddAbove_weighted (hdec I))

/-- Pointwise weighted bound by the B-quantity. -/
theorem le_wq {N C : ℝ} {m : ℕ} {ρ : Pos d → ℝ}
    (hdec : ∀ (I : Fin m → Fin d) x, |iteratedFDeriv ℝ m ρ x (fun j => eb d (I j))| ≤ C * (1 + ‖x‖) ^ (-N))
    (I : Fin m → Fin d) (x : Pos d) :
    |iteratedFDeriv ℝ m ρ x (fun j => eb d (I j))| ≤ wq N m ρ * (1 + ‖x‖) ^ (-N) := by
  have hp : 0 < 1 + ‖x‖ := by positivity
  have h1 : (1 + ‖x‖) ^ N * |iteratedFDeriv ℝ m ρ x (fun j => eb d (I j))| ≤ wq N m ρ := by
    refine (le_ciSup (bddAbove_weighted (hdec I)) x).trans ?_
    exact Finset.single_le_sum (f := fun I : Fin m → Fin d => ⨆ x : Pos d,
        (1 + ‖x‖) ^ N * |iteratedFDeriv ℝ m ρ x (fun j => eb d (I j))|)
      (fun J _ => iSup_weighted_nonneg (bddAbove_weighted (hdec J))) (Finset.mem_univ I)
  have h2 : (1 + ‖x‖) ^ (-N) * (1 + ‖x‖) ^ N = 1 := by
    rw [← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero]
  calc |iteratedFDeriv ℝ m ρ x (fun j => eb d (I j))|
      = (1 + ‖x‖) ^ (-N) * ((1 + ‖x‖) ^ N * |iteratedFDeriv ℝ m ρ x (fun j => eb d (I j))|) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ (1 + ‖x‖) ^ (-N) * wq N m ρ := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hp.le _)
    _ = wq N m ρ * (1 + ‖x‖) ^ (-N) := mul_comm _ _

/-- Continuity in time of the B-quantity along a family (A's `supCont`, summed over `I`). -/
theorem continuousOn_wq {ρ : ℝ → Pos d → ℝ} {a b N C : ℝ} {m : ℕ} (hN : 0 ≤ N)
    (hc : ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ m (ρ p.1) p.2) (Icc a b ×ˢ univ))
    (hdec : ∀ t ∈ Icc a b, ∀ (I : Fin m → Fin d) x,
      |iteratedFDeriv ℝ m (ρ t) x (fun j => eb d (I j))| ≤ C * (1 + ‖x‖) ^ (-(N + 1))) :
    ContinuousOn (fun t => wq N m (ρ t)) (Icc a b) := by
  unfold wq
  refine continuousOn_finsetSum _ fun I _ => ?_
  refine supCont (fun t x => iteratedFDeriv ℝ m (ρ t) x (fun j => eb d (I j))) a b N C hN ?_
    (fun t ht x => hdec t ht I x)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Pos d) ℝ
    (fun j => eb d (I j))).continuous.comp_continuousOn hc

theorem abs_apply_eb_le (m : ℕ) (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => Pos d) ℝ)
    (J : Fin m → Fin d) : |M (fun j => eb d (J j))| ≤ ‖M‖ := by
  have h := M.le_opNorm (fun j => eb d (J j))
  simp only [(eb d).norm_eq_one, Finset.prod_const_one, mul_one] at h
  rwa [← Real.norm_eq_abs]

theorem sum_const_coord (m : ℕ) (c : ℝ) : ∑ _I : Fin m → Fin d, c = (d : ℝ) ^ m * c := by
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **L4Mol.** A weighted coordinate bound on `D^m ρ_f` controls `D^m(χ ⋆ ρ_f)`: the weighted full norm
(FieldQuant's input) and BIneq's sup and `L¹` hypotheses. -/
theorem mol_bounds {χ : Pos d → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∫ x, χ x = 1)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 1) {f : Phase d → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C) {m : ℕ} {A N : ℝ}
    (hA0 : 0 ≤ A) (hN : (d : ℝ) < N)
    (hA : ∀ (I : Fin m → Fin d) x,
      |iteratedFDeriv ℝ m (spatialDensity f) x (fun j => eb d (I j))| ≤ A * (1 + ‖x‖) ^ (-N)) :
    (∀ y, ‖iteratedFDeriv ℝ m (spatialDensity (mollPhase χ f)) y‖ ≤
      2 ^ N * ((d : ℝ) ^ m * A) * (1 + ‖y‖) ^ (-N)) ∧
    (∀ (J : Fin m → Fin d) y, |iteratedFDeriv ℝ m (spatialDensity (mollPhase χ f)) y
      (fun j => eb d (J j))| ≤ 2 ^ N * ((d : ℝ) ^ m * A) * (1 + ∫ y : Pos d, (1 + ‖y‖) ^ (-N))) ∧
    (∀ J : Fin m → Fin d, ∫ y, |iteratedFDeriv ℝ m (spatialDensity (mollPhase χ f)) y
      (fun j => eb d (J j))| ≤ 2 ^ N * ((d : ℝ) ^ m * A) * (1 + ∫ y : Pos d, (1 + ‖y‖) ^ (-N))) := by
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg d) hN.le
  have hχi : Integrable χ := hχ.continuous.integrable_of_hasCompactSupport hχc
  have hρ : ∀ x, ‖iteratedFDeriv ℝ m (spatialDensity f) x‖ ≤ ((d : ℝ) ^ m * A) * (1 + ‖x‖) ^ (-N) := by
    intro x
    refine (norm_le_sum_coord _).trans ?_
    refine (Finset.sum_le_sum fun I _ => hA I x).trans (le_of_eq ?_)
    rw [sum_const_coord]; ring
  have heq := (spatialDensity_mollPhase hχ hχc hf hdec).2 m
  have hw : Integrable (fun y : Pos d => (1 + ‖y‖) ^ (-N)) := by
    simpa [zero_sub, norm_neg] using integrable_weight (d := d) (N := N) hN 0
  have hIw0 : 0 ≤ ∫ y : Pos d, (1 + ‖y‖) ^ (-N) := integral_nonneg fun y => by positivity
  set c : ℝ := 2 ^ N * ((d : ℝ) ^ m * A) with hc
  have hc0 : 0 ≤ c := by positivity
  have ha : ∀ y, ‖iteratedFDeriv ℝ m (spatialDensity (mollPhase χ f)) y‖ ≤ c * (1 + ‖y‖) ^ (-N) := by
    intro y
    rw [heq]
    exact norm_conv_weighted_le hχ0 hχi hχ1 hsupp hN0 hρ y
  have hw1 : ∀ y : Pos d, (1 + ‖y‖) ^ (-N) ≤ 1 := fun y =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith)
  refine ⟨ha, fun J y => ?_, fun J => ?_⟩
  · refine (abs_apply_eb_le m _ J).trans ((ha y).trans ?_)
    calc c * (1 + ‖y‖) ^ (-N) ≤ c * 1 := mul_le_mul_of_nonneg_left (hw1 y) hc0
      _ ≤ c * (1 + ∫ y : Pos d, (1 + ‖y‖) ^ (-N)) := mul_le_mul_of_nonneg_left (by linarith) hc0
  · calc ∫ y, |iteratedFDeriv ℝ m (spatialDensity (mollPhase χ f)) y (fun j => eb d (J j))|
        ≤ ∫ y, c * (1 + ‖y‖) ^ (-N) :=
          integral_mono_of_nonneg (ae_of_all _ fun y => abs_nonneg _) (hw.const_mul c)
            (ae_of_all _ fun y => (abs_apply_eb_le m _ J).trans (ha y))
      _ = c * ∫ y : Pos d, (1 + ‖y‖) ^ (-N) := integral_const_mul c _
      _ ≤ c * (1 + ∫ y : Pos d, (1 + ‖y‖) ^ (-N)) := mul_le_mul_of_nonneg_left (by linarith) hc0

end KineticRiesz.Impl.LaneD.L4Mol
