module

public import KineticRiesz.Impl.LaneD.L4RepInt

/-! # Lane H checked helper: rem:stability node RS4, part a (`l4_phi_int` with an external field)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: D (reuse of D's files), C (rem:stability).
Source: rem:stability l.9844-9858 ("the higher-order convolution argument", with an added external field), on top of the
proof of lem:local l.9672-9690.
`l4_phi_int_ext` is lane D's `L4RepInt.l4_phi_int` (staged) with the force `G r = κ • F r + X r` instead of
`G r = κ • F r`. The external part `X` enters the top-order term linearly. Its contribution is bounded through a
second majorant `MX` (`‖P 0 r‖ · Σ_top ‖D^{k+2} X_r[aRep]‖ ≤ MX r`), and the conclusion is `l4_phi_int`'s with `M`
replaced by `M + MX`. So the downstream proof (`rest_bound`) keeps its shape.
PROVENANCE: the proof applies D's `L4RepInt.l4_rep_int` as is (same constants `K1, K2`), and `L4Phi.yRep`/`inner_yRep`.
Hypotheses on arbitrary functions; no frozen statement. Callers discharge the interval-integrability hypotheses from
joint continuity (`L4PtC.integrand_continuous` pattern). -/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz

namespace KineticRiesz.Impl.LaneH.RemStab

open KineticRiesz.Impl.LaneD.JointCont KineticRiesz.Impl.LaneD.L4Rep KineticRiesz.Impl.LaneD.L4Phi
  KineticRiesz.Impl.LaneD.L4RepInt

variable {d : ℕ}

/-- Pointwise split of the top-order force term into the self-field part and the external part. -/
theorem topTerm_split (L : Phase d →L[ℝ] ℝ) (P0 : ℝ → Phase d →L[ℝ] Phase d) (r κ : ℝ) {m : ℕ}
    {F X : Pos d → Pos d} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hX : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) X) (y : Pos d) (v : Fin m → Pos d) :
    L (P0 r ((0 : Pos d), iteratedFDeriv ℝ m (κ • F + X) y v)) =
      κ * inner ℝ (yRep L P0 r) (iteratedFDeriv ℝ m F y v) +
        inner ℝ (yRep L P0 r) (iteratedFDeriv ℝ m X y v) := by
  have hm : ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hsF : ContDiff ℝ m (κ • F) := (hF.of_le hm).const_smul κ
  rw [iteratedFDeriv_add_apply hsF.contDiffAt (hX.of_le hm).contDiffAt,
    iteratedFDeriv_const_smul_apply (hF.of_le hm).contDiffAt]
  simp only [add_apply, smul_apply, inner_yRep]
  rw [show ((0 : Pos d), κ • iteratedFDeriv ℝ m F y v + iteratedFDeriv ℝ m X y v) =
      κ • ((0 : Pos d), iteratedFDeriv ℝ m F y v) + ((0 : Pos d), iteratedFDeriv ℝ m X y v) by simp,
    map_add, map_add, map_smul, map_smul, smul_eq_mul]

theorem norm_inr_le_one' : ‖ContinuousLinearMap.inr ℝ (Pos d) (Pos d)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [Prod.norm_def]

theorem norm_yRep_le (L : Phase d →L[ℝ] ℝ) (P0 : ℝ → Phase d →L[ℝ] Phase d) (r : ℝ) :
    ‖yRep L P0 r‖ ≤ ‖L‖ * ‖P0 r‖ := by
  rw [yRep, LinearIsometryEquiv.norm_map]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  simpa using mul_le_mul_of_nonneg_left (norm_inr_le_one' (d := d)) (norm_nonneg (P0 r))

/-- **RS4-a.** `l4_phi_int` with an external field: `G r = κ • F r + X r`; the bound has `M + MX`. -/
theorem l4_phi_int_ext : ∃ K1 K2 : ℝ, 0 ≤ K1 ∧ 0 ≤ K2 ∧
    ∀ {f₀ : Phase d → ℝ} {H Z : ℝ → Phase d → Phase d} {G F X : ℝ → Pos d → Pos d} {t κ : ℝ},
    (∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F r)) → (∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X r)) →
    (∀ r, G r = κ • F r + X r) →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → JC H → JC Z → (∀ r p, H r p = (p.2, G r p.1)) →
    (∀ u z, fderiv ℝ (Z u) z =
      1 - ∫ r in u..t, (fderiv ℝ (H r) (Z r z)).comp (fderiv ℝ (Z r) z)) →
    0 ≤ t → ∀ (k : ℕ) (z : Phase d) {P : ℝ → ℝ → Phase d →L[ℝ] Phase d}, Continuous (uncurry P) →
    (∀ u r, P u r = 1 - ∫ s in u..r, (fderiv ℝ (H s) (Z s z)).comp (P s r)) →
    ∀ (E : Fin (k + 2) → Phase d) (M MX : ℝ → ℝ), IntervalIntegrable M volume 0 t →
    IntervalIntegrable MX volume 0 t →
    (∀ r ∈ uIoc (0 : ℝ) t, ‖P 0 r‖ *
      ((K2 * ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℝ) *
            ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ (H r) (Z r y)) z‖ *
            ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ (Z r)) z‖ +
        (∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length ≠ k + 1),
          ‖iteratedFDeriv ℝ c.length (fderiv ℝ (G r)) (Z r z).1‖ *
            ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) (fun y => (Z r y).1) z‖) *
          ‖fderiv ℝ (Z r) z‖) * (∏ j, ‖Fin.init E j‖) * ‖E (Fin.last (k + 1))‖) ≤ M r) →
    (∀ r ∈ uIoc (0 : ℝ) t, ‖P 0 r‖ *
      ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1),
        ‖iteratedFDeriv ℝ (k + 2) (X r) (Z r z).1 (aRep Z c z r E)‖ ≤ MX r) →
    (∀ c : OrderedFinpartition (k + 1), IntervalIntegrable (fun r => inner ℝ
      (yRep (fderiv ℝ f₀ (Z 0 z)) (P 0) r) (iteratedFDeriv ℝ (k + 2) (F r) (Z r z).1 (aRep Z c z r E)))
      volume 0 t) →
    (∀ c : OrderedFinpartition (k + 1), IntervalIntegrable (fun r => inner ℝ
      (yRep (fderiv ℝ f₀ (Z 0 z)) (P 0) r) (iteratedFDeriv ℝ (k + 2) (X r) (Z r z).1 (aRep Z c z r E)))
      volume 0 t) →
    |iteratedFDeriv ℝ (k + 2) (f₀ ∘ Z 0) z E +
        κ * ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1),
          ∫ r in (0 : ℝ)..t, inner ℝ (yRep (fderiv ℝ f₀ (Z 0 z)) (P 0) r)
            (iteratedFDeriv ℝ (k + 2) (F r) (Z r z).1 (aRep Z c z r E))| ≤
      K1 * (∑ i ∈ Finset.range (k + 1), ((k + 1).choose (i + 1) : ℝ) *
        ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ f₀ (Z 0 y)) z‖ *
        ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ (Z 0)) z‖) * (∏ j, ‖E j‖) +
      ‖fderiv ℝ f₀ (Z 0 z)‖ * ∫ r in (0 : ℝ)..t, (M r + MX r) := by
  obtain ⟨K1, K2, hK1, hK2, hrep⟩ := l4_rep_int (d := d)
  refine ⟨K1, K2, hK1, hK2, fun {f₀ H Z G F X t κ} hF hX hGF hf₀ hH hZ hHG hvar ht k z P hP hPi E M MX
    hMi hMXi hM hMX hIF hIX => ?_⟩
  have h := hrep hf₀ hH hZ hHG hvar ht k z hP hPi E M hMi hM
  set L := fderiv ℝ f₀ (Z 0 z) with hL
  set S := Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1) with hS
  set gX : OrderedFinpartition (k + 1) → ℝ → ℝ := fun c r => inner ℝ (yRep L (P 0) r)
    (iteratedFDeriv ℝ (k + 2) (X r) (Z r z).1 (aRep Z c z r E)) with hgX
  have hsplit : ∑ c ∈ S, ∫ r in (0 : ℝ)..t,
      L (P 0 r ((0 : Pos d), iteratedFDeriv ℝ (k + 2) (G r) (Z r z).1 (aRep Z c z r E))) =
      κ * (∑ c ∈ S, ∫ r in (0 : ℝ)..t, inner ℝ (yRep L (P 0) r)
          (iteratedFDeriv ℝ (k + 2) (F r) (Z r z).1 (aRep Z c z r E))) +
        ∑ c ∈ S, ∫ r in (0 : ℝ)..t, gX c r := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((hIF c).const_mul κ) (hIX c)]
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [hGF r]
    exact topTerm_split L (P 0) r κ (hF r) (hX r) _ _
  rw [hsplit, ← add_assoc] at h
  -- the external top term
  have hXb : |∑ c ∈ S, ∫ r in (0 : ℝ)..t, gX c r| ≤ ‖L‖ * ∫ r in (0 : ℝ)..t, MX r := by
    rw [← intervalIntegral.integral_finsetSum fun c _ => hIX c, ← intervalIntegral.integral_const_mul,
      ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le ht ?_ (hMXi.const_mul _)
    refine Filter.Eventually.of_forall fun r hr => ?_
    have hr' : r ∈ uIoc (0 : ℝ) t := by rwa [uIoc_of_le ht]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ c ∈ S, ‖gX c r‖ ≤ ∑ c ∈ S, ‖L‖ * (‖P 0 r‖ *
          ‖iteratedFDeriv ℝ (k + 2) (X r) (Z r z).1 (aRep Z c z r E)‖) := by
          refine Finset.sum_le_sum fun c _ => ?_
          refine (norm_inner_le_norm _ _).trans ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (norm_yRep_le L (P 0) r) (norm_nonneg _)
      _ = ‖L‖ * (‖P 0 r‖ * ∑ c ∈ S,
          ‖iteratedFDeriv ℝ (k + 2) (X r) (Z r z).1 (aRep Z c z r E)‖) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ ‖L‖ * MX r := mul_le_mul_of_nonneg_left (hMX r hr') (norm_nonneg _)
  have habs := abs_sub
    (iteratedFDeriv ℝ (k + 2) (f₀ ∘ Z 0) z E +
      κ * (∑ c ∈ S, ∫ r in (0 : ℝ)..t, inner ℝ (yRep L (P 0) r)
          (iteratedFDeriv ℝ (k + 2) (F r) (Z r z).1 (aRep Z c z r E))) +
      ∑ c ∈ S, ∫ r in (0 : ℝ)..t, gX c r)
    (∑ c ∈ S, ∫ r in (0 : ℝ)..t, gX c r)
  rw [add_sub_cancel_right] at habs
  rw [intervalIntegral.integral_add hMi hMXi, mul_add]
  have hL0 : ‖fderiv ℝ f₀ (Z 0 z)‖ = ‖L‖ := rfl
  linarith

end KineticRiesz.Impl.LaneH.RemStab
