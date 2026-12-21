module

public import KineticRiesz.Impl.LaneD.L4Rep
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# lem:local, node L4 step 3b: the representation in BIneq's shape (lane D)

Source: proof of lem:local, l.9672-9690. Write `G_r = κ F_r`, and pair the costly term with the gradient representative
`y_r = (Df₀(Z₀ z) ∘ P(0,r) ∘ inr)^♯` (`yRep`). Then `l4_rep` becomes
`|D^{k+2}(f₀∘Z₀) z E + κ Σ_c ∫_0^t ⟪y_r, D^{k+2}F_r(X_r z)[aRep c z r E]⟫ dr| ≤ (the same bound)`.
This is BIneq's `Φ = -κ Σ ∫ ⟪y, D^mF(w)[a]⟫ + Rest` with `Rest` bounded pointwise.
Hypotheses on arbitrary functions; no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz

namespace KineticRiesz.Impl.LaneD.L4Phi

open KineticRiesz.Impl.LaneD.JointCont KineticRiesz.Impl.LaneD.L4Rep

variable {d : ℕ}

/-- The gradient representative of `L ∘ P0 r ∘ inr`. -/
@[expose] noncomputable def yRep (L : Phase d →L[ℝ] ℝ) (P0 : ℝ → Phase d →L[ℝ] Phase d) (r : ℝ) : Pos d :=
  (InnerProductSpace.toDual ℝ (Pos d)).symm (L.comp ((P0 r).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))))

theorem inner_yRep (L : Phase d →L[ℝ] ℝ) (P0 : ℝ → Phase d →L[ℝ] Phase d) (r : ℝ) (q : Pos d) :
    inner ℝ (yRep L P0 r) q = L (P0 r ((0 : Pos d), q)) := by
  rw [yRep, InnerProductSpace.toDual_symm_apply]
  rfl

theorem topSum_eq (L : Phase d →L[ℝ] ℝ) (P0 : ℝ → Phase d →L[ℝ] Phase d) (κ t : ℝ) {ι : Type}
    (S : Finset ι) (q : ι → ℝ → Pos d) :
    ∑ c ∈ S, ∫ r in (0 : ℝ)..t, L (P0 r ((0 : Pos d), κ • q c r)) =
      κ * ∑ c ∈ S, ∫ r in (0 : ℝ)..t, inner ℝ (yRep L P0 r) (q c r) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [inner_yRep]
  rw [show ((0 : Pos d), κ • q c r) = κ • ((0 : Pos d), q c r) by simp, map_smul, map_smul, smul_eq_mul]

/-- **L4 step 3b.** -/
theorem l4_phi : ∃ K1 K2 : ℝ, 0 ≤ K1 ∧ 0 ≤ K2 ∧
    ∀ {f₀ : Phase d → ℝ} {H Z : ℝ → Phase d → Phase d} {G F : ℝ → Pos d → Pos d} {t κ : ℝ},
    (∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F r)) → (∀ r, G r = κ • F r) →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → JC H → JC Z → (∀ r p, H r p = (p.2, G r p.1)) →
    (∀ u z, fderiv ℝ (Z u) z =
      1 - ∫ r in u..t, (fderiv ℝ (H r) (Z r z)).comp (fderiv ℝ (Z r) z)) →
    0 ≤ t → ∀ (k : ℕ) (z : Phase d) {P : ℝ → ℝ → Phase d →L[ℝ] Phase d}, Continuous (uncurry P) →
    (∀ u r, P u r = 1 - ∫ s in u..r, (fderiv ℝ (H s) (Z s z)).comp (P s r)) →
    ∀ (E : Fin (k + 2) → Phase d) (M : ℝ),
    (∀ r ∈ uIoc (0 : ℝ) t, ‖P 0 r‖ *
      ((K2 * ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℝ) *
            ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ (H r) (Z r y)) z‖ *
            ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ (Z r)) z‖ +
        (∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length ≠ k + 1),
          ‖iteratedFDeriv ℝ c.length (fderiv ℝ (G r)) (Z r z).1‖ *
            ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) (fun y => (Z r y).1) z‖) *
          ‖fderiv ℝ (Z r) z‖) * (∏ j, ‖Fin.init E j‖) * ‖E (Fin.last (k + 1))‖) ≤ M) →
    |iteratedFDeriv ℝ (k + 2) (f₀ ∘ Z 0) z E +
        κ * ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1),
          ∫ r in (0 : ℝ)..t, inner ℝ (yRep (fderiv ℝ f₀ (Z 0 z)) (P 0) r)
            (iteratedFDeriv ℝ (k + 2) (F r) (Z r z).1 (aRep Z c z r E))| ≤
      K1 * (∑ i ∈ Finset.range (k + 1), ((k + 1).choose (i + 1) : ℝ) *
        ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ f₀ (Z 0 y)) z‖ *
        ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ (Z 0)) z‖) * (∏ j, ‖E j‖) +
      ‖fderiv ℝ f₀ (Z 0 z)‖ * (M * t) := by
  obtain ⟨K1, K2, hK1, hK2, hrep⟩ := l4_rep (d := d)
  refine ⟨K1, K2, hK1, hK2, fun {f₀ H Z G F t κ} hF hGF hf₀ hH hZ hHG hvar ht k z P hP hPi E M hM => ?_⟩
  have h := hrep hf₀ hH hZ hHG hvar ht k z hP hPi E M hM
  have hq : ∀ c r, ((0 : Pos d), iteratedFDeriv ℝ (k + 2) (G r) (Z r z).1 (aRep Z c z r E)) =
      ((0 : Pos d), κ • iteratedFDeriv ℝ (k + 2) (F r) (Z r z).1 (aRep Z c z r E)) := fun c r => by
    rw [hGF r, iteratedFDeriv_const_smul_apply ((hF r).contDiffAt.of_le (le_top_nat (k + 2)))]
    rfl
  simp_rw [hq] at h
  rwa [topSum_eq] at h

end KineticRiesz.Impl.LaneD.L4Phi
