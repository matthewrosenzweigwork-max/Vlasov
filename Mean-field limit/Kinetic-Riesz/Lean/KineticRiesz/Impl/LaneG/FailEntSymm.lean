module

public import KineticRiesz.LaneG.FailureLaw
public import KineticRiesz.Frozen.Shared.IsSymmetric

/-!
# th:failure (iv), node Fiv1b: the label average of a law with a density (lane F)

Source: sec:jointentropy, l.6439-6452: "For a given partition into groups, the central law and its
relative density under the full permutation average are understood with a uniform ordering within
each group. Different partitions have disjoint supports at the central time ... The upper density
bound after permutation is therefore divided by `M_N`."

Generic layer over a permutation-invariant reference `ν` (`IsSymmetric ν`; e.g. `prodLaw f N`):
* `map_comp_perm_withDensity`: relabelling a law with density `f` gives density `f(· ∘ σ⁻¹)`;
* `symmLaw_withDensity`: G's `symmLaw` of `ν.withDensity f` has density the label average of `f`;
* `symmDens_le`: if `h ≤ K` and at every `Z` at most `G` relabellings `Z ∘ σ` lie in the support
  of `h`, the averaged density is at most `G K / N!` (in the application `G = n! (m!)^n`, so the
  bound is `K / M_N`).

Provenance: `symmLaw` is G's staged definition (KineticRiesz.LaneG.FailureLaw, F6a); `IsSymmetric`
is the frozen shared definition.

Proof-internal helpers for th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal NNReal Nat

variable {d N : ℕ}

/-- Relabelling a law with a density. -/
theorem map_comp_perm_withDensity {ν : Measure (Config d N)} (hν : IsSymmetric ν)
    {f : Config d N → ℝ≥0∞} (hf : Measurable f) (σ : Equiv.Perm (Fin N)) :
    (ν.withDensity f).map (fun Z => Z ∘ σ) = ν.withDensity fun Z => f (Z ∘ σ.symm) := by
  have hg := measurable_comp_perm (d := d) σ
  have hg' := measurable_comp_perm (d := d) σ.symm
  ext A hA
  rw [Measure.map_apply hg hA, withDensity_apply _ (hg hA), withDensity_apply _ hA]
  conv_rhs => rw [← hν σ]
  rw [setLIntegral_map (f := fun W => f (W ∘ ⇑σ.symm)) hA (hf.comp hg') hg]
  refine setLIntegral_congr_fun (hg hA) (fun Z _ => ?_)
  simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

/-- The label average of a law with a density. -/
theorem symmLaw_withDensity {ν : Measure (Config d N)} (hν : IsSymmetric ν)
    {f : Config d N → ℝ≥0∞} (hf : Measurable f) :
    symmLaw (ν.withDensity f) = ν.withDensity fun Z =>
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹ *
        ∑ σ : Equiv.Perm (Fin N), f (Z ∘ σ.symm) := by
  have hfm : ∀ σ : Equiv.Perm (Fin N), Measurable fun Z : Config d N => f (Z ∘ σ.symm) :=
    fun σ => hf.comp (measurable_comp_perm σ.symm)
  ext A hA
  rw [symmLaw, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    withDensity_apply _ hA, lintegral_const_mul _ (Finset.measurable_sum _ fun σ _ => hfm σ),
    lintegral_finsetSum _ fun σ _ => hfm σ, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_comp_perm_withDensity hν hf σ, withDensity_apply _ hA]

/-- The averaged real density. -/
@[expose] def symmDens (h : Config d N → ℝ) (Z : Config d N) : ℝ :=
  ((N ! : ℕ) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), h (Z ∘ σ.symm)

theorem symmLaw_withDensity_ofReal {ν : Measure (Config d N)} (hν : IsSymmetric ν)
    {h : Config d N → ℝ} (hm : Measurable h) (h0 : ∀ Z, 0 ≤ h Z) :
    symmLaw (ν.withDensity fun Z => ENNReal.ofReal (h Z)) =
      ν.withDensity fun Z => ENNReal.ofReal (symmDens h Z) := by
  rw [symmLaw_withDensity hν hm.ennreal_ofReal]
  congr 1
  funext Z
  rw [symmDens, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun σ _ => h0 _, Fintype.card_perm, Fintype.card_fin,
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast N.factorial_pos), ENNReal.ofReal_natCast]

theorem symmDens_nonneg {h : Config d N → ℝ} (h0 : ∀ Z, 0 ≤ h Z) (Z : Config d N) :
    0 ≤ symmDens h Z :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ => h0 _)

theorem measurable_symmDens {h : Config d N → ℝ} (hm : Measurable h) :
    Measurable (symmDens h) :=
  (Finset.measurable_sum _ fun σ _ => hm.comp (measurable_comp_perm σ.symm)).const_mul _

/-- Disjoint relabelled supports: the averaged density is at most `G K / N!`. -/
theorem symmDens_le {h : Config d N → ℝ} (h0 : ∀ Z, 0 ≤ h Z) {K : ℝ} (hK : ∀ Z, h Z ≤ K)
    {G : ℕ} (hG : ∀ Z : Config d N,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => h (Z ∘ σ) ≠ 0).card ≤ G)
    (Z : Config d N) : symmDens h Z ≤ G * K / (N ! : ℕ) := by
  have hK0 : 0 ≤ K := (h0 Z).trans (hK Z)
  have hre : ∑ σ : Equiv.Perm (Fin N), h (Z ∘ σ.symm) = ∑ σ : Equiv.Perm (Fin N), h (Z ∘ σ) :=
    Equiv.sum_comp (Equiv.permCongr (Equiv.refl _) |>.trans (Equiv.inv _)) (fun σ => h (Z ∘ σ))
      |>.symm.trans (by rfl) |>.symm
  have hsum : ∑ σ : Equiv.Perm (Fin N), h (Z ∘ σ) ≤ G * K := by
    rw [← Finset.sum_filter_ne_zero]
    calc ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => h (Z ∘ σ) ≠ 0), h (Z ∘ σ)
        ≤ ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => h (Z ∘ σ) ≠ 0), K :=
          Finset.sum_le_sum fun σ _ => hK _
      _ = (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => h (Z ∘ σ) ≠ 0).card * K := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ G * K := mul_le_mul_of_nonneg_right (by exact_mod_cast hG Z) hK0
  have hN : (0 : ℝ) < (N ! : ℕ) := by exact_mod_cast N.factorial_pos
  rw [symmDens, hre, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hsum hN.le

end KineticRiesz.Impl.LaneG.FailEnt
