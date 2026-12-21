module

public import KineticRiesz.Pro.ThMainRegBase

/-!
# Regularity of the restored density in th:main

One choice of the residual works for every regularity clause.
-/
set_option autoImplicit false

@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.ThMain

open KineticRiesz.LaneF
variable {d q N : ℕ} {hq : 2 * q ≤ d} {s a : ℝ} {f₀ μ w : Phase d → ℝ}

theorem product_lip (hw : LocallyLipschitz w) (S : Finset (Fin N)) :
    LocallyLipschitz (fun Z : Config d N => ∏ i ∈ S, w (Z i)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact (contDiff_const (𝕜 := ℝ) (n := 1)).locallyLipschitz
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    have hx : ContDiff ℝ 1 (fun Z : Config d N => Z i) := by fun_prop
    have hm : ContDiff ℝ 1 (fun x : ℝ × ℝ => x.1 * x.2) := by fun_prop
    exact hm.locallyLipschitz.comp ((hw.comp hx.locallyLipschitz).prodMk ih)

theorem product_holder {k : ℕ} {η : ℝ≥0} (he : η ≤ 1)
    (hw : LocHolderCk k η w) (S : Finset (Fin N)) :
    LocHolderCk k η (fun Z : Config d N => ∏ i ∈ S, w (Z i)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact Holder.smooth contDiff_const he
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    let L : Config d N →L[ℝ] Phase d := ContinuousLinearMap.proj i
    have hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ × ℝ => x.1 * x.2) := by fun_prop
    exact Holder.post he (Holder.pair (Holder.pre he hw L) ih) hm

theorem restored_regular (hf : IsRotationAdmissible s q hq f₀)
    (hμ : IsProbDensity μ) (hμs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ)
    (_hμc : HasCompactSupport μ) (ha : 0 < a) (ha1 : a < 1)
    (hle : ∀ᵐ z ∂volume, a * μ z ≤ f₀ z) :
    ∃ w : Phase d → ℝ, IsProbDensity w ∧ Measurable w ∧
      (∀ᵐ z ∂volume, a * μ z + (1-a) * w z = f₀ z) ∧
      ∀ N (P : Config d N → ℝ), (∀ Z, 0 ≤ P Z) →
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P → HasCompactSupport P →
        let Q := fun Z => a * P Z + (1-a) * ∏ i, w (Z i)
        LowerSemicontinuous Q ∧
        (Continuous f₀ → Continuous Q) ∧
        (LocallyLipschitz f₀ → LocallyLipschitz Q) ∧
        (∀ k : ℕ, ContDiff ℝ k f₀ → ContDiff ℝ k Q) ∧
        (∀ (k : ℕ) (η : ℝ≥0), 0 < η → η ≤ 1 → LocHolderCk k η f₀ → LocHolderCk k η Q) ∧
        (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Q) ∧
        (HasCompactSupport f₀ → HasCompactSupport Q) := by
  obtain ⟨w, hw, hlsc, hmix, hrep, hcomp⟩ :=
    residual_density hf hμ hμs.continuous ha ha1 hle
  refine ⟨w, hw, hlsc.measurable, hmix, ?_⟩
  intro N P _hP0 hPs hPc
  let R := fun x : ℝ × ℝ => (x.1 - a * x.2) / (1-a)
  let M := fun x : ℝ × ℝ => a * x.1 + (1-a) * x.2
  have hR : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) R := by unfold R; fun_prop
  have hM : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) M := by unfold M; fun_prop
  have hdiff : ∀ n : WithTop ℕ∞, n ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) →
      ContDiff ℝ n f₀ → ContDiff ℝ n (fun Z => a * P Z + (1-a) * ∏ i, w (Z i)) := by
    intro n hn hfn
    have hwd : ContDiff ℝ n w := by
      rw [hrep hfn.continuous]
      exact (hR.of_le hn).comp (hfn.prodMk (hμs.of_le hn))
    have hpd : ContDiff ℝ n P := hPs.of_le hn
    fun_prop
  have h1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    by exact_mod_cast (show (1 : ℕ∞) ≤ ⊤ from le_top)
  refine ⟨?_, ?_, ?_, ?_, ?_, hdiff _ le_rfl, ?_⟩
  · exact (continuous_const.mul hPs.continuous).lowerSemicontinuous.add
      (lsc_mul_nonneg continuous_const.lowerSemicontinuous (product_lsc hlsc hw.1 Finset.univ)
        (fun _ => sub_nonneg.mpr ha1.le) (fun _ => Finset.prod_nonneg fun _ _ => hw.1 _))
  · intro hc
    exact (hdiff 0 (by simp) (contDiff_zero.mpr hc)).continuous
  · intro hl
    have hwl : LocallyLipschitz w := by
      rw [hrep hl.continuous]
      exact (hR.of_le h1).locallyLipschitz.comp
        (hl.prodMk (hμs.of_le h1).locallyLipschitz)
    exact (hM.of_le h1).locallyLipschitz.comp
      ((hPs.of_le h1).locallyLipschitz.prodMk (product_lip hwl Finset.univ))
  · intro k
    exact hdiff _ (by exact_mod_cast (show (k : ℕ∞) ≤ ⊤ from le_top))
  · intro k η _ he hh
    have hwh : LocHolderCk k η w := by
      rw [hrep hh.1.continuous]
      exact Holder.post he (Holder.pair hh (Holder.smooth hμs he)) hR
    exact Holder.post he
      (Holder.pair (Holder.smooth hPs he) (product_holder he hwh Finset.univ)) hM
  · intro hc
    have h1' : HasCompactSupport (fun Z => a * P Z) :=
      HasCompactSupport.comp_left (g := fun x : ℝ => a * x) hPc (mul_zero a)
    have hprod : HasCompactSupport (fun Z : Config d N => ∏ i, w (Z i)) :=
      product_support (hcomp hc)
    have h2' : HasCompactSupport (fun Z : Config d N => (1 - a) * ∏ i, w (Z i)) :=
      HasCompactSupport.comp_left (g := fun x : ℝ => (1 - a) * x) hprod (mul_zero (1 - a))
    exact h1'.add h2'

#print axioms restored_regular
end KineticRiesz.Pro.ThMain
