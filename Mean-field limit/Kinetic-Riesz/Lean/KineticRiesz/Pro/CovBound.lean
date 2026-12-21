module

public import KineticRiesz.Frozen.LaneG.CovFirstTwoAtOne
public import KineticRiesz.Frozen.LaneG.ExpectFirstAtOne
public import KineticRiesz.Frozen.LaneG.MixLaw
public import KineticRiesz.Pro.ThMainPaths

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.Cov
open MeasureTheory Filter Topology Set ProbabilityTheory
open KineticRiesz.LaneG KineticRiesz.LaneF KineticRiesz.Pro.ThMain
open scoped ENNReal NNReal BoundedContinuousFunction
variable {d M : ℕ} {s : ℝ} {φ : Pos d → ℝ}

def obs (s : ℝ) (φ : Pos d → ℝ) (i : Fin (M+2)) (Z : Config d (M+2)) :=
  φ ((particlePath (odeField s 1) 1 Z timeOne) i).1

theorem obs_meas (hs : 0 ≤ s) (hφ : Continuous φ) (i : Fin (M+2)) :
    Measurable (obs s φ i) :=
  hφ.measurable.comp (measurable_fst.comp
    (ContinuousMap.measurable_iff_eval.1 (trace_meas hs 1 i) timeOne))

theorem obs_perm (i : Fin (M+2)) (Z : Config d (M+2)) (σ : Equiv.Perm (Fin (M+2))) :
    obs s φ i (Z ∘ σ) = obs s φ (σ i) Z := by
  change φ ((pathOf (odeField s 1) 1 (Z ∘ σ) i timeOne).1) =
    φ ((pathOf (odeField s 1) 1 Z (σ i) timeOne).1)
  rw [trace_equiv]

theorem integrate_perm {P : Measure (Config d (M+2))} (hp : IsSymmetric P)
    (σ : Equiv.Perm (Fin (M+2))) {g : Config d (M+2) → ℝ} (hg : Measurable g) :
    (∫ Z, g (Z ∘ σ) ∂P) = ∫ Z, g Z ∂P := by
  have hm : Measurable (fun Z : Config d (M+2) => Z ∘ σ) := by fun_prop
  rw [← integral_map hm.aemeasurable hg.aestronglyMeasurable, hp σ]

theorem perm_pair (i j : Fin (M+2)) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin (M+2)), σ 0 = i ∧ σ 1 = j := by
  classical
  let τ : Equiv.Perm (Fin (M+2)) := Equiv.swap 0 i
  have hi : τ 0 = i := Equiv.swap_apply_left _ _
  have hj : τ.symm j ≠ 0 := by
    intro h
    exact hij (hi.symm.trans (by simpa using congrArg τ h.symm))
  have h01 : (0 : Fin (M+2)) ≠ 1 := by
    intro h
    have hh := congrArg Fin.val h
    simp only [Fin.val_zero] at hh
    have h1 : (1 : Fin (M+2)).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    omega
  let ρ : Equiv.Perm (Fin (M+2)) := Equiv.swap 1 (τ.symm j)
  refine ⟨ρ.trans τ,?_,?_⟩
  · change τ (ρ 0) = i
    rw [show ρ 0 = 0 from Equiv.swap_apply_of_ne_of_ne h01 hj.symm, hi]
  · change τ (ρ 1) = j
    rw [show ρ 1 = τ.symm j from Equiv.swap_apply_left _ _, Equiv.apply_symm_apply]

theorem obs_memLp {P : Measure (Config d (M+2))} [IsProbabilityMeasure P]
    (hs : 0 ≤ s) (hφ : Continuous φ) (hb : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (i : Fin (M+2)) :
    MemLp (obs s φ i) 2 P := by
  refine MemLp.of_bound (obs_meas hs hφ i).aestronglyMeasurable 1 (ae_of_all _ fun Z => ?_)
  have h := hb ((particlePath (odeField s 1) 1 Z timeOne) i).1
  change ‖φ _‖ ≤ 1
  simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2

theorem obs_mean {P : Measure (Config d (M+2))} (hP : IsSymmetric P)
    (hs : 0 ≤ s) (hφ : Continuous φ) (i : Fin (M+2)) :
    (∫ Z, obs s φ i Z ∂P) = ∫ Z, obs s φ (0 : Fin (M+2)) Z ∂P := by
  have h := integrate_perm hP (Equiv.swap 0 i) (obs_meas hs hφ (0 : Fin (M+2)))
  simpa only [obs_perm, Equiv.swap_apply_left] using h

theorem obs_product {P : Measure (Config d (M+2))} (hP : IsSymmetric P)
    (hs : 0 ≤ s) (hφ : Continuous φ) {i j : Fin (M+2)} (hij : i ≠ j) :
    (∫ Z, obs s φ i Z * obs s φ j Z ∂P) =
      ∫ Z, obs s φ (0 : Fin (M+2)) Z * obs s φ (1 : Fin (M+2)) Z ∂P := by
  obtain ⟨σ, hi, hj⟩ := perm_pair i j hij
  have hg : Measurable (fun Z : Config d (M+2) => obs s φ 0 Z * obs s φ 1 Z) :=
    (obs_meas hs hφ (0 : Fin (M+2))).mul (obs_meas hs hφ 1)
  have h := integrate_perm hP σ hg
  simpa only [obs_perm, hi, hj] using h

/-- Squaring the sum of centered observations gives a one-sided finite-size covariance bound.
We use the simpler diagonal bound 1 in place of 1/4; the error still vanishes. -/
theorem cov_lower {P : Measure (Config d (M+2))} [IsProbabilityMeasure P]
    (hP : IsSymmetric P) (hs : 0 ≤ s) (hφ : Continuous φ)
    (hb : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    -(1 / ((M : ℝ)+1)) ≤ covFirstTwoAtOne s φ P := by
  classical
  let m : ℝ := ∫ Z, obs s φ (0 : Fin (M+2)) Z ∂P
  let c : ℝ := covFirstTwoAtOne s φ P
  let X := fun (i : Fin (M+2)) Z => obs s φ i Z - m
  have hm0 : 0 ≤ m := integral_nonneg fun _ => (hb _).1
  have hm1 : m ≤ 1 := by
    calc
      _ ≤ ∫ _ : Config d (M+2), (1 : ℝ) ∂P :=
        integral_mono ((obs_memLp hs hφ hb (0 : Fin (M+2))).integrable (by norm_num))
          (integrable_const 1) (fun _ => (hb _).2)
      _ = _ := by simp
  have hlp (i : Fin (M+2)) : MemLp (X i) 2 P :=
    (obs_memLp hs hφ hb i).sub (memLp_const m)
  have hi (i j : Fin (M+2)) : Integrable (fun Z => X i Z * X j Z) P :=
    (hlp i).integrable_mul (hlp j)
  have hsquare (i : Fin (M+2)) : (∫ Z, X i Z * X i Z ∂P) ≤ 1 := by
    calc
      _ ≤ ∫ _ : Config d (M+2), (1 : ℝ) ∂P := integral_mono (hi i i) (integrable_const 1) (by
        intro Z
        have h := hb ((particlePath (odeField s 1) 1 Z timeOne) i).1
        have hlo : -1 ≤ X i Z := by dsimp [X,obs]; linarith
        have hhi : X i Z ≤ 1 := by dsimp [X,obs]; linarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ 1 + X i Z by linarith)])
      _ = _ := by simp
  have hc (i j : Fin (M+2)) (hij : i ≠ j) : (∫ Z, X i Z * X j Z ∂P) = c := by
    obtain ⟨σ, hσ₀, hσ₁⟩ := perm_pair i j hij
    have hg : Measurable (fun Z : Config d (M+2) =>
        (obs s φ 0 Z - m) * (obs s φ 1 Z - m)) :=
      ((obs_meas hs hφ (0 : Fin (M+2))).sub (measurable_const (a := m))).mul
        ((obs_meas hs hφ 1).sub (measurable_const (a := m)))
    have h := integrate_perm hP σ hg
    simp only [obs_perm, hσ₀, hσ₁] at h
    change (∫ Z, (obs s φ i Z - m) * (obs s φ j Z - m) ∂P) = c
    rw [h]
    simp only [c, covFirstTwoAtOne, covariance]
    change (∫ Z, (obs s φ 0 Z - m) * (obs s φ 1 Z - m) ∂P) =
      ∫ Z, (obs s φ 0 Z - m) * (obs s φ 1 Z - (∫ W, obs s φ 1 W ∂P)) ∂P
    rw [obs_mean hP hs hφ (1 : Fin (M+2))]
  have hrow (i : Fin (M+2)) : (∑ j, ∫ Z, X i Z * X j Z ∂P) ≤ 1 + ((M:ℝ)+1) * c := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hcard : ((Finset.univ : Finset (Fin (M+2))).erase i).card = M+1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    rw [Finset.sum_congr rfl (g := fun _ => c) (fun j hj => hc i j (Finset.ne_of_mem_erase hj).symm),
      Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    linarith [hsquare i]
  have htot : 0 ≤ (∑ i : Fin (M+2), ∑ j, ∫ Z, X i Z * X j Z ∂P) := by
    have hinner (i : Fin (M+2)) : Integrable (fun Z => ∑ j, X i Z * X j Z) P :=
      integrable_finsetSum _ (fun j _ => hi i j)
    calc
      0 ≤ ∫ Z, (∑ i, X i Z) * (∑ j, X j Z) ∂P :=
        integral_nonneg (fun _ => mul_self_nonneg _)
      _ = _ := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [integral_finsetSum _ (fun i _ => hinner i)]
        congr 1
        funext i
        exact integral_finsetSum _ (fun j _ => hi i j)
  have hh := htot.trans (Finset.sum_le_sum (fun i _ => hrow i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_ofNat] at hh
  have hfac : 0 < (M : ℝ) + 2 := by positivity
  have hz : 0 ≤ 1 + ((M : ℝ)+1) * c := nonneg_of_mul_nonneg_right hh hfac
  have hpos : 0 < (M : ℝ)+1 := by positivity
  rw [← neg_div]
  exact (div_le_iff₀ hpos).2 (by linarith)

end KineticRiesz.Pro.Cov
