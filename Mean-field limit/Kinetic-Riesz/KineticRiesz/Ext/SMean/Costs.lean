module
public import KineticRiesz.Ext.SMean.Pad
public import KineticRiesz.Ext.SMean.Short
public import KineticRiesz.Ext.KRFluct.Param
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct

variable {d k : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
local notation "I" => Icc (0:ℝ) T
variable {χ : Pos d → ℝ} {Kl : ℕ → Pos d → Pos d}

def shortCost (K : Pos d → Pos d) (χ : Pos d → ℝ) (f : ℝ → Phase d → ℝ)
    (T : ℝ≥0) (m : ℕ → ℕ) (i : Fin k) (n : ℕ) (t : Icc (0:ℝ) T)
    (Z : Config d (k+n)) : ℝ :=
  ‖(Real.sqrt (k+n:ℕ) / ((k+n:ℕ)-1:ℝ)) • ∑ j ∈ Finset.univ.erase (Fin.castAdd n i),
    drift (short K χ (m n)) (f t) (Z (Fin.castAdd n i)) (Z j)‖

def smoothCost (K : Pos d → Pos d) (χ : Pos d → ℝ) (Kl : ℕ → Pos d → Pos d)
    (f : ℝ → Phase d → ℝ) (T : ℝ≥0) (a : ℕ → ℕ) (i : Fin k) (n : ℕ)
    (t : Icc (0:ℝ) T) (Z : Config d (k+n)) : ℝ :=
  ‖(Real.sqrt (k+n:ℕ) / ((k+n:ℕ)-1:ℝ)) • ∑ j ∈ Finset.univ.erase (Fin.castAdd n i),
    (drift (truncated K χ (a n)) (f t) (Z (Fin.castAdd n i)) (Z j) -
     drift (Kl (a n)) (f t) (Z (Fin.castAdd n i)) (Z j))‖

theorem drift_meas_family (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {L : Pos d → Pos d} (hL : Measurable L)
    {A : Type*} [MeasurableSpace A] {t : A → I} {x y : A → Phase d}
    (ht : Measurable t) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun z => drift L (f (t z)) (x z) (y z)) := by
  let F (z : A) (v : Phase d) := L ((x z).1 - v.1)
  have hm : Measurable (Function.uncurry F) :=
    hL.comp ((measurable_fst.comp (hx.comp measurable_fst)).sub (measurable_fst.comp measurable_snd))
  have h := meas_int hsol (measurable_subtype_coe.comp ht) hm
  have he (z : A) : (clampT T ((t z):ℝ)) = t z :=
    Subtype.ext (congrArg Subtype.val (projIcc_of_mem T.2 (t z).2))
  have he' (z : A) : (∫ v, F z v ∂densMeas (f (t z))) = vlasovForce L (f (t z)) (x z).1 := by
    unfold densMeas
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (hsol.regular _ (t z).2).1.continuous.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun v => by
      simp only [F, ENNReal.toReal_ofReal (hsol.nonneg _ (t z).2 v)])
  simp only [Function.comp_apply,he,he'] at h
  exact (hL.comp ((measurable_fst.comp hx).sub (measurable_fst.comp hy))).sub h

theorem short_meas (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hχ : IsRadialCutoff χ)
    (m : ℕ → ℕ) (i : Fin k) (n : ℕ) :
    Measurable (Function.uncurry (shortCost K χ f T m i n)) := by
  have hm : Measurable (short K χ (m n)) := by
    have hcm := hχ.1.continuous.measurable
    have hkm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
    unfold short
    fun_prop
  unfold Function.uncurry shortCost
  apply Measurable.norm
  refine Measurable.const_smul (g := fun p : I × Config d (k+n) =>
    ∑ j ∈ Finset.univ.erase (Fin.castAdd n i), drift (short K χ (m n)) (f p.1)
      (p.2 (Fin.castAdd n i)) (p.2 j)) ?_ (Real.sqrt (k+n:ℕ) / ((k+n:ℕ)-1:ℝ))
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  exact drift_meas_family hsol hm measurable_fst
    ((measurable_pi_apply _).comp measurable_snd) ((measurable_pi_apply _).comp measurable_snd)

theorem smooth_meas (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hχ : IsRadialCutoff χ)
    (hKl : IsSmoothTruncation K χ Kl) (a : ℕ → ℕ) (i : Fin k) (n : ℕ) :
    Measurable (Function.uncurry (smoothCost K χ Kl f T a i n)) := by
  have hm : Measurable (truncated K χ (a n)) := by
    have hcm := hχ.1.continuous.measurable
    have hkm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
    unfold truncated
    fun_prop
  unfold Function.uncurry smoothCost
  apply Measurable.norm
  refine Measurable.const_smul (g := fun p : I × Config d (k+n) =>
    ∑ j ∈ Finset.univ.erase (Fin.castAdd n i),
      (drift (truncated K χ (a n)) (f p.1) (p.2 (Fin.castAdd n i)) (p.2 j) -
       drift (Kl (a n)) (f p.1) (p.2 (Fin.castAdd n i)) (p.2 j))) ?_
         (Real.sqrt (k+n:ℕ) / ((k+n:ℕ)-1:ℝ))
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  exact (drift_meas_family hsol hm measurable_fst
    ((measurable_pi_apply (Fin.castAdd n i)).comp measurable_snd) ((measurable_pi_apply j).comp measurable_snd)).sub
    (drift_meas_family hsol (hKl (a n)).1.continuous.measurable measurable_fst
      ((measurable_pi_apply (Fin.castAdd n i)).comp measurable_snd) ((measurable_pi_apply j).comp measurable_snd))
#print axioms smooth_meas
#print axioms short_meas
end KineticRiesz.Pro.Tagged
