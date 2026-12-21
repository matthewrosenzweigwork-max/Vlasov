module
public import KineticRiesz.Ext.KRDJ.Pairing
public import KineticRiesz.Ext.KRDJ.Cut

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal ComplexConjugate
namespace KineticRiesz.Pro.DJ
open KineticRiesz.Impl.LaneE.Criterion
attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos
  isAddHaarMeasure_volume_phase isAddHaarMeasure_volume_rconfig isAddHaarMeasure_volume_config


variable {d N : ℕ} {K : Pos d → Pos d} {T : ℝ}
  {uT : Config d N → ℂ} {u : ℝ → Config d N → ℂ}
local notation "Y" => Config d N
local notation "Z" => ℝ × Config d N


namespace GlobalFlow

theorem weak_mean {R : ℝ} (hR : 1 ≤ R) (hK : ContDiffOn ℝ 2 K {0}ᶜ)
    (X : GlobalFlow (newtonField (N := N) (truncK R K)))
    {t s L : ℝ} (hu : IsBackwardWeakSol K t uT u)
    {ψ : Y → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hac : tsupport a ⊆ Icc s L) (hat : a t = 1)
    (hsep : ∀ p ∈ tsupport (X.test ψ), p.1 ∈ Icc s L → p.2 ∈ sepZone R) :
    (∫ r in Iic t, ((_root_.deriv a r : ℝ) : ℂ) * (∫ z, X.slice ψ r z * u r z)) =
      (∫ z, X.slice ψ t z * uT z) := by
  let μ := (volume.restrict (Iic t)).prod (volume : Measure Y)
  let G (p : Z) : ℝ := a p.1 * X.test ψ p
  let D (p : Z) : ℝ := _root_.deriv a p.1 * X.test ψ p
  have hg : ContDiff ℝ 1 G := (ha.comp contDiff_fst).mul (X.test_c1 hψ)
  have hB := X.test_compact hc (isCompact_Icc (a:=s) (b:=L))
  have H {b : ℝ → ℝ} (hb : tsupport b ⊆ Icc s L) :
      tsupport (fun p : Z => b p.1 * X.test ψ p) ⊆
        tsupport (X.test ψ) ∩ (Icc s L ×ˢ univ) := by
    apply closure_minimal _ hB.isClosed
    intro p hp
    exact ⟨subset_tsupport _ (right_ne_zero_of_mul hp),
      hb (subset_tsupport _ (left_ne_zero_of_mul hp)),mem_univ _⟩
  have hg' : HasCompactSupport G := hB.of_isClosed_subset (isClosed_tsupport _) (H hac)
  have hd' : HasCompactSupport D :=
    hB.of_isClosed_subset (isClosed_tsupport _) (H ((tsupport_deriv_subset).trans hac))
  have hd : Continuous D :=
    ((ha.continuous_deriv le_rfl).comp continuous_fst).mul (X.test_c1 hψ).continuous
  have he (p : Z) :
      fderiv ℝ G p (1, newtonField K p.2) = D p := by
    have hF := (ha.differentiable one_ne_zero p.1).hasDerivAt.hasFDerivAt.comp p
      (hasFDerivAt_fst (𝕜:=ℝ) (E:=ℝ) (F:=Y))
    have hz := (X.test_c1 hψ).differentiable one_ne_zero p
    have hx' : fderiv ℝ G p = _ := (hF.mul hz.hasFDerivAt).fderiv
    rw [hx']
    have hz' : a p.1 * fderiv ℝ (X.test ψ) p (1, newtonField K p.2) = 0 := by
      by_cases ha' : a p.1 = 0
      · rw [ha',zero_mul]
      by_cases hx : fderiv ℝ (X.test ψ) p = 0
      · simp [hx]
      have h := tsupport_fderiv_subset ℝ (subset_tsupport _ hx)
      have hv : newtonField K p.2 = newtonField (truncK R K) p.2 :=
        (sepZone_eq (zero_lt_one.trans_le hR) _ _ (hsep p h (hac (subset_tsupport _ ha')))).symm
      rw [hv,X.test_eq hψ,mul_zero]
    simp [D,hz']
    <;> ring
  have hV : ContinuousOn (newtonField (N:=N) K) (sepZone R) :=
    (trunc_c1 N ((N:ℝ)-1)⁻¹ (zero_lt_one.trans_le hR) hK).continuous.continuousOn.congr
      (fun _ h => (sepZone_eq (zero_lt_one.trans_le hR) _ _ h).symm)
  have hw := weak_c1 hu (isOpen_sepZone R) hV hg hg' (fun p hp =>
    hsep p (H hac hp).1 (H hac hp).2.1)
  have hi : Integrable (fun p : Z => (D p : ℂ) * u p.1 p.2) μ := by
    have hi := (Complex.continuous_ofReal.comp hd).integrable_of_hasCompactSupport
      (μ := volume) (hd'.comp_left (g:=Complex.ofReal) (by simp))
    exact (hi.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).mul_bdd
      hu.2.1 (bound_ae (spacetime_lp hu))
  simp_rw [he] at hw
  rw [integral_prod _ hi] at hw
  simpa only [G,D,slice,hat,one_mul,Complex.ofReal_mul,mul_assoc,integral_const_mul] using hw
end GlobalFlow
#print axioms GlobalFlow.weak_mean
end KineticRiesz.Pro.DJ
