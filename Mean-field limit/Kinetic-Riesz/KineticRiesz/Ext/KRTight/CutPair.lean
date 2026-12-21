module
public import KineticRiesz.Ext.KRTight.CutCorrect
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology SchwartzMap
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct
variable {d m N : ℕ} {q : ℝ} {T : ℝ≥0}
  {ψ : Phase d → ℝ} {K : Pos d → Pos d} {χ : Pos d → ℝ}
  {Kl : ℕ → Pos d → Pos d} {φ : ℕ → ℝ → Pos d → Fin d → 𝓢(PhaseE d, ℂ)}
  {f : ℝ → Phase d → ℝ}

def cutValue (φ : ℕ → ℝ → Pos d → Fin d → 𝓢(PhaseE d, ℂ))
    (n : ℕ) (R : ℝ) (u : Hq d q) (x : Pos d) : Pos d :=
  WithLp.toLp 2 fun c =>
    KineticRiesz.Fluct.pairing (u : 𝓢'(PhaseE d,ℂ)) (φ n R x c)

theorem cutValue_continuous (hψ : IsPhaseCutoff ψ) (hl : IsSmoothTruncation K χ Kl)
    (hφ : IsTestFamily ψ Kl φ) (n : ℕ) {R : ℝ} (hR : 0 < R) :
    Continuous fun p : Hq d q × Pos d => cutValue φ n R p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c => ?_)
  exact (tag_pairing_continuous d q).comp
    (continuous_fst.prodMk ((tag_test_continuous hψ hl hφ n hR c).comp continuous_snd))

theorem cutValue_eq (hψ : IsPhaseCutoff ψ) (hl : IsSmoothTruncation K χ Kl)
    (hφ : IsTestFamily ψ Kl φ) (n : ℕ) {R : ℝ} (hR : 0 < R)
    {ρ : Phase d → ℝ} (hρ : IsProbDensity ρ) (Z : Config d N) (u : Hq d q)
    (hu : ∀ ξ : 𝓢(PhaseE d,ℂ), (u : 𝓢'(PhaseE d,ℂ)) ξ =
      ((Real.sqrt N)⁻¹ : ℂ) * ∑ j, (ξ (toE d (Z j)) - ∫ y, ξ (toE d y) * (ρ y : ℂ)))
    (x : Pos d) : cutValue φ n R u x = cutEmp (Kl n) ψ R ρ Z x := by
  let A := cutKernel (Kl n) ψ R x
  obtain ⟨C,hC⟩ := (hl n).2.1 0
  have ha : Continuous A := by
    unfold A cutKernel
    exact (hψ.1.continuous.comp (by fun_prop)).smul
      ((hl n).1.continuous.comp (continuous_const.sub continuous_fst))
  have hi : Integrable (fun y => ρ y • A y) := by
    refine (hρ.2.1.mul_const C).mono'
      (hρ.2.1.aestronglyMeasurable.smul ha.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hρ.1 y)]
    refine mul_le_mul_of_nonneg_left ?_ (hρ.1 y)
    unfold A
    rw [cutKernel,norm_smul, Real.norm_of_nonneg (hψ.2.1 _).1]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hψ.2.1 _).2).trans ?_
    simpa only [norm_iteratedFDeriv_zero] using hC (x - y.1)
  ext c
  let L : Pos d →L[ℝ] ℂ := Complex.ofRealCLM ∘L EuclideanSpace.proj c
  have he (z : Phase d) : φ n R x c (toE d z) = L (A z) := by
    rw [hφ n R hR]
    rfl
  have hm : (∫ y, φ n R x c (toE d y) * (ρ y : ℂ)) = L (∫ y, ρ y • A y) := by
    rw [← L.integral_comp_comm hi]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [he,L.map_smul,Complex.real_smul,mul_comm]
  have hf : (u : 𝓢'(PhaseE d,ℂ)) (φ n R x c) = L (cutEmp (Kl n) ψ R ρ Z x) := by
    rw [hu,hm,cutEmp,L.map_smul,Complex.real_smul,Complex.ofReal_inv,map_sum]
    simp only [he,map_sub,A]
  change ((u : 𝓢'(PhaseE d,ℂ)) (φ n R x c)).re = _
  rw [hf]
  rfl

#print axioms cutValue_eq
end KineticRiesz.Pro.Tagged
