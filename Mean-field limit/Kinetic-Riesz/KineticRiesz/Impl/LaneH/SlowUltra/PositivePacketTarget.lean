module
public import KineticRiesz.Impl.LaneH.SlowUltra.SchwartzShift
public import KineticRiesz.Impl.LaneH.SlowUltra.PositiveRadial
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Operator.Prod
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH
open scoped ContDiff
variable {d : ℕ}

theorem iteratedFDeriv_comp_contraction {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    (f : SchwartzMap F ℝ) (x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right (f.smooth ⊤) _ (mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

def tensorSchwartz (c p : SchwartzMap (Pos d) ℝ) : SchwartzMap (Phase d) ℝ where
  toFun := fun z => c z.1 * p z.2
  smooth' := ((c.smooth ⊤).comp contDiff_fst).mul ((p.smooth ⊤).comp contDiff_snd)
  decay' := by
    intro k n
    choose C₀ hC₀pos hC₀ using fun i => c.decay 0 i
    choose Cₖ hCₖpos hCₖ using fun i => c.decay k i
    choose P₀ hP₀pos hP₀ using fun i => p.decay 0 i
    choose Pₖ hPₖpos hPₖ using fun i => p.decay k i
    simp only [pow_zero,one_mul] at hC₀ hP₀
    let A := fun i => n.choose i * (Cₖ i * P₀ (n-i) + C₀ i * Pₖ (n-i))
    refine ⟨∑ i ∈ Finset.range (n+1), A i,fun z => ?_⟩
    let L := ContinuousLinearMap.fst ℝ (Pos d) (Pos d)
    let R := ContinuousLinearMap.snd ℝ (Pos d) (Pos d)
    have hc (i : ℕ) : ‖iteratedFDeriv ℝ i (fun w : Phase d => c w.1) z‖ ≤
        ‖iteratedFDeriv ℝ i c z.1‖ :=
      iteratedFDeriv_comp_contraction L (ContinuousLinearMap.norm_fst_le _ _ _) c z i
    have hp (i : ℕ) : ‖iteratedFDeriv ℝ i (fun w : Phase d => p w.2) z‖ ≤
        ‖iteratedFDeriv ℝ i p z.2‖ :=
      iteratedFDeriv_comp_contraction R (ContinuousLinearMap.norm_snd_le _ _ _) p z i
    have hh := norm_iteratedFDeriv_mul_le ((c.smooth ⊤).comp contDiff_fst)
        ((p.smooth ⊤).comp contDiff_snd) z (n := n) (mod_cast le_top)
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have he : ‖z‖^k ≤ ‖z.1‖^k+‖z.2‖^k := by
      rw [Prod.norm_def]
      rcases le_total ‖z.1‖ ‖z.2‖ with hh | hh
      · rw [max_eq_right hh]; exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left hh]; exact le_add_of_nonneg_right (by positivity)
    let A₁ := ‖iteratedFDeriv ℝ i c z.1‖
    let A₂ := ‖iteratedFDeriv ℝ (n-i) p z.2‖
    calc
      _ ≤ (‖z.1‖^k+‖z.2‖^k) * ((n.choose i:ℝ)*A₁*A₂) := by
        gcongr
        · exact hc i
        · exact hp (n-i)
      _ = (n.choose i:ℝ) * ((‖z.1‖^k*A₁)*A₂+A₁*(‖z.2‖^k*A₂)) := by ring
      _ ≤ A i := by
        unfold A
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add (mul_le_mul (hCₖ i z.1) (hP₀ (n-i) z.2)
          (norm_nonneg _) (hCₖpos i).le) (mul_le_mul (hC₀ i z.1) (hPₖ (n-i) z.2)
          (by positivity) (hC₀pos i).le)

/-- The exact positive initial packet target is Schwartz, strictly positive
and normalized; the center velocity distribution may be singular. -/
theorem fCirc_positive_schwartz {c p : Pos d → ℝ} {G₀ : Phase d → ℝ} {U : Phase d → Pos d}
    (hG : IsProbDensity G₀) (hGm : Measurable G₀) (hU : AEMeasurable U (densMeas G₀))
    {M : ℝ} (hM : 0 ≤ M) (hUb : ∀ z ∈ tsupport G₀, ‖U z‖ ≤ M)
    (hc : IsProbDens c) (hp : IsProbDens p) (hpc : ∀ x, 0 < c x) (hpp : ∀ x, 0 < p x)
    (hSc : ∃ C : SchwartzMap (Pos d) ℝ, ⇑C = c) (hSp : ∃ P : SchwartzMap (Pos d) ℝ, ⇑P = p) :
    IsProbDensity (fCirc c p G₀ U) ∧ (∀ z, 0 < fCirc c p G₀ U z) ∧
      ∃ F : SchwartzMap (Phase d) ℝ, ⇑F = fCirc c p G₀ U := by
  obtain ⟨C,rfl⟩ := hSc
  obtain ⟨P,rfl⟩ := hSp
  let μ := (densMeas G₀).map U
  have : IsProbabilityMeasure (densMeas G₀) := isProbabilityMeasure_densMeas hG
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hU).2 ‹_›
  have hb := map_compl_closedBall_eq_zero hGm hU (fun z hz => hUb z (subset_tsupport _ hz))
  have hMb : ∀ᵐ u ∂μ, ‖u‖ ≤ M := by
    filter_upwards [hb] with u hu
    exact mem_closedBall_zero_iff.1 hu
  let P' := avgShiftSchwartz μ P hM hMb
  refine ⟨isProbDensity_fCirc hGm hG.1 hU hc hp P.continuous,?_,⟨tensorSchwartz C P',?_⟩⟩
  · obtain ⟨B,_,hB⟩ := P.decay 0 0
    exact fCirc_pos_of_forall hGm hG.1 hU P.continuous ⟨B,fun y =>
      (le_abs_self (P y)).trans (by simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hB y)⟩ hpc hpp
  · funext z
    exact (fCirc_eq hGm hG.1 hU P.continuous z).symm

end KineticRiesz.Impl.LaneH.SlowUltra
