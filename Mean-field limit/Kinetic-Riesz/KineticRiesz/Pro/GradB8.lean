module
public import KineticRiesz.Impl.LaneC.PropGradientInterQEnd2

/-! G8. Transfer the last two estimates of hilbert_bounds to the actual
displayed field with arbitrary source set. As in afield_hilbert, use the
truncated affine multiplier and remove both endpoints before summing. -/
set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ}
variable (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)


include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
theorem q_field_fourth (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) (he : 0 < e) (he2 : e < 1 / 2)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ (S : Finset (Fin N)) (Achoice : Bool) (i j : Fin N),
      let A := fun (z : Phase d) (Y : Config d N) =>
        Afield K χ r₀ M δ H (alpha d e) f Zf S (Function.update Y i z) i j t Achoice
      (∫⁻ Y, (∫⁻ z, ‖A z Y‖ₑ ^ 2 * ENNReal.ofReal (shearWeight w t z)) ^ 2 ∂(densAtN f t N) ≤
        ENNReal.ofReal ((C * ((N : ℝ)^(-(1/2 : ℝ)) * H^(-e))) ^ 4)) ∧
      (∫⁻ Y, (∫⁻ z, ‖H • fderiv ℝ (fun v : Pos d => A (z.1, v) Y) z.2‖ₑ ^ 2 *
          ENNReal.ofReal (shearWeight w t z)) ^ 2 ∂(densAtN f t N) ≤
        ENNReal.ofReal ((C * ((N : ℝ)^(-(1/2 : ℝ)) * H^(3/2 : ℝ) * M^(-(1 - xStar e)))) ^ 4)) := by
  obtain ⟨C, hC, N₀, hbd⟩ := hilbert_bounds hd35 K s hs hK2 CK hKb hr w f₀ hw hf₀ T hT f Φ hsol Zf hZ χ hχ
    r₀ hr₀ hr₀d e κ K₀ hκ hαs he he2 δ hδ0 hδ1
  refine ⟨C,hC,N₀,fun N hN H M hR t ht S Achoice i j => ?_⟩
  intro A
  have hH : 0 < H := shiftRegime_H_pos hR
  set ξ : ℝ → ℝ := fun u => if Achoice then 1 else max 0 (min 1 (1 - (t - u) / H)) with hξd
  have hξm : Measurable ξ := by
    cases Achoice
    · simp only [hξd, Bool.false_eq_true, ite_false]
      exact (continuous_const.max (continuous_const.min
        (continuous_const.sub ((continuous_const.sub continuous_id).div_const H)))).measurable
    · simp only [hξd, ite_true]
      exact measurable_const
  have hξ : ∀ u, |ξ u| ≤ 1 := by
    intro u
    cases Achoice
    · simp only [hξd, Bool.false_eq_true, ite_false]
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le (by norm_num) (min_le_left _ _)
    · simp [hξd]
  let I₂ := S.filter (fun k => k ≠ i ∧ k ≠ j)
  have hi : i ∉ I₂ := by simp [I₂]
  have hj : j ∉ I₂ := by simp [I₂]
  have he (z : Phase d) (Y : Config d N) :
      A z Y = ((N : ℝ) - 1)⁻¹ • ∑ k ∈ I₂, H⁻¹ • ∫ u in (max (t - H) 0)..t,
        ξ u • Lsharp K χ r₀ M N δ H (alpha d e) (f u) (flowAt Zf u t z) (flowAt Zf u t (Y k)) := by
    refine Eq.trans ?_ (Afield_update_eq K χ r₀ M δ H (alpha d e) f Zf I₂ i j hi hj Y z t hH ht.1 Achoice
      (fun k _ => Lsharp_intervalIntegrable hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀
        (shiftRegime_M_pos hR) δ hH (alpha d e) (Function.update Y i z) i k ht))
    simp only [A, Afield, Vshift, Ushift, Bfield, I₂, Finset.filter_filter, and_self]
  simp_rw [he]
  exact (hbd N hN H M hR t ht I₂ ξ hξm hξ).2

#print axioms q_field_fourth
end KineticRiesz.Impl.LaneC.PropGradientAux
