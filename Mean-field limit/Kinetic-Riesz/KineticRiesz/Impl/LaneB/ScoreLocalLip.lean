module

public import KineticRiesz.Impl.LaneB.ScoreBounds

/-!
# Local Lipschitz bounds for `ℓ[b]` and `σ[b]` on `b`-balls (lem:pair, eq:Bp row 8, l.1441-1446):
internal helper by lane D, handed over by C

`regScore_local_lip`: for `‖z' - z‖ ≤ b`,
`|ℓ[b](z') - ℓ[b](z)| ≤ C σ[b](z)² |z' - z|` and `|σ[b](z') - σ[b](z)| ≤ C σ[b](z)² |z' - z|`,
uniformly in `b ∈ (0,1]` and `t ∈ [0,T]`.
Route:
* `σ[b]` comparability on `b`-balls, from the uniformly Lipschitz `a_t` given by `glaeser`:
  `σ[b](y) ≤ (L+1) σ[b](z)`;
* the a.e. derivative bound `‖Dℓ[b]‖ ≤ C₄ σ[b]²` (`ScoreBounds.clause_deriv`), integrated along
  a.e. segment (`ForceC1.norm_sub_le_of_ae_fderiv_le`), then extended to every base point by continuity.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Metric Filter Topology
open KineticRiesz.LaneC.Sec2 (velScore IsScoreCutoff aAt densAt)
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneB.Vacuum

variable {d : ℕ}

namespace ScoreLocalLip

/-- `σ[b]` is comparable on `b`-balls: `σ[b](y) ≤ (L+1) σ[b](z)` for `‖y - z‖ ≤ b`. -/
theorem regSigma_le_of_near {a : Phase d → ℝ} {L : ℝ≥0} (haL : LipschitzWith L a)
    (ha0 : ∀ z, 0 ≤ a z) {b : ℝ} (hb : 0 < b) {y z : Phase d} (hyz : ‖y - z‖ ≤ b) :
    regSigma b a y ≤ (L + 1) * regSigma b a z := by
  have hlip : a z - a y ≤ L * ‖y - z‖ := by
    have := haL.dist_le_mul z y
    rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at this
    exact (le_abs_self _).trans this
  have hy := ha0 y
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hzb : 0 < a z + b := by linarith [ha0 z]
  have hyb : 0 < a y + b := by linarith
  unfold regSigma
  rw [← div_eq_mul_inv, le_div_iff₀ hzb, inv_mul_eq_div, div_le_iff₀ hyb]
  nlinarith [mul_le_mul_of_nonneg_left hyz hL0, mul_nonneg hL0 hy]

theorem continuous_regSigma {a : Phase d → ℝ} (haC : Continuous a) (ha0 : ∀ z, 0 ≤ a z)
    {b : ℝ} (hb : 0 < b) : Continuous (regSigma b a) :=
  (haC.add continuous_const).inv₀ fun z => (show (0 : ℝ) < a z + b by linarith [ha0 z]).ne'

end ScoreLocalLip

open ScoreBounds ScoreLocalLip

/-- lem:pair, eq:Bp (row 8, l.1441-1446): `ℓ[b]` and `σ[b]` are `C σ[b]²`-Lipschitz on `b`-balls. -/
theorem regScore_local_lip (hd : 2 ≤ d) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ}
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s) {w f₀ : Phase d → ℝ}
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : IsLengthWitness w f₀ a₀ C₀) {T : ℝ≥0} (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) :
    ∃ C : ℝ, ∀ b ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T,
      let a := aAt a₀ Z t
      ∀ z z' : Phase d, ‖z' - z‖ ≤ b →
        ‖regScore ψ b a (f t) z' - regScore ψ b a (f t) z‖ ≤ C * regSigma b a z ^ 2 * ‖z' - z‖ ∧
        |regSigma b a z' - regSigma b a z| ≤ C * regSigma b a z ^ 2 * ‖z' - z‖ := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  obtain ⟨Cg0, L, hG⟩ := glaeser hd hK2 hs hKb hr hw hf ha₀ hT hsol hZ
  obtain ⟨M, hM0, hM⟩ := psi_deriv_bound hψ
  set Cg := max Cg0 0 with hCgdef
  have hCg : 0 ≤ Cg := le_max_right _ _
  have hL0 : (0 : ℝ) ≤ L := L.2
  set C₄ := 4 * (Cg + M * L * Cg + Cg ^ 2) with hC₄
  have hC₄0 : 0 ≤ C₄ := mul_nonneg (by norm_num)
    (add_nonneg (add_nonneg hCg (mul_nonneg (mul_nonneg hM0 hL0) hCg)) (sq_nonneg Cg))
  refine ⟨C₄ * (L + 1) ^ 2 + L * (L + 1), fun b hb t ht => ?_⟩
  intro a z z' hzz
  have hb0 : 0 < b := hb.1
  obtain ⟨haL, hwit0, -⟩ := hG t ht
  have hwpos : ∀ z, 0 < shearWeight w t z := fun z => hw.1 _
  have hwit : IsLengthWitness (shearWeight w t) (f t) a Cg :=
    Glaeser.witness_mono hwpos (le_max_left _ _) hwit0
  obtain ⟨hu, huL⟩ := hsol.regular t ht
  have ha0 : ∀ z, 0 ≤ a z := fun z => (hwit.2.1 z).1
  have hσ : ∀ y, 0 < regSigma b a y := regSigma_pos ha0 hb0
  have hσc := continuous_regSigma haL.continuous ha0 hb0
  have hcmp := regSigma_le_of_near haL ha0 hb0 hzz
  have hn := norm_nonneg (z' - z)
  have hσz2 : 0 ≤ regSigma b a z ^ 2 := sq_nonneg _
  have hextra : 0 ≤ L * (L + 1) * regSigma b a z ^ 2 * ‖z' - z‖ := by positivity
  have hextra' : 0 ≤ C₄ * (L + 1) ^ 2 * regSigma b a z ^ 2 * ‖z' - z‖ := by positivity
  refine ⟨?_, ?_⟩
  · -- `ℓ[b]`: integrate `‖Dℓ[b]‖ ≤ C₄ σ[b]²` along segments
    set G := regScore ψ b a (f t) with hGdef
    set h := z' - z with hh
    have hGL : LocallyLipschitz G := regScore_locallyLipschitz hψ hb0 hu huL haL hwit
    have hK4 := clause_deriv hψ hb0 hM0 hM hu huL haL hCg hwit
    have hae := KineticRiesz.Impl.LaneA.ForceC1.norm_sub_le_of_ae_fderiv_le volume hGL
      (Ψ := fun y => C₄ * regSigma b a y ^ 2) hK4 h
    have hS : ∀ᵐ p ∂(volume : Measure (Phase d)), p ∈ univ →
        ‖G (p + h) - G p‖ ≤ C₄ * (L + 1) ^ 2 * regSigma b a p ^ 2 * ‖h‖ := by
      filter_upwards [hae] with p hp _
      refine (hp (C₄ * (L + 1) ^ 2 * regSigma b a p ^ 2) fun θ hθ => ?_).trans_eq (by ring)
      have hnear : ‖(p + θ • h) - p‖ ≤ b := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans hzz
      have h1 := regSigma_le_of_near haL ha0 hb0 hnear
      have h2 : regSigma b a (p + θ • h) ^ 2 ≤ ((L + 1) * regSigma b a p) ^ 2 :=
        pow_le_pow_left₀ (hσ _).le h1 2
      calc C₄ * regSigma b a (p + θ • h) ^ 2 ≤ C₄ * ((L + 1) * regSigma b a p) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 hC₄0
        _ = _ := by ring
    have hall : ‖G (z + h) - G z‖ ≤ C₄ * (L + 1) ^ 2 * regSigma b a z ^ 2 * ‖h‖ :=
      Glaeser.le_of_ae_le_on_open (μ := volume) isOpen_univ
      (g := fun p => ‖G (p + h) - G p‖)
      (h := fun p => C₄ * (L + 1) ^ 2 * regSigma b a p ^ 2 * ‖h‖)
      ((hGL.continuous.comp (continuous_id.add continuous_const)).sub hGL.continuous).norm
      (((continuous_const.mul (hσc.pow 2))).mul continuous_const) hS z (mem_univ _)
    have e : z + h = z' := by rw [hh]; abel
    rw [e] at hall
    exact hall.trans (by nlinarith)
  · -- `σ[b]`: `σ(z') - σ(z) = (a z - a z') σ(z) σ(z')`
    have hzb : a z + b ≠ 0 := (by linarith [ha0 z] : 0 < a z + b).ne'
    have hz'b : a z' + b ≠ 0 := (by linarith [ha0 z'] : 0 < a z' + b).ne'
    have hdiff : regSigma b a z' - regSigma b a z =
        (a z - a z') * (regSigma b a z * regSigma b a z') := by
      unfold regSigma
      field_simp
      ring
    have hlip : |a z - a z'| ≤ L * ‖z' - z‖ := by
      have := haL.dist_le_mul z z'
      rwa [Real.dist_eq, dist_eq_norm, norm_sub_rev] at this
    rw [hdiff, abs_mul, abs_of_pos (mul_pos (hσ z) (hσ z'))]
    calc |a z - a z'| * (regSigma b a z * regSigma b a z')
        ≤ (L * ‖z' - z‖) * (regSigma b a z * ((L + 1) * regSigma b a z)) :=
          mul_le_mul hlip (mul_le_mul_of_nonneg_left hcmp (hσ z).le)
            (mul_nonneg (hσ z).le (hσ z').le) (by positivity)
      _ = L * (L + 1) * regSigma b a z ^ 2 * ‖z' - z‖ := by ring
      _ ≤ _ := by nlinarith

end KineticRiesz.Impl.LaneB.Vacuum
