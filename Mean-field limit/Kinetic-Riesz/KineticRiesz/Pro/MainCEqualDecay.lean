module
public import KineticRiesz.Pro.MainCEqualWindow
public import KineticRiesz.Pro.MainCEqualVariance
public import KineticRiesz.Pro.MainCEqualRate
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC.Equal
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.PairFlow

variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r b l R h t : ℝ}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ}

variable {e a c₀ c₁ c₂ κ p ξ γ h₀ s xs : ℝ}

theorem sigma_two {a g W : Phase d → ℝ} {C M : ℝ}
    (hg : Measurable g) (hn : ∀ z, 0 ≤ g z) (hw : ∀ z, 0 ≤ W z)
    (ha : IsLengthWitness W g a C) (hb : 0 < b) (hM : 0 ≤ M)
    (hm : ∫⁻ z, ENNReal.ofReal (W z) ≤ ENNReal.ofReal M) :
    eLpNorm (fun z => (a z+b)⁻¹) 2 (densMeas g) ≤ ENNReal.ofReal (Real.sqrt (|C| * M)) := by
  have hS : Measurable fun z => (a z+b)⁻¹ := by
    obtain ⟨_,h⟩ := ha.1
    exact (h.continuous.measurable.add measurable_const).inv
  refine ennreal_le_of_sq_le_sq ?_
  rw [← Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ hS.aestronglyMeasurable,
    ← ENNReal.ofReal_pow (by positivity),Real.sq_sqrt (by positivity),
    ENNReal.ofReal_mul (abs_nonneg _)]
  refine le_trans ?_ (mul_le_mul_right hm _)
  rw [densMeas,lintegral_withDensity_eq_lintegral_mul_non_measurable _ hg.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  have hS0 : 0 ≤ (a z+b)⁻¹ := inv_nonneg.mpr (add_nonneg (ha.2.1 z).1 hb.le)
  simp only [Pi.mul_apply]
  rw [Real.enorm_eq_ofReal hS0,← ENNReal.ofReal_pow hS0,← ENNReal.ofReal_mul (hn z)]
  exact (weight_sigma_bounds hb hw hn ha z).2

theorem variance_rate (hp : AllPowers 2 s xs e a c₀ c₁ c₂ κ p ξ γ)
    (hN : 2 ≤ N) (hh₀ : 0 < h₀) (hr : 0 < r) (hr1 : r ≤ 1)
    (hNr : (N:ℝ)^(-c₀) ≤ r) {CK E D : ℝ}
    (hCK : 0 ≤ CK) (hE : 0 ≤ E) (hD : 0 ≤ D) :
    let h := h₀ * r^a
    let b := bb 2 e κ N r
    let A := CK * (r^(0.46:ℝ))^(-alpha 2 e)
    let M := D * (h * r^(rho 2 e) * (b⁻¹+h/r))
    ((N:ℝ)-1)⁻¹ * Real.sqrt N * (2*(A*M*E)+2*(A*M)) ≤
      (4*CK*D*(E+1)*(h₀*(1+h₀))) * (N:ℝ)^(-γ) := by
  intro h b A M
  have hb : 0 ≤ b := by unfold b bb; exact le_max_of_le_left (by positivity)
  have hM : 0 ≤ M := by unfold M h; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  refine (mul_le_mul_of_nonneg_right (sqrt_ratio hN') (by positivity : 0 ≤ 2*(A*M*E)+2*(A*M))).trans ?_
  have he := mul_le_mul_of_nonneg_left (power_rate hp hN hh₀ hr hr1 hNr)
    (show 0 ≤ 4*CK*D*(E+1) by positivity)
  unfold M A b h
  convert he using 1 <;> ring

#print axioms variance_rate
#print axioms sigma_two
end KineticRiesz.Pro.MainC.Equal
