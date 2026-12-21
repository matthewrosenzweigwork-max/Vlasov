module

public import KineticRiesz.Impl.LaneA.LemEstCloseCore
public import KineticRiesz.Impl.LaneA.B2Export
public import KineticRiesz.Impl.LaneA.LemEstAngMom
public import KineticRiesz.Impl.LaneA.BumpIdent
public import KineticRiesz.Impl.LaneE.X5b

/-!
# lem:est LE-9b, part 1 wiring (author A): the reference flow is the Vlasov flow of the bump solution

For bump data and `ofReal T_* < T_max`, every rough solution `Φ ∈ IsRieszCharSol s f₀ T_*` satisfies the
characteristic ODE with the field `E_t = rieszField s ((pushDensity f₀ Φ t).map fst)` (`ref_hasDeriv`, via the
smooth solution on `[0,b]`, `b > T_*`, and uniqueness for bump data), and B2 (`rieszCharSol_bump_smooth`,
the unconditional staged export, PRD-67 P-6) gives a transported density `f_t` with uniform bounds; the field is
then uniformly bounded and Lipschitz (`ref_data`). With grid weights summing to one, `compFlow_close_ref`
is the C⁰ closeness of LE-9b (1) with a constant `A` chosen before `N`, `Ψ` and `a` (PRD-67 P-2).
Route context: Workers/A/notes/LE9B_ROUTE.txt.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstCloseRef

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

variable {d : ℕ}

/-- The rough solution for bump data satisfies the characteristic ODE in derivative form. -/
theorem ref_hasDeriv (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) {q : ℕ}
    {hq : 2 * q ≤ d} {c : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq c h f₀) {Tst : ℝ}
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f₀ Tst Φ) :
    ∀ z, ∀ t ∈ Icc (0 : ℝ) Tst, HasDerivWithinAt (fun u => Φ u z)
      ((Φ t z).2, rieszField s ((pushDensity f₀ Φ t).map Prod.fst) (Φ t z).1) (Icc 0 Tst) t := by
  intro z t ht
  have hTst0 : 0 ≤ Tst := ht.1.trans ht.2
  have hsd1 : s + 1 < d := by linarith
  have hs := KineticRiesz.Impl.LaneE.X5b.lemRange_of hs0 hsd1
  have hf0 : ∀ z, 0 ≤ f₀ z := LaneA.bumpWith_nonneg hbump
  have hcs : HasCompactSupport f₀ := LaneA.bumpWith_hasCompactSupport hbump
  have hL := LemEst.ofReal_lt_smoothLifespanFwd hd hs0 hsd hbump hΦ
  obtain ⟨b, hb⟩ := lt_iSup_iff.1 hL
  obtain ⟨⟨f, hf⟩, hb'⟩ := lt_iSup_iff.1 hb
  have hTb : Tst < (b : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal] at hb'
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hTst0).1 hb'
  have hb0 : 0 < (b : ℝ) := lt_of_le_of_lt hTst0 hTb
  obtain ⟨Φ', hΦ'⟩ := KineticRiesz.Impl.LaneE.X5b.exists_charFlow hs hb0 hf
  have hΦ'b := KineticRiesz.Impl.LaneE.X5b.isRieszCharSol_of_smooth hs0 hsd1 hf0 hcs hb0 hf hΦ'
  have heq := LaneA.rieszCharSol_eqOn_of_bump hd hs0 hsd hbump hΦ
    (LaneA.rieszCharSol_mono hΦ'b hTb.le)
  obtain ⟨R, hR⟩ := KineticRiesz.Impl.LaneE.X5b.sol_nonneg_and_support hs hf0 hcs hb0 hf hΦ'
  have hsub : Icc (0 : ℝ) Tst ⊆ Icc 0 b := Icc_subset_Icc_right hTb.le
  have htb := hsub ht
  have hder := KineticRiesz.Impl.LaneE.X5b.charFlow_hasDeriv hb0 hΦ' z htb
  have hF : LaneD.LocalKappa.extField s hb0.le f t =
      rieszField s ((pushDensity f₀ Φ t).map Prod.fst) := by
    rw [LaneD.LocalKappa.extField_of_mem s hb0.le f htb,
      ← KineticRiesz.Impl.LaneE.X5b.rieszField_marginal_eq hs0 hsd1 hb0 hf hΦ' hR htb]
    simp only [pushDensity, heq t ht]
  rw [hF, ← heq t ht] at hder
  exact (hder.mono hsub).congr (fun u hu => congrFun (heq u hu) z) (congrFun (heq t ht) z)

/-- Reference data from B2: the transported density `f_t` and uniform bounds of the Vlasov field. -/
theorem ref_data (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) {q : ℕ}
    {hq : 2 * q ≤ d} {c : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq c h f₀) {Tst : ℝ}
    (hTst : ENNReal.ofReal Tst < rieszTMax s f₀)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f₀ Tst Φ) :
    ∃ (ft : ℝ → Phase d → ℝ) (L Λ : ℝ≥0) (Af Rf BE : ℝ),
      (∀ t ∈ Icc (0 : ℝ) Tst, LipschitzWith L (rieszField s ((pushDensity f₀ Φ t).map Prod.fst))) ∧
      (∀ t ∈ Icc (0 : ℝ) Tst, ∀ x, ‖rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x‖ ≤ BE) ∧
      (∀ t ∈ Icc (0 : ℝ) Tst, Measurable (ft t)) ∧
      (∀ t ∈ Icc (0 : ℝ) Tst, ∀ y, |ft t y| ≤ Af) ∧
      (∀ t ∈ Icc (0 : ℝ) Tst, ∀ y, ft t y ≠ 0 → ‖y‖ ≤ Rf) ∧
      (∀ t ∈ Icc (0 : ℝ) Tst, LipschitzWith Λ (ft t)) ∧
      (∀ t ∈ Icc (0 : ℝ) Tst, ∀ w, ft t (Φ t w) = f₀ w) ∧
      (∀ t ∈ Icc (0 : ℝ) Tst, ∀ x, rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x =
        ∫ y, rieszForce s (x - y.1) ∂(densMeas (ft t))) := by
  obtain ⟨f, B, R, hB⟩ := rieszCharSol_bump_smooth hd s hs0 hsd q hq f₀ c h hbump Tst hTst hΦ
  have hsd1 : s + 1 < d := by linarith
  have hd1 : 1 ≤ d := by omega
  have hLip : ∀ t ∈ Icc (0 : ℝ) Tst, LipschitzWith B.toNNReal (f t) := by
    intro t ht
    obtain ⟨-, -, hcd, hbd, -⟩ := hB t ht
    refine lipschitzWith_of_nnnorm_fderiv_le (hcd.differentiable (by norm_num)) fun y => ?_
    have := hbd 1 (by norm_num) y
    rw [norm_iteratedFDeriv_one] at this
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    exact this.trans (le_max_left _ _)
  have hA : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ y, |f t y| ≤ B := by
    intro t ht y
    have := (hB t ht).2.2.2.1 0 (by norm_num) y
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hm : ∀ t ∈ Icc (0 : ℝ) Tst, Measurable (f t) := fun t ht =>
    (hB t ht).2.2.1.continuous.measurable
  have hEq : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x, rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x =
      ∫ y, rieszForce s (x - y.1) ∂(densMeas (f t)) := fun t ht x =>
    LemEstCloseField.rieszField_pushDensity_eq (hB t ht).1 x
  have hbd : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x,
      ‖rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x‖ ≤ B * fieldConst d s R := by
    intro t ht x
    rw [hEq t ht x]
    exact norm_densMeas_field_le hd1 hs0 hsd1 (hm t ht) (hA t ht) (hB t ht).2.2.2.2 x
  refine ⟨f, Real.toNNReal (max ((B.toNNReal : ℝ) * fieldConst d s (R + 1)) (2 * (B * fieldConst d s R))),
    B.toNNReal, B, R, B * fieldConst d s R, fun t ht => ?_, hbd, hm, hA,
    fun t ht => (hB t ht).2.2.2.2, hLip, fun t ht => (hB t ht).2.1, hEq⟩
  refine lipschitz_of_local (hbd t ht) fun x x' hxx => ?_
  rw [hEq t ht x, hEq t ht x']
  exact norm_densMeas_field_sub_le hd1 hs0 hsd1 (hLip t ht) (hB t ht).2.2.2.2 x x' hxx

/-- **LE-9b (1), uniform C⁰ closeness against the Vlasov flow.** For bump data, `ofReal T_* < T_max` and the
rough solution `Φ` on `[0, T_*]`, there is `A ≥ 0` (depending only on `s`, `f₀`, `T_*`, `Φ`; PRD-67 P-2) such
that for every comparison flow with grid weights summing to one and every self-force bound `a` with
`a T_* e^{A T_*} < 1`, `‖Φ_t z - Ψ_{i,0,t} z‖ ≤ a t e^{A t}` on `[0, T_*]`. -/
theorem compFlow_close_ref (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) {q : ℕ}
    {hq : 2 * q ≤ d} {c : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq c h f₀) {Tst : ℝ}
    (hTst : ENNReal.ofReal Tst < rieszTMax s f₀) (hT : 0 ≤ Tst)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f₀ Tst Φ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (ζ : Pos d → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ)
      (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d), IsCompCutoff s q hq f₀ Tst ζ →
      IsCompFlow s q hq f₀ ζ N side Tst Ψ → ∑ j, gridWeight N side j = 1 →
      ∀ a : ℝ, 0 ≤ a → (∀ i x, ‖ζ x • selfForce s q hq N (side i) x‖ ≤ a) →
      a * Tst * Real.exp (A * Tst) < 1 →
      ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ z, ‖Φ t z - Ψ i 0 t z‖ ≤ a * t * Real.exp (A * t) := by
  have hsd1 : s + 1 < d := by linarith
  have hd1 : 1 ≤ d := by omega
  obtain ⟨ft, L, Λ, Af, Rf, BE, hEL, hEB, hftm, hftA, hftR, hftL, hY, hEq⟩ :=
    ref_data hd hs0 hsd hbump hTst hΦ
  have hΦ0 : ∀ z, Φ 0 z = z := fun z => by
    have := hΦ.flow_eq z 0 ⟨le_rfl, hT⟩
    simpa using this
  refine ⟨1 + L + 1 * Λ * fieldConst d s (max (Rf + 1) Rf), ?_, ?_⟩
  · exact add_nonneg (add_nonneg zero_le_one (NNReal.coe_nonneg L))
      (mul_nonneg (mul_nonneg zero_le_one Λ.2) (fieldConst_nonneg hsd1 _))
  intro n ζ N side Ψ hζ hΨ hsum a ha hS hsmall
  have hW : ∑ j, |gridWeight N side j| = 1 := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun j _ => abs_of_nonneg (by unfold gridWeight; positivity)
  have hE : ∀ t ∈ Icc (0 : ℝ) Tst, ∀ x, rieszField s ((pushDensity f₀ Φ t).map Prod.fst) x =
      (∑ j, gridWeight N side j) • ∫ y, rieszForce s (x - y.1) ∂(densMeas (ft t)) := by
    intro t ht x
    rw [hsum, one_smul]
    exact hEq t ht x
  have key := LemEstCloseCore.compFlow_close hd1 hs0 hsd1 hζ hΨ ha hT hEL hEB hΦ0
    (ref_hasDeriv hd hs0 hsd hbump hΦ) hftm hftA hftR hftL hY hE hS (by rw [hW]; exact hsmall)
  rw [hW] at key
  exact key

end KineticRiesz.Impl.LaneA.LemEstCloseRef
