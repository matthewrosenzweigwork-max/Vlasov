module
public import KineticRiesz.Pro.MainCResidual
public import KineticRiesz.Pro.MainCBudget

/-! The quantitative estimate before the scale-specific bounds are inserted.
The full residual is explicitly evaluated from the chosen primitives.
The family of exponents A, B is independent of m. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

theorem corrected_estimate (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT : 0 < (T : ℝ))
    (hsol : IsWeightedCharSol K w f₀ T f Φ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ n₀ : ℕ, ∀ (D : ℕ → Finset ℕ), (∀ N j, j ∈ D N → n₀ ≤ j) →
    ∀ (S : (N : ℕ) → ℕ → ℝ × Config d N → ℝ),
      (∀ N, ∀ j ∈ D N, LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ univ) (S N j)) →
    ∀ (V : (N : ℕ) → ℕ → ℝ → Config d N → ℝ)
      (bN : ℕ → ℝ → Phase d → Phase d → ℝ) (b : ℝ → Phase d → Phase d → ℝ)
      (L M : ℝ), 0 ≤ L → 0 ≤ M →
      (∀ N, Measurable (fun z : ℝ × Phase d × Phase d => bN N z.1 z.2.1 z.2.2)) →
      (∀ t ∈ Icc (0 : ℝ) T,
        (∀ N, IsCentered (densMeas (f t)) (densMeas (f t)) (bN N t) ∧
          eLpNorm (Function.uncurry (bN N t)) 2
            ((densMeas (f t)).prod (densMeas (f t))) ≤ ENNReal.ofReal L) ∧
        AEStronglyMeasurable (Function.uncurry (b t)) ((densMeas (f t)).prod (densMeas (f t))) ∧
        Tendsto (fun N => eLpNorm (Function.uncurry (bN N t) - Function.uncurry (b t)) 2
            ((densMeas (f t)).prod (densMeas (f t)))) atTop (𝓝 0) ∧
        eLpNorm (Function.uncurry (b t)) 2
          ((densMeas (f t)).prod (densMeas (f t))) ≤ ENNReal.ofReal L) →
      ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ ∀ m : ℕ, 1 ≤ m →
      let Qm := fun N => corrected f (D N) (amplitude ξ m) (S N)
      (∀ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ Z, 0 ≤ Qm N t Z) ∧
      (∀ N, LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ univ)
        (fun p : ℝ × Config d N => Qm N p.1 p.2)) ∧
      (∀ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ Z,
        Real.exp (-(m : ℝ)) * prodDensity (f t) Z ≤ Qm N t Z ∧
          Qm N t Z ≤ Real.exp (m : ℝ) * prodDensity (f t) Z) ∧
      limsup (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z,
          ENNReal.ofReal (|logDerivAlong (newtonField K) (Qm N) t Z| - A * m)
            ∂(prodLaw (f t) N)) atTop ≤ ENNReal.ofReal (B * Real.exp (-6 * (m : ℝ))) +
        limsup (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z,
          scaleResidual K f (D N) (amplitude ξ m) (S N) (V N) (bN N) (M * m) t Z
            ∂prodLaw (f t) N) atTop := by
  obtain ⟨n₀, hn⟩ := choose_cutoff hξ
  refine ⟨n₀, ?_⟩
  intro D hD S hS V bN b L M hL hM hm hb
  obtain ⟨A,B,hA,hB,hU⟩ := varying_limsup hT hsol hf₀ bN b hL hm hb
  refine ⟨A + M, B, hA.trans (le_add_of_nonneg_right hM), hB, ?_⟩
  intro m hm'
  have hP := (product_regular hd hK2 hs hKb hr hw hf₀ hsol).1
  have hc (N : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (Z : Config d N) :=
    corrected_bounds (f := f) (fun j _ => amplitude_pos hm' ξ j) (hn (D N) (hD N) m)
      (S N) (hsol.nonneg t ht) Z
  refine ⟨fun N t ht Z => (hc N t ht Z).1, fun N => corrected_lip _ (hP N) (hS N),
    fun N t ht Z => (hc N t ht Z).2, ?_⟩
  refine le_trans ?_ (add_le_add (hU m hm') le_rfl)
  apply limsup_add_enn
  filter_upwards [eventually_ge_atTop 2] with N hN
  simp only [add_mul]
  exact integral_excess_le hd hK2 hs hKb hr hw hf₀ hT hsol hN
    (fun j _ => amplitude_pos hm' ξ j) (hS N) (V N) (bN N) (hm N) (A*m) (M*m)

#print axioms corrected_estimate
end KineticRiesz.Pro.MainC
