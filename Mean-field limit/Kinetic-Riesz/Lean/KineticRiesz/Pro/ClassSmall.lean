module
public import KineticRiesz.Pro.ClassAcceleration
public import KineticRiesz.Impl.LaneA.LemEstTC2

/-! Uniform field approximation, including the diagonal correction. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneF
variable {d q n N : ℕ} {hq : 2 * q ≤ d} {s c T Tst : ℝ}
variable {μ h : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {ζ : Pos d → ℝ}
variable {nG m : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
variable {β η lam A A' A'' R θ : ℝ}

lemma close_compField (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    (hq0 : 0 < q) (hP : PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ)
    (hG : IsGridFamily q β η lam nG m sd)
    (hT0 : 0 < T) (hT : ENNReal.ofReal T < rieszTMax s μ)
    (hb : BumpWith q hq c h μ) (hΦ : IsRieszCharSol s μ T Φ)
    (hζ : IsCompCutoff s q hq μ T ζ) (V : ℝ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ (∀ N, 0 ≤ e N) ∧
    ∀ᶠ N in atTop, ∀ Ψ, IsCompFlow s q hq μ ζ N (sd N) T Ψ →
    ∀ t ∈ Icc (0 : ℝ) T, (∀ j y, compDens μ Ψ j t y ≠ 0 → ‖y‖ ≤ V) →
    ∀ x, ‖compField s μ (gridWeight N (sd N)) Ψ t x -
      rieszField s ((pushDensity μ Φ t).map Prod.fst) x‖ ≤ e N := by
  obtain ⟨ft, _, Λ, _, Rf, _, _, _, hm, hfA, hfR, hL, htr, hfield⟩ :=
    LemEstCloseRef.ref_data hd hs0 hsd hb hT hΦ
  obtain ⟨eΦ, N₀, heΦ, hclose⟩ := LemEstCloseEv.compFlow_close_ev hd hs0 hsd hb hT hT0.le hΦ hζ
    (d - q) (orbitExcess d q s) β η lam A A' A'' R θ nG sd (fun _ => ⟨hP,m,hG⟩)
      (fun h => absurd h hq0.ne')
  have hs := LemEstCloseEv.gridWeight_sum_ev (fun _ => ⟨m,hG⟩) (fun h => absurd h hq0.ne')
  refine ⟨fun N => |(Λ * eΦ N) * fieldConst d s (max V Rf)|, ?_, fun _ => abs_nonneg _, ?_⟩
  · simpa using ((heΦ.const_mul (Λ : ℝ)).mul_const (fieldConst d s (max V Rf))).abs
  filter_upwards [hs, eventually_ge_atTop N₀] with N hsum hN
  intro Ψ hΨ t ht hV x
  have he := LemEstCloseField.compField_sub_ref_le (by omega) hs0 (by linarith) hΨ (gridWeight N (sd N))
    (hm t ht) (hfA t ht) (hfR t ht) (hL t ht) (htr t ht) ht hV (γ := eΦ N)
      (fun j w => by rw [norm_sub_rev]; exact hclose N hN Ψ hΨ j t ht w) x
  simp_rw [abs_of_nonneg (ThClassFb.gridWeight_nonneg N (sd N) _)] at he
  rw [hsum, one_smul, one_mul] at he
  rw [hfield t ht x]
  exact he.trans (le_abs_self _)

lemma residual_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c F f r : E} {u v w W M n e : ℝ}
    (hquad : ‖a - (b+c) - f + w • r‖ ≤ u)
    (hself : ‖b‖ ≤ v) (hfield : ‖c-F‖ ≤ e)
    (hn : 0 < n) (hw : 0 ≤ w) (hW : n*w ≤ W) (hr : ‖r‖ ≤ M) :
    ‖a-F‖ ≤ u + v + e + n⁻¹ * |W| * |M| + ‖f‖ := by
  have hw' : w ≤ n⁻¹ * |W| := (le_inv_mul_iff₀ hn).mpr (hW.trans (le_abs_self _))
  calc
    _ = ‖(a - (b+c) - f + w • r) + b + (c-F) - w • r + f‖ := by congr 1; abel
    _ ≤ _ := by
      apply (norm_add_le _ _).trans
      apply add_le_add_left
      apply (norm_sub_le _ _).trans
      refine add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add hquad hself)) hfield)) ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
      exact mul_le_mul hw' (hr.trans (le_abs_self _)) (norm_nonneg _) (by positivity)

end KineticRiesz.Pro.Class
