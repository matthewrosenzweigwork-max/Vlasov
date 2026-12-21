module
public import KineticRiesz.Pro.AngDeform
public import KineticRiesz.Pro.AngBoot
public import KineticRiesz.Pro.AngBound

/-! Uniform gradient bound on each fixed cut solution slab via the integrated
bootstrap. The final pointwise bound may depend on the angular cutoff size. -/
set_option autoImplicit false

@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneE.C4

open Set MeasureTheory Metric Filter Topology KineticRiesz.Impl.LaneA.LemEst
open scoped ENNReal NNReal
open SingIBP N6Log

variable {d q : ℕ} {s ε M : ℝ}

variable {b T R A C c H L m : ℝ} {hq : 2*q ≤ d}

def AngularSlice (hq : 2*q ≤ d) (s ε C L m : ℝ) (f g V W : Phase d → ℝ) : Prop :=
  FieldOK f ∧ FieldOK V ∧ FieldOK W ∧
  (∀ z, g z = m⁻¹ * (f z + V z - W z)) ∧
  (∀ x, ‖fderiv ℝ (rieszFieldSmooth s f) x‖ ≤ L) ∧
  (∀ x, ‖fderiv ℝ (rieszFieldSmooth s V) x‖ ≤ 1) ∧
  ∀ y, let w := spatialDensity W
       |w y| + ε * ‖fderiv ℝ w y‖ ≤ C ∧
       ((∀ k, Real.sqrt ε ≤ ‖pvec hq k y‖) → |w y| + ε * ‖fderiv ℝ w y‖ ≤ C * Real.sqrt ε)

theorem ang_point (hs0 : 0 ≤ s) (hs : s+1 < d) (hs' : (d : ℝ) < s+2)
    (hM : ∀ y, ‖fderiv ℝ (sbump d) y‖ ≤ M) (hε : 0 < ε) (hm : 1/2 ≤ m)
    {f g V W : Phase d → ℝ} (ha : AngularSlice hq s ε C L m f g V W) (x : Pos d) :
    ‖fderiv ℝ (rieszFieldSmooth s g) x‖ ≤
      2 * (L + 1 + angCoeff d s M * ε ^ ((d : ℝ) - (s+2)) * C) := by
  obtain ⟨hf,hV,hW,hg,hf',hV',hW'⟩ := ha
  obtain ⟨hi,he⟩ := angK_integral hs0 hs hs' hε M
  refine ang_decomp_le hs0 hs hm hf hV hW hg x (hf' x) (hV' x) ?_
  rw [← he, ← integral_mul_const]
  exact ang_grad_bound hs0 hs hε hM hW x (fun _ => C) (fun y => (hW' _).1) (hi.mul_const C)

theorem ang_inv_slope {G J : ℝ} {g₀ F : Phase d → ℝ} {g : ℝ → Phase d → ℝ}
    (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hg : IsSmoothRieszSol s 1 g₀ 0 b g)
    {Z Zi : ℝ → Phase d → Phase d} (hZ : IsSmoothCharFlow s 1 g 0 b Z)
    (hZi : ∀ t ∈ Icc 0 b, ∀ w, Z t (Zi t w) = w)
    (hF : ContDiff ℝ 1 F) (hF0 : ∀ z, 0 ≤ F z) (hF1 : ∀ z, ‖fderiv ℝ F z‖ ≤ G)
    {t : ℝ} (ht : t ∈ Icc 0 b) (htT : t ≤ T)
    (hj : ∀ z, F z ≠ 0 → ∫ u in (0:ℝ)..t, ‖fderiv ℝ (rieszFieldSmooth s (g u)) (Z u z).1‖ ≤ J)
    (w : Phase d) : ‖fderiv ℝ (fun z => F (Zi t z)) w‖ ≤ G * Real.exp (2*T + J) := by
  have hZi' := invFlow_contDiff hs hg hZ hZi ht
  have hG := (norm_nonneg _).trans (hF1 0)
  change ‖fderiv ℝ (F ∘ Zi t) w‖ ≤ _
  rw [fderiv_comp w (hF.differentiable one_ne_zero _) (hZi'.differentiable one_ne_zero _)]
  by_cases hz : F (Zi t w) = 0
  · rw [phase_grad_zero hF0 hz]
    simp only [ContinuousLinearMap.zero_comp,norm_zero]
    positivity
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hF1 _) ?_ (norm_nonneg _) hG)
    exact (ang_deform hs hg hZ hZi ht w (hj _ hz)).trans
      (Real.exp_le_exp.mpr (by linarith))


theorem ang_control (hs0 : 0 ≤ s) (hs : s+1 < d) (hs' : (d : ℝ) < s+2)
    (hγ : s + 2 - (d : ℝ) < 1/2) (hM : ∀ y, ‖fderiv ℝ (sbump d) y‖ ≤ M)
    (hC : 0 ≤ C) (hb : 0 ≤ b) (hbT : b ≤ T)
    (hA : 0 ≤ A) (hc : 0 < c) (hL : 0 ≤ L) (hm : 1/2 ≤ m)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hεc : 2 * ε ≤ c/2) (hεs : Real.sqrt ε ≤ c/2)
    {g₀ F : Phase d → ℝ} {g f V W : ℝ → Phase d → ℝ}
    (hg : IsSmoothRieszSol s 1 g₀ 0 b g)
    {Z : ℝ → Phase d → Phase d} (hZ : IsSmoothCharFlow s 1 g 0 b Z)
    (hZc : Continuous (fun p : ℝ × Phase d => Z p.1 p.2))
    (hp : ∀ z, F z ≠ 0 → ∀ a, a ≤ b →
      PlanePaths hq a c A (fun t => (Z t z).1) (fun t => (Z t z).2))
    (hdata : ∀ t ∈ Icc 0 b,
      (∀ z, F z ≠ 0 → ∫ u in (0:ℝ)..t, ‖fderiv ℝ (rieszFieldSmooth s (g u)) (Z u z).1‖ ≤
        angBudget d q s M C T A c L + 1) →
      AngularSlice hq s ε C L m (f t) (g t) (V t) (W t)) :
    ∀ t ∈ Icc 0 b, ∀ x, ‖fderiv ℝ (rieszFieldSmooth s (g t)) x‖ ≤
      2 * (L + 1 + angCoeff d s M * ε ^ ((d : ℝ) - (s+2)) * C) := by
  have hsr := X5b.lemRange_of hs0 hs
  obtain ⟨D,hD,hgD⟩ := sol_field_c11 hsr hg
  let P := {z // F z ≠ 0}
  let dE := fun (z : P) (t : ℝ) => ‖fderiv ℝ (rieszFieldSmooth s (g t)) (Z t z.val).1‖
  have hH := angBudget_nonneg hs0 hs hs' ((norm_nonneg _).trans (hM 0)) q
    hC (hb.trans hbT) (A := A) hc hL
  have hboot : ∀ u ∈ Icc 0 b, ∀ z, ∫ r in (0:ℝ)..u, dE z r ≤ angBudget d q s M C T A c L := by
    refine ang_boot hb hD hH dE (fun z t ht => (hgD t ht).2.2.1 _) (fun z t ht =>
      ang_int hsr hg hZ z.val ht) ?_
    intro t ht hprev z
    have hx : Continuous (fun u => (Z u z.val).1) :=
      (hZc.comp (continuous_id.prodMk continuous_const)).fst
    refine ang_path_bound (f := f) (V := V) (W := W) hs0 hs hs' hγ hM hC ht.1
      (ht.2.trans hbT) hA hc hL hm hε hε1 hεc hεs hx (hp _ z.property t ht.2)
      (ang_int hsr hg hZ z.val ht) ?_
    intro u hu
    obtain ⟨hf,hV,hW,hg',hf',hV',hW'⟩ :=
      hdata u ⟨hu.1,hu.2.trans ht.2⟩ (fun z hz => hprev u hu ⟨z,hz⟩)
    exact ⟨hf,hV,hW,hg',hf' _,hV' _,hW'⟩
  intro t ht
  exact ang_point hs0 hs hs' hM hε hm
    (hdata t ht (fun z hz => (hboot t ht ⟨z,hz⟩).trans (le_add_of_nonneg_right zero_le_one)))

end KineticRiesz.Impl.LaneE.C4
