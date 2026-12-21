module
public import KineticRiesz.Pro.MainCPath
public import KineticRiesz.Impl.LaneC.LemPairAssembly
public import KineticRiesz.Impl.LaneC.LemPairRow8
public import KineticRiesz.Impl.LaneC.LemFieldderFiber

/-! On each fixed scale the regularized pair force is bounded and
globally Lipschitz in both arguments, uniformly over the slab. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b lam R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}


theorem pair_dist_bounds (z y : Phase d × Phase d) :
    ‖y.1 - z.1‖ ≤ 2 * ‖y-z‖ ∧
    ‖(y.1.1-y.2.1)-(z.1.1-z.2.1)‖ ≤ 4 * 1 * ‖y-z‖ ∧
    ‖(y.1.2-y.2.2)-(z.1.2-z.2.2)‖ ≤ 4 * ‖y-z‖ := by
  have hf : ‖y.1-z.1‖ ≤ ‖y-z‖ := norm_fst_le (y-z)
  have hs : ‖y.2-z.2‖ ≤ ‖y-z‖ := norm_snd_le (y-z)
  refine ⟨by linarith [norm_nonneg (y-z)], ?_, ?_⟩
  · have h1 : ‖y.1.1-z.1.1‖ ≤ ‖y-z‖ := (norm_fst_le (y.1-z.1)).trans hf
    have h2 : ‖y.2.1-z.2.1‖ ≤ ‖y-z‖ := (norm_fst_le (y.2-z.2)).trans hs
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (by linarith [norm_nonneg (y-z)])
  · have h1 : ‖y.1.2-z.1.2‖ ≤ ‖y-z‖ := (norm_snd_le (y.1-z.1)).trans hf
    have h2 : ‖y.2.2-z.2.2‖ ≤ ‖y-z‖ := (norm_snd_le (y.2-z.2)).trans hs
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (by linarith [norm_nonneg (y-z)])

theorem scalar_g_bound {CS C Kmax Lr M La b lam x : ℝ}
    (hCs : 0 ≤ CS) (hC : 0 ≤ C) (hK : 0 ≤ Kmax) (hL : 0 ≤ Lr) (hM : 0 ≤ M)
    (hLa : 0 ≤ La) (hb : 0 < b) (hlam : 0 < lam) (hx : x ∈ Icc (0 : ℝ) 1) :
    (x+b)⁻¹ * (4 * (CS + C) * Lr * 1 +
          (2 * C * Kmax + 2 * max (4 * M) 2 * CS * Kmax * La) * (x+b)⁻¹ +
          4 * CS * Kmax * M * ((x+b)/lam)) ≤
    b⁻¹ * (4 * (CS + C) * Lr * 1 +
          (2 * C * Kmax + 2 * max (4 * M) 2 * CS * Kmax * La) * b⁻¹ +
          4 * CS * Kmax * M * ((1 + b) / lam)) := by
  have hx0 := hx.1
  have hx1 := hx.2
  have hi : (x+b)⁻¹ ≤ b⁻¹ := inv_anti₀ hb (le_add_of_nonneg_left hx.1)
  gcongr

theorem pairG_bound_lip (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hr₀ : 0 < r) (hb : 0 < b)
    (hr1 : r ≤ 1/2) (hb1 : b ≤ 1) (hlam : 0 < lam) (cut : Bool) :
    ∃ B L : ℝ≥0, ∀ u ∈ Icc (0:ℝ) T,
      (∀ z y, |pairG K χ ψ r b lam cut (f u) (aAt a₀ Z u) z y| ≤ B) ∧
      LipschitzWith L (fun z : Phase d × Phase d =>
        pairG K χ ψ r b lam cut (f u) (aAt a₀ Z u) z.1 z.2) := by
  obtain ⟨_, La, hG⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨Cs, hSB⟩ := scorebounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
  obtain ⟨Cl, hCL⟩ := regScore_local_lip hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
  obtain ⟨M, hM0, hdχ, hMχ, h2χ⟩ := chi_data hχ
  obtain ⟨Lc, hLc, hKr⟩ := kr_bounds hd hs hK2 hKb hχ
  obtain ⟨hKmax,hLr⟩ := hKr r hr₀ hr1
  have hCK := kernelBounds_nonneg hd hKb
  let Kmax := CK * 2 ^ (1+s) * r ^ (-(1+s))
  let Lr := Lc * r ^ (-(2+s))
  let CS := max Cs 0
  let C := max Cl 0
  have hKmax0 : 0 ≤ Kmax := by unfold Kmax; positivity
  have hLr0 : 0 ≤ Lr := by unfold Lr; positivity
  have hCS : 0 ≤ CS := le_max_right _ _
  have hC : 0 ≤ C := le_max_right _ _
  let L := b⁻¹ * (4 * (CS + C) * Lr * 1 +
          (2 * C * Kmax + 2 * max (4 * M) 2 * CS * Kmax * La) * b⁻¹ +
          4 * CS * Kmax * M * ((1 + b) / lam))
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨⟨Kmax * (CS * b⁻¹), by positivity⟩, ⟨L,hL⟩, ?_⟩
  intro u hu
  let a := aAt a₀ Z u
  have ha (z) : a z ∈ Icc (0:ℝ) 1 := ha₀.2.1 _
  have ha0 (z) := (ha z).1
  have haL (z z') : |a z' - a z| ≤ La * ‖z'-z‖ := by
    have hh := (hG u hu).1.dist_le_mul z' z
    rwa [Real.dist_eq, dist_eq_norm] at hh
  have hS (z) : ‖ψ (a z / b) • velScore (f u) z‖ ≤ CS * (a z + b)⁻¹ :=
    ((hSB b ⟨hb,hb1⟩ u hu).2.1 z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (add_nonneg (ha0 z) hb.le)))
  have hSl (z z') (hzz : ‖z'-z‖ ≤ b) :
      ‖ψ (a z' / b) • velScore (f u) z' - ψ (a z / b) • velScore (f u) z‖ ≤
        C * (a z + b)⁻¹ ^ 2 * ‖z'-z‖ :=
    ((hCL b ⟨hb,hb1⟩ u hu z z' hzz).1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (norm_nonneg _))
  refine ⟨pairG_unif_le hd hs hKb hχ hr₀ hr1 hb hCS ha0 hS cut, ?_⟩
  let G := fun z : Phase d × Phase d => pairG K χ ψ r b lam cut (f u) a z.1 z.2
  have hlocal (z) : ∀ᶠ y in 𝓝 z, ‖G y - G z‖ ≤ L * ‖y-z‖ := by
    filter_upwards [Metric.ball_mem_nhds z (half_pos hb)] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    obtain ⟨h1,h2,h3⟩ := pair_dist_bounds z y
    have hest := pairG_diff_pt_crude (cutoff := cut) hχ hM0 hdχ hMχ h2χ hKmax hLr hLr0
      hCS hC La.2 hb hlam ha0 haL hS hSl (Q := z) (Q' := y)
      (norm_nonneg (y-z)) (zero_le_one) h1 h2 h3 (by linarith)
    rw [Real.norm_eq_abs, mul_comm L]
    exact hest.trans (mul_le_mul_of_nonneg_left
      (scalar_g_bound hCS hC hKmax0 hLr0 hM0 La.2 hb hlam (ha z.1)) (norm_nonneg _))
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact KineticRiesz.Impl.LaneC.LemFieldderAux.lipschitz_of_calm hlocal z y

#print axioms pairG_bound_lip
end KineticRiesz.Pro.MainC
