module
public import KineticRiesz.Pro.MainCCanon
public import KineticRiesz.Pro.MainCCanonA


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

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneC.PairFlow
open Metric

variable {s CK e a' c₀ c₁ c₂ κ p ξ γ : ℝ}

variable {Q' : ℕ → ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {h₀ C : ℝ} {Cp : ℝ → ℝ} {N₀ i : ℕ}

theorem canon_add_bound {μ : Measure (Phase d)} [IsProbabilityMeasure μ] (hN : 2 ≤ N)
    {U W J : Phase d → Phase d → ℝ} {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hu : IsCentered μ μ U ∧ eLpNorm (Function.uncurry U) 2 (μ.prod μ) ≤ ENNReal.ofReal x)
    (hw : IsCentered μ μ W ∧ eLpNorm (Function.uncurry W) 2 (μ.prod μ) ≤ ENNReal.ofReal y)
    (hj : IsCentered μ μ J ∧ eLpNorm (Function.uncurry J) 2 (μ.prod μ) ≤ ENNReal.ofReal z) :
    let g := fun v w => U v w + W v w - (((N:ℝ)-2)/((N:ℝ)-1)) * J v w
    IsCentered μ μ g ∧ eLpNorm (Function.uncurry g) 2 (μ.prod μ) ≤ ENNReal.ofReal (x+y+z) := by
  let r := ((N:ℝ)-2)/((N:ℝ)-1)
  refine ⟨isCentered_sub μ (center_add hu.1 hw.1) (center_mul r hj.1), ?_⟩
  change eLpNorm (Function.uncurry U + Function.uncurry W - r • Function.uncurry J) 2 (μ.prod μ) ≤ _
  rw [ENNReal.ofReal_add (add_nonneg hx hy) hz,ENNReal.ofReal_add hx hy]
  refine (eLpNorm_sub_le (by norm_num)).trans
    (add_le_add ((eLpNorm_add_le (by norm_num)).trans (add_le_add hu.2 hw.2)) ?_)
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (canon_ratio hN).1]
  have hb : ENNReal.ofReal r ≤ 1 := by simpa using (ENNReal.ofReal_le_ofReal (canon_ratio hN).2)
  exact (mul_le_of_le_one_left (by positivity) hb).trans hj.2

theorem canon_decay (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) (hpow : FirstPowers d s e a' c₀ c₁ c₂ κ p ξ γ) (hβ : 0 ≤ beta e)
    (hh₀ : 0 < h₀)
    (hQ : ∀ N, ∀ n ∈ kept i N₀ N c₁,
      let r := (2 : ℝ) ^ (-(n : ℝ))
      WindowBounds K χ ψ f (aAt a₀ Z) T N e c₀ r (r ^ (0.46:ℝ))
        (bb d e κ N r) (lam d e κ N r) (h₀ * r^a') C Cp (Q' N n)) :
    ∃ D δ : ℝ, 0 ≤ D ∧ 0 < δ ∧ ∀ N, ∀ n ∈ kept i N₀ N c₁, ∀ t ∈ Icc (0:ℝ) T,
      let μ := densMeas (f t)
      let g := canon K χ ψ e c₀ κ a' h₀ f (aAt a₀ Z) T Q' N n t
      IsCentered μ μ g ∧
        eLpNorm (Function.uncurry g) 2 (μ.prod μ) ≤ ENNReal.ofReal (D * ((2:ℝ)^(-(n:ℝ))) ^ δ) := by
  obtain ⟨D,hD,hA⟩ := scoreA_scale hd hK2 hs hKb hr hw hf₀ ha₀ hT0 hT hsol hZ hχ hψ hpow hβ
  obtain ⟨E,hE,hJ⟩ := J_estimate hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
  let δ := min (xStar e/2) (xStar e-a'/2)
  have hx : 0 < xStar e := by linarith [hpow.hxa,hpow.ha]
  have hδ : 0 < δ := lt_min (by positivity) (by linarith [hpow.hxa])
  refine ⟨D + 4*|C| / Real.sqrt h₀ + E*(4*|C|), δ, by positivity, hδ, ?_⟩
  intro N n hn t ht μ g
  have hN := (mem_kept.mp hn).1
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hq := hQ N n hn
  let r := (2:ℝ)^(-(n:ℝ))
  have hr₀ : 0 < r := hq.hr
  have hr₁ : r ≤ 1 := hq.hr1.trans (by norm_num)
  have hh : 0 < h₀ * r ^ a' := hq.hh
  have hu := hA r ⟨hr₀,hq.hr1⟩ t ht
  have hw' := projected_A_bound hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hN hq ht
  have hj := (hJ hN hq).1 t ht
  obtain ⟨h1,h2⟩ := canon_add_bound (μ := μ) hN
    (by positivity) (by positivity) (by positivity) hu hw' hj
  refine ⟨h1,h2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [decay_A hh₀ hr₀,add_mul,add_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr₀ hr₁
      (min_le_left _ _)) hD.le
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr₀ hr₁
      (min_le_right _ _)) (by positivity)
  · have hs1 : Real.sqrt (h₀*r^a') ≤ 1 :=
      Real.sqrt_le_one.mpr (hq.hh1.trans (by norm_num))
    have hx' : δ ≤ xStar e := (min_le_left _ _).trans (by linarith)
    rw [mul_assoc E (4*|C|),mul_assoc 4 |C|]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (by positivity) hs1).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr₀ hr₁ hx') (abs_nonneg _)))
      (by norm_num)) hE

#print axioms canon_decay
end KineticRiesz.Pro.MainC
