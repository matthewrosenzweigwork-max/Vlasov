module
public import KineticRiesz.Pro.MainPMeas
public import KineticRiesz.Impl.LaneC.LemFieldderEshiftI
public import KineticRiesz.Pro.MainCMidInterpolation
public import KineticRiesz.Pro.MainCMidDecay
public import KineticRiesz.Pro.MainCMidMoments

/-! Split off the two centered-gradient terms from the remaining
triangular integral. Both endpoints carry their own field derivative. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneC.LemPairAux Fine
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {r₀ M δ H α t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

variable {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ} {r b h : ℝ}
namespace Mid
open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Exponents


def interpRate (d : ℕ) (C L P h H r e A n : ℝ) :=
  let X := shiftCost d H e A r n
  L*P*C*r^(-(alpha d e+1))*h^2*H^2*(X+X)

theorem interp_cost (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hψ : IsScoreCutoff ψ)
    {e C : ℝ} (hαs : 1 + s ≤ alpha d e) (hj : jacControl Zf C) :
    ∃ L P : ℝ, 0 ≤ L ∧ 0 ≤ P ∧ ∀ {r₀ M H δ h r b t u : ℝ},
    0 < r₀ → 0 < M → H ∈ Ioc (0:ℝ) 1 → h ∈ Ioc (0:ℝ) 1 → r ∈ Ioc (0:ℝ) (1/2) → b ∈ Ioc (0:ℝ) 1 →
    t ∈ Icc (0:ℝ) T → u ∈ Icc (max (t-h) 0) t → u < t →
    ∀ ξ : ℝ → ℝ, |ξ u| ≤ 1 → ∀ N : ℕ, 2 ≤ N → ∀ A S p : ℝ, 0 ≤ A →
    Moments K χ r₀ M δ H e r b h f a₀ Zf t p A S N →
    ∀ ζ ∈ Icc (0:ℝ) 1, ∀ i j : Fin N, i ≠ j →
    ∫⁻ z, ‖interpError K χ ψ r₀ M δ H (alpha d e) r b f a₀ Zf Finset.univ ξ t ζ z i j u‖ₑ
      ∂densAtN f t N ≤ ENNReal.ofReal (interpRate d C L P h H r e A N) := by
  obtain ⟨L,P,hL,hP,hrm⟩ := interpError_le hd hK2 hs hKb hr hw hsol hZ hf₀ hχ ha₀ hT hψ hαs hj
  obtain ⟨_,_,hG⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  refine ⟨L,P,hL,hP,?_⟩
  intro r₀ M H δ h r b t u hr₀ hM hH hh hrr hb ht hu hut ξ hξ N hN A S p hA hmom ζ hζ i j hij
  let α := alpha d e
  have hC := hj.1
  have hτ := sub_nonneg.mpr hu.2
  have hH0 := hH.1
  have hh0 := hh.1
  have hr0 := hrr.1
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let W := fun ζ (i j : Fin N) => weight K χ r₀ M δ H α r b f a₀ Zf (Sum.inr (Sum.inl ζ)) i j t u
  have hm (ζ) (k l : Fin N) (m n : ℕ) : Measurable (W ζ k l m n) := by
    have huT : u ∈ Icc (0:ℝ) T := ⟨(le_max_right _ _).trans hu.1,hu.2.trans ht.2⟩
    have hhit := measurable_hit hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ
      hH0 α (Sum.inr (Sum.inl ζ)) k l ht huT (2*r)
    have ha (k : Fin N) :=
      (((hG t ht).1.continuous.measurable.comp (show Measurable (fun z : Config d N => z k) from
        measurable_pi_apply k)).add_const b).inv
    exact (hhit.mul ((ha k).pow_const m)).mul ((ha l).pow_const n)
  have hw0 (ζ) (k l : Fin N) (m n : ℕ) (z : Config d N) : 0 ≤ W ζ k l m n z := by
    have ha (k : Fin N) : 0 ≤ aAt a₀ Zf t (z k) := (ha₀.2.1 _).1
    unfold W weight
    exact mul_nonneg (mul_nonneg (by split <;> norm_num)
      (pow_nonneg (inv_nonneg.mpr (add_nonneg (ha _) hb.1.le)) _))
        (pow_nonneg (inv_nonneg.mpr (add_nonneg (ha _) hb.1.le)) _)
  let U := fun (k l : Fin N) z => Ushift K χ r₀ M δ H α f Zf Finset.univ z k l t
  have hu' (k l) : Continuous (U k l) :=
    Ushift_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH0 α Finset.univ k l ht
  have hu'' (k l : Fin N) (hkl : k ≠ l) (m n : ℕ) (hm' : m ≤ 2) (hn' : n ≤ 2) :
      Cost (densAtN f t N) (fun z => W ζ k l m n z * ‖H⁻¹ • U k l z‖^2)
        (shiftCost d H e A r N) := by
    refine ⟨(hm ζ k l m n).mul (((show Measurable (fun _ : Config d N => H⁻¹) from
        measurable_const).smul (hu' k l).measurable).norm.pow_const 2),
      fun z => mul_nonneg (hw0 ζ k l m n z) (sq_nonneg _),?_,
      (hmom u hu ζ hζ k l hkl m n hm' hn').1 false⟩
    unfold shiftCost
    positivity
  have hx := ((hu'' i j hij 1 0 (by decide) (by decide)).add
    (hu'' j i hij.symm 0 1 (by decide) (by decide))).scale
    (L*P*C*r^(-(α+1))*h^2*H^2) (by positivity)
  refine le_trans (lintegral_mono fun z => ?_) hx.bd
  rw [←ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((hrm (δ := δ) (M := M) (r₀ := r₀)
    hH0 hh0 hrr hb ht hu hζ ξ hξ N Finset.univ z i j).trans_eq ?_)
  change _ = L*P*C*r^(-(α+1))*h^2*H^2 *
      (W ζ i j 1 0 z * ‖H⁻¹ • U i j z‖^2 + W ζ j i 0 1 z * ‖H⁻¹ • U j i z‖^2)
  have he : W ζ j i 0 1 = W ζ i j 1 0 := weight_flip i j _ _ _
  rw [he]
  simp only [W,weight,mark,U,α,pow_zero,pow_one,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hH0)]
  field_simp
  <;> ring

private theorem interp_sq {n e H : ℝ} (hH : H ∈ Ioc (0:ℝ) 1)
    (hn : 0 < n) (he : e ≤ 1/2) :
    H*(n^(-(1/2:ℝ))*H^(-e))^2 ≤ 1/n := by
  have hh := hH.1
  have h1 : (n^(-(1/2:ℝ)))^2 = 1/n := by
    rw [sq,←Real.rpow_add hn, show -(1/2:ℝ) + -(1/2) = -1 by norm_num, Real.rpow_neg_one,one_div]
  rw [mul_pow,h1,mul_left_comm,sq,←Real.rpow_add hh,mul_comm H,
    ←Real.rpow_add_one hh.ne']
  exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hh.le hH.2 (by linarith))


theorem interp_rate {C L P h H r e A n M p : ℝ}
    (hc : 0 ≤ C) (hl : 0 ≤ L) (hp : 0 ≤ P) (ha : 0 ≤ A)
    (hH : H ∈ Ioc (0:ℝ) 1) (hh : 0 < h) (hr : 0 < r) (he : e ≤ 1/2) (hM : 0 < M) (hn : 0 < n) :
    n * interpRate d C L P h H r e A n ≤ 2*L*P*C*A * rate d e h H M p n r := by
  have hH0 := hH.1
  let Z := n^(-(1/2:ℝ))*H^(-e)
  have hs : H^2 * Z^2 ≤ 1/n := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg Z)) (interp_sq hH hn he)
    rw [sq]
    exact mul_le_of_le_one_right hH0.le hH.2
  have le : n*r^d*(r^(-(alpha d e+1))*h^2*(1/n)) ≤ rate d e h H M p n r := by
    unfold rate
    dsimp only
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact le_add_of_nonneg_left (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le (by positivity))
  have heq := mul_le_mul_of_nonneg_left hs (show
      0 ≤ 2*L*P*C*A*n*r^d*r^(-(alpha d e+1))*h^2 by positivity)
  unfold interpRate shiftCost
  dsimp only
  unfold Z at heq
  linarith only [heq]

#print axioms interp_cost
#print axioms interp_rate
end Mid
end KineticRiesz.Pro.MainC
