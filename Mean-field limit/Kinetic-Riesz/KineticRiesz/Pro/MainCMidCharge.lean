module
public import KineticRiesz.Pro.MainPMeas
public import KineticRiesz.Impl.LaneC.LemFieldderEshiftI
public import KineticRiesz.Pro.MainCMidResidual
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

theorem dir_num {C h H τ x y a d w : ℝ}
    (hc : 0 ≤ C) (hh : h ∈ Ioc (0:ℝ) 1) (hH : H ∈ Ioc (0:ℝ) 1) (hw : 0 ≤ w) :
    w * (C*h*x^2 + C*h^2*x*y + C*τ*(a+d)) ≤
      (2*C*h*H) * (w * (H⁻¹*x)^2 + w*y^2) + C*τ*(w*a+w*d) := by
  have hx := sq_nonneg (H⁻¹*x)
  have hy := sq_nonneg y
  have hm := mul_le_mul_of_nonneg_right hh.2 (add_nonneg hx hy)
  have hn := mul_le_mul_of_nonneg_right hH.2 hx
  have hw' : H*(H⁻¹*x)^2 + h*(H⁻¹*x)*y ≤ 2 * ((H⁻¹*x)^2 + y^2) := by
    nlinarith [mul_nonneg hh.1.le (sq_nonneg (H⁻¹*x-y))]
  have h0 := hh.1
  have h0' := hH.1
  have h2 := mul_le_mul_of_nonneg_left hw' (show 0 ≤ w*C*h*H by positivity)
  have h3 : w*C*h*H*(H*(H⁻¹*x)^2 + h*(H⁻¹*x)*y) = w*(C*h*x^2 + C*h^2*x*y) := by
    field_simp
    <;> ring
  rw [h3] at h2
  linarith

theorem vder_meas {U : Config d N → Pos d} (hU : Continuous U) (k : Fin N) :
    Measurable fun z => vDeriv U z k := by
  let g (z : Config d N) (v : Pos d) := U (Function.update z k ((z k).1,v))
  have hg : Continuous (Function.uncurry g) := by
    unfold Function.uncurry g
    refine hU.comp (continuous_pi fun l => ?_)
    by_cases h : l = k
    · subst l; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne h]; fun_prop
  exact (measurable_fderiv_with_param ℝ (f:=g) hg).comp
    (measurable_id.prodMk (measurable_pi_apply k).snd)

def fieldCost (_d : ℕ) (C h H τ A B D : ℝ) :=
  2*C*h*H*(A+A) + C*τ*(B+D)

theorem dir_charge {μ : Measure (Config d N)}
    {W : Config d N → ℝ} {U V X Y : Config d N → Pos d}
    {C τ A B D : ℝ} (hc : 0 ≤ C) (hτ : 0 ≤ τ) (hh : h ∈ Ioc (0:ℝ) 1) (hH : H ∈ Ioc (0:ℝ) 1)
    (hw : Measurable W) (hw0 : ∀ z, 0 ≤ W z) (hU : Measurable U) (hV : Measurable V)
    (hX : Measurable X) (hY : Measurable Y)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (h1 : ∫⁻ z, ENNReal.ofReal (W z * ‖H⁻¹ • U z‖^2) ∂μ ≤ ENNReal.ofReal A)
    (h2 : ∫⁻ z, ENNReal.ofReal (W z * ‖V z‖^2) ∂μ ≤ ENNReal.ofReal A)
    (h3 : ∫⁻ z, ENNReal.ofReal (W z * ‖X z‖) ∂μ ≤ ENNReal.ofReal B)
    (h4 : ∫⁻ z, ENNReal.ofReal (W z * ‖Y z‖) ∂μ ≤ ENNReal.ofReal D) :
    Cost μ (fun z => W z * (C*h*‖U z‖^2 + C*h^2*‖U z‖*‖V z‖ + C*τ*(‖X z‖ + ‖Y z‖)))
      (fieldCost d C h H τ A B D) := by
  have hh0 := hh.1
  have hH0 := hH.1
  have c₁ : Cost μ (fun z => W z * ‖H⁻¹ • U z‖^2) A :=
    ⟨hw.mul (((show Measurable (fun _ : Config d N => H⁻¹) from measurable_const).smul hU).norm.pow_const 2),
      fun z => mul_nonneg (hw0 z) (sq_nonneg _),hA,h1⟩
  have c₂ : Cost μ (fun z => W z * ‖V z‖^2) A :=
    ⟨hw.mul (hV.norm.pow_const 2),fun z => mul_nonneg (hw0 z) (sq_nonneg _),hA,h2⟩
  have c₃ : Cost μ (fun z => W z * ‖X z‖) B :=
    ⟨hw.mul hX.norm,fun z => mul_nonneg (hw0 z) (norm_nonneg _),hB,h3⟩
  have c₄ : Cost μ (fun z => W z * ‖Y z‖) D :=
    ⟨hw.mul hY.norm,fun z => mul_nonneg (hw0 z) (norm_nonneg _),hD,h4⟩
  have c := ((c₁.add c₂).scale (2*C*h*H) (by positivity)).add
    ((c₃.add c₄).scale (C*τ) (by positivity))
  refine ⟨by fun_prop,fun z => mul_nonneg (hw0 z) (by positivity),c.cn,?_⟩
  refine le_trans (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_) c.bd
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hH0)]
  exact dir_num hc hh hH (hw0 z)

def pairRate (d : ℕ) (C L P h H r α τ A B D E : ℝ) :=
  let g := fieldCost d C h H τ A B D
  L*P*r^(-(α+1))*(g+g) + L*P*r^(-α)*(2+C)*(E+E)

def extraMoments (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α r b : ℝ)
    (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (t u B D : ℝ) (N : ℕ) : Prop :=
  ∀ i j : Fin N, i ≠ j → ∀ l m : ℕ, l ≤ 2 → m ≤ 2 →
    let W := weight K χ r₀ M δ H α r b f a₀ Zf (Sum.inr (Sum.inl 1)) i j t u l m
    let U := fun z => Ushift K χ r₀ M δ H α f Zf Finset.univ z i j t
    (∫⁻ z, ENNReal.ofReal (W z * ‖DeltaK K (f t) z i -
      Bfield K χ r₀ M δ H α f Zf Finset.univ z i j t t‖) ∂densAtN f t N ≤ ENNReal.ofReal B) ∧
    (∫⁻ z, ENNReal.ofReal (W z * ‖∑ k, vDeriv U z k (DeltaK K (f t) z k)‖)
      ∂densAtN f t N ≤ ENNReal.ofReal D)

theorem remPair_cost (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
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
    ∀ ξ : ℝ → ℝ, |ξ u| ≤ 1 → ∀ N : ℕ, 2 ≤ N → ∀ A S p B D : ℝ,
    0 ≤ A → 0 ≤ S → 0 ≤ B → 0 ≤ D →
    Moments K χ r₀ M δ H e r b h f a₀ Zf t p A S N →
    extraMoments K χ r₀ M δ H (alpha d e) r b f a₀ Zf t u B D N →
    ∀ i j : Fin N, i ≠ j →
    ∫⁻ z, ‖remPair K χ ψ r₀ M δ H (alpha d e) r b f a₀ Zf ξ t z i j u‖ₑ ∂densAtN f t N ≤
      ENNReal.ofReal (pairRate d C L P h H r (alpha d e) (t-u) (shiftCost d H e A r N)
        B D (scoreCost d p h H e S r (alpha d e) N (t-u))) := by
  obtain ⟨L,P,hL,hP,hrm⟩ := remPair_le hd hK2 hs hKb hr hw hsol hZ hf₀ hχ ha₀ hT hψ hαs hj
  obtain ⟨_,_,hG⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  refine ⟨L,P,hL,hP,?_⟩
  intro r₀ M H δ h r b t u hr₀ hM hH hh hrr hb ht hu hut ξ hξ N hN A S p B D hA hS hB hD
    hmom hext i j hij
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
  have hΔ := fun k : Fin N => delta_meas hd hK2 hs hKb hr hw hsol ht k
  let U := fun (k l : Fin N) z => Ushift K χ r₀ M δ H α f Zf Finset.univ z k l t
  have hu' (k l) : Continuous (U k l) :=
    Ushift_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH0 α Finset.univ k l ht
  have hd' (k l : Fin N) (hkl : k ≠ l) (m n : ℕ) (hm' : m ≤ 2) (hn' : n ≤ 2) :
      Cost (densAtN f t N) (fun z => W 1 k l m n z *
        dirCost K χ r₀ M δ H α f Zf C h t u z k l)
          (fieldCost d C h H (t-u) (shiftCost d H e A r N) B D) := by
    have hb' := Bfield_param_gen hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ H α Finset.univ
      (fun (_ : ℝ) (z : Config d N) => z)
      (fun k => IsParamC1On.of_contDiff (by fun_prop)) k l t
    have hv : Measurable fun z : Config d N => DeltaK K (f t) z k -
        Bfield K χ r₀ M δ H α f Zf Finset.univ z k l t t :=
      (hΔ k).sub (show Continuous (fun z => Bfield K χ r₀ M δ H α f Zf Finset.univ z k l t t)
        from (show Differentiable ℝ _ from hb'.2.1 t ht).continuous).measurable
    have hp : Measurable fun z : Config d N => ∑ q, vDeriv (U k l) z q (DeltaK K (f t) z q) :=
      Finset.measurable_fun_sum Finset.univ fun q _ =>
        measurable_clm_apply (vder_meas (hu' k l) q) (hΔ q)
    have hV := (Vshift_continuous hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH0 α
      Finset.univ k l ht).measurable
    have hq := (hmom u hu 1 ⟨zero_le_one,le_rfl⟩ k l hkl m n hm' hn').1
    obtain ⟨h₃,h₄⟩ := hext k l hkl m n hm' hn'
    exact dir_charge hC.le hτ hh hH (hm 1 k l m n) (hw0 1 k l m n) (hu' k l).measurable hV hv hp
      (by unfold shiftCost; positivity) hB hD (hq false) (hq true) h₃ h₄
  have hs' (ζ) (hζ : ζ ∈ Icc (0:ℝ) 1) :
      Cost (densAtN f t N) (fun z => W ζ i j 2 0 z * ‖DeltaK K (f t) z i‖ *
        atten K χ r₀ M δ H α r h f Zf i j t z) (scoreCost d p h H e S r α N (t-u)) := by
    have hv : Measurable (atten K χ r₀ M δ H α r h f Zf i j t) :=
      measurable_const.min (measurable_const.mul
        ((hu' i j).measurable.norm.add (hu' j i).measurable.norm))
    refine ⟨((hm ζ i j 2 0).mul (hΔ i).norm).mul hv,
      fun z => mul_nonneg (mul_nonneg (hw0 ζ i j 2 0 z) (norm_nonneg (DeltaK K (f t) z i)))
        (le_min zero_le_one (by positivity)),?_,
        (hmom u hu ζ hζ i j hij 2 0 le_rfl (by decide)).2⟩
    unfold scoreCost
    dsimp only
    positivity
  have hx := ((hd' i j hij 1 0 (by decide) (by decide)).add
    (hd' j i hij.symm 0 1 (by decide) (by decide))).scale (L*P*r^(-(α+1))) (by positivity)
  have hy := ((hs' 1 ⟨zero_le_one,le_rfl⟩).add (hs' 0 ⟨le_rfl,zero_le_one⟩)).scale
    (L*P*r^(-α)*(2+C)) (by positivity)
  refine le_trans (lintegral_mono fun z => ?_) (hx.add hy).bd
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((hrm (δ := δ) hr₀ hM hH0 hh0 hrr hb ht hu hut ξ hξ N z i j).trans_eq ?_)
  change _ = L*P*r^(-(α+1)) *
      (W 1 i j 1 0 z * dirCost K χ r₀ M δ H α f Zf C h t u z i j +
       W 1 j i 0 1 z * dirCost K χ r₀ M δ H α f Zf C h t u z j i) +
    L*P*r^(-α)*(2+C) * (W 1 i j 2 0 z * ‖DeltaK K (f t) z i‖ *
      atten K χ r₀ M δ H α r h f Zf i j t z + W 0 i j 2 0 z * ‖DeltaK K (f t) z i‖ *
      atten K χ r₀ M δ H α r h f Zf i j t z)
  have he : W 1 j i 0 1 = W 1 i j 1 0 := weight_flip i j _ _ _
  have he0 : W 0 i j 2 0 = weight K χ r₀ M δ H α r b f a₀ Zf (Sum.inl ()) i j t u 2 0 := by
    funext z
    have hx0 : hitDiff K χ r₀ M δ H α f Zf Finset.univ (Sum.inr (Sum.inl 0)) z i j t u =
        hitDiff K χ r₀ M δ H α f Zf Finset.univ (Sum.inl ()) z i j t u := by
      simp [hitDiff,Xtilde]
    simp only [W,weight,hx0]
  rw [he,he0]
  simp only [W,weight,atten,mark,α,pow_zero,pow_one]
  ring

#print axioms remPair_cost
end Mid
end KineticRiesz.Pro.MainC
