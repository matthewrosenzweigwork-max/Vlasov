module
public import KineticRiesz.Pro.MainPCost
public import KineticRiesz.Pro.MainPMeas
public import KineticRiesz.Pro.MainPMajor
public import KineticRiesz.Impl.LaneC.LemFieldderA2T2
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

namespace Fine

/-- The three choices of score exponents are (2,0), (1,0), and (0,1). -/
theorem point_cost
    (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hf₀ : IsLengthAdmissible w f₀) (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀) (hM : 0 < M)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hrpos : 0 < r) (hb : 0 < b) (ht : t ∈ Icc (0:ℝ) T) (hu : u ∈ Icc (0:ℝ) t)
    {i j : Fin N} (hij : i ≠ j)
    {A B D C Cq : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hC : 0 ≤ C) (hq : 0 ≤ Cq)
    (hcost : HitCosts K χ r₀ M δ α r b h f a₀ Zf t u A B D N) :
    Cost (prodLaw (f t) N) (pointBound K χ r₀ M δ α r b h f a₀ Zf i j t u C Cq)
      (fullCost r α (t-u) C Cq A B D) := by
  have huT : u ∈ Icc (0:ℝ) T := ⟨hu.1,hu.2.trans ht.2⟩
  have hΔ := fun k : Fin N => delta_meas hd hK2 hs hKb hr hw hsol ht k
  obtain ⟨_,_,hG⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  let W := fun i j : Fin N => charge K χ r₀ M δ α r b h f a₀ Zf i j t u
  have hm (k l : Fin N) (m n : ℕ) : Measurable (W k l m n) := by
    have hX (k l : Fin N) : Measurable fun z : Config d N =>
        Xhat K χ r₀ M δ h α f Zf Finset.univ z k l t u := by
      simp_rw [← same_shift hd hK2 hs hKb hr hw hsol hZ hf₀ χ r₀ M δ α h ht huT]
      exact (shifted_fam hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ α h t k l).cont.measurable.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have ha (k : Fin N) :=
      (((hG t ht).1.continuous.measurable.comp (show Measurable (fun z : Config d N => z k) from measurable_pi_apply k)).add_const b).inv
    have hhit : Measurable fun z => if ‖diff K χ r₀ M δ α h f Zf k l t u z‖ ≤ 2*r then (1:ℝ) else 0 :=
      Measurable.ite (measurableSet_le ((hX k l).sub (hX l k)).norm measurable_const)
        measurable_const measurable_const
    exact (hhit.mul ((ha k).pow_const m)).mul ((ha l).pow_const n)
  have hw0 (k l : Fin N) (m n : ℕ) (z : Config d N) : 0 ≤ W k l m n z := by
    have ha (k : Fin N) : 0 ≤ aAt a₀ Zf t (z k) := (ha₀.2.1 _).1
    unfold W charge
    exact mul_nonneg (mul_nonneg (by split <;> norm_num)
      (pow_nonneg (inv_nonneg.mpr (add_nonneg (ha _) hb.le)) _))
        (pow_nonneg (inv_nonneg.mpr (add_nonneg (ha _) hb.le)) _)
  have hc (k l : Fin N) (hkl : k ≠ l) (m n : ℕ) (h₁ : m ≤ 2) (h₂ : n ≤ 2) :
      Cost (prodLaw (f t) N) (combo K χ r₀ M δ α r b h f a₀ Zf k l t u Cq m n) (Cq*B + D) := by
    obtain ⟨_,h₃,h₄⟩ := hcost.bounds k l hkl m n h₁ h₂
    have hb' := Bfield_param_gen hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ h α Finset.univ
      (fun (_ : ℝ) (z : Config d N) => z)
      (fun k => IsParamC1On.of_contDiff (by fun_prop)) k l t
    have hv : Measurable (dev K χ r₀ M δ α h f Zf k l t) :=
      (hΔ k).sub (show Continuous (fun z => Bfield K χ r₀ M δ h α f Zf Finset.univ z k l t t)
        from (show Differentiable ℝ _ from hb'.2.1 t ht).continuous).measurable
    have hp : Measurable (push K χ r₀ M δ α h f Zf k l t u) :=
      Finset.measurable_fun_sum Finset.univ fun q _ =>
        measurable_clm_apply (v_meas (U := fun _ : Config d N => u) (Z := id)
          hd hK2 hs hKb hr hw hsol hZ hf₀ hχ hr₀ hM δ α h ht k l q
            measurable_const measurable_id (fun _ => huT)) (hΔ q)
    have hdev : Cost (prodLaw (f t) N) (fun z => W k l m n z * ‖dev K χ r₀ M δ α h f Zf k l t z‖) B :=
      ⟨(hm k l m n).mul hv.norm,fun z => mul_nonneg (hw0 _ _ _ _ z) (norm_nonneg _),hB,h₃⟩
    have hpush : Cost (prodLaw (f t) N) (fun z => W k l m n z * ‖push K χ r₀ M δ α h f Zf k l t u z‖) D :=
      ⟨(hm k l m n).mul hp.norm,fun z => mul_nonneg (hw0 _ _ _ _ z) (norm_nonneg _),hD,h₄⟩
    exact (hdev.scale Cq hq).add hpush
  have hscore : Cost (prodLaw (f t) N) (fun z => W i j 2 0 z * ‖DeltaK K (f t) z i‖) A :=
    ⟨(hm i j 2 0).mul (hΔ i).norm,fun z => mul_nonneg (hw0 _ _ _ _ z) (norm_nonneg _),
      hA,(hcost.bounds i j hij 2 0 le_rfl (by decide)).1⟩
  exact Cost.scale C hC ((hscore.scale (r^(-α)) (by positivity)).add
    (((hc i j hij 1 0 (by decide) (by decide)).add (hc j i hij.symm 0 1 (by decide) (by decide))).scale
      (r^(-(α+1))*(t-u)) (mul_nonneg (by positivity) (sub_nonneg.mpr hu.2))))

#print axioms point_cost
end Fine
end KineticRiesz.Pro.MainC
