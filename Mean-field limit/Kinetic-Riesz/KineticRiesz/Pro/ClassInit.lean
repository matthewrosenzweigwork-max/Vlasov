module
public import KineticRiesz.Pro.ClassPrepared

/-! Simultaneous choice of the smooth array probabilities and KL convergence for
all fixed marginals. This is the product-representative construction used for
the smooth rows in th:main. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric InformationTheory
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneG.Failure
open KineticRiesz.Impl.LaneA.ThClassFbAsym KineticRiesz.Impl.LaneA.ThClassFbGrowth
attribute [local instance] phaseHaar configHaar
variable {d q n N k : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ} {c θ β η lam : ℝ}
variable {nG m : ℕ → ℕ} {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}


variable {P : (N : ℕ) → Measure (DataSp d q (nG N) (side N))} {W : ℝ}

theorem prepared_limit (hb : BumpWith q hq c h μ)
    (hn : Tendsto (fun N => (nG N:ℝ)) atTop atTop) (hθ : 0 < θ) (hθ' : θ < 1)
    {B : ℝ} (hB : 0 < B) (hN : ∀ᶠ N : ℕ in atTop, (N:ℝ) ≤ (nG N:ℝ)^B)
    (hP : ∀ᶠ N in atTop, Prepared hq μ θ W N (P N)) (k : ℕ) :
    Tendsto (fun n => klDiv (marg k n (arrayLaw hq (k+n) (P (k+n)))) (prodLaw μ k))
      atTop (𝓝 0) := by
  obtain ⟨D,_,hD⟩ := noisy_rate hB hn hN hθ d k
  have hl := (normal_limit hb hn k).add (overlap_limit hn hθ' D W k)
  rw [add_zero] at hl
  have hk : Tendsto (fun n => k+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n k) tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hl.comp hk)
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hk.eventually hP,hk.eventually hD,
    (hn.comp hk).eventually (eventually_gt_atTop 0)] with n hP' hD' hn'
  obtain ⟨p,hp,hkl⟩ := hP'.entropy k (Nat.le_add_right _ _)
  exact hkl.trans (add_le_add le_rfl ((mul_le_mul_right hD' p).trans (overlap_apply hn' hp)))

theorem smooth_data {s A A' A'' R : ℝ} (hb : BumpWith q hq c h μ)
    (hP : PowersCond (d-q) q s (orbitExcess d q s) β η lam A A' A'' R θ)
    (hG : IsGridFamily q β η lam nG m side) :
    ThMain.smoothData μ hq θ nG side := by
  have hn := tendsto_nG hG hP.1 hP.2.2.2.1
  obtain ⟨hβ,_,hη,hlam,hl,_,_,_,hR,hRθ,hθ',_⟩ := hP
  have hθ := hR.trans hRθ
  obtain ⟨B,hB,hN⟩ := vertex_bound hG hβ hlam hl
  obtain ⟨W,hW⟩ := prepared_ev hb hG hn hη hl hθ
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp hW
  have hAll (N : ℕ) : ∃ (P : Measure (DataSp d q (nG N) (side N))) (b : ℝ),
      0 < b ∧ b < 1 ∧ IsProbabilityMeasure P ∧
        (N₀ ≤ N → Prepared hq μ θ W N P ∧ b = 1 - massKept μ (trimScale (nG N))) := by
    by_cases h : N₀ ≤ N
    · obtain ⟨P,hP⟩ := h₀ N h
      exact ⟨P,_,sub_pos.mpr hP.lt,sub_lt_self _ hP.pos,hP.prob,fun _ => ⟨hP,rfl⟩⟩
    · exact ⟨Measure.dirac 0,1/2,by norm_num,by norm_num,inferInstance,fun h' => (h h').elim⟩
  choose P b hb0 hb1 hP hPb using hAll
  have hev : ∀ᶠ N in atTop, Prepared hq μ θ W N (P N) :=
    (eventually_ge_atTop N₀).mono fun N hN => (hPb N hN).1
  refine ⟨P,b,hb0,hb1,?_,hP,?_,fun k _ => prepared_limit hb hn hθ hθ' hB hN hev k,
    hev.mono fun _ h => h.pair, hev.mono fun _ h => h.reps, hev.mono fun _ h => h.jit⟩
  · have ht := (trim_limit hb hn).const_sub 1
    rw [sub_self] at ht
    exact ht.congr' ((eventually_ge_atTop N₀).mono fun N h => (hPb N h).2.symm)
  · filter_upwards [eventually_ge_atTop N₀] with N h
    rw [(hPb N h).2,sub_sub_cancel]
    exact (hPb N h).1.raw

#print axioms smooth_data

end KineticRiesz.Pro.Class
