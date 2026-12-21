module
public import KineticRiesz.Pro.MainCDeletedSecond
public import KineticRiesz.Pro.MainCSpeedAll
public import KineticRiesz.Pro.MainCScoreOne
public import KineticRiesz.Pro.MainCScoreRate
public import KineticRiesz.Pro.MainCRows
public import KineticRiesz.Pro.MainCClipNumeric
public import KineticRiesz.Pro.MainCAllPowers
public import KineticRiesz.Pro.MainCClipVelAverage

/-! Deleted centered pairs for manuscript lines 2969–2997. The denominator
is independent of the set of retained labels. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r R t b h l : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {s xs e a c₀ c₁ c₂ κ p ξ γ : ℝ}

theorem mid_deleted_difference (hN : 2 ≤ N) (I : Finset (Fin N))
    (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
    (V W : Phase d → Phase d → ℝ) {C D : ℝ}
    (hV : StronglyMeasurable (Function.uncurry V)) (hC : ∀ z y, |V z y| ≤ C)
    (hW : StronglyMeasurable (Function.uncurry W)) (hD : ∀ z y, |W z y| ≤ D) :
    let S := fun (U : Phase d → Phase d → ℝ) (z : Config d N) =>
      pairAggr I (fun i j => recenter μ U (z i) (z j))
    eLpNorm (fun z => S V z - S W z) 2 (Measure.pi fun _ : Fin N => μ) ^ 2 ≤
      64 * (eLpNorm (Function.uncurry V - Function.uncurry W) 2 (μ.prod μ)) ^ 2 := by
  intro S
  let U := fun x y => V x y - W x y
  have hU : StronglyMeasurable (Function.uncurry U) := hV.sub hW
  have hc := (recenter_props (μ := μ) (T := U) hU (C+D)
    (fun x y => (abs_sub _ _).trans (add_le_add (hC x y) (hD x y)))).2.2
  have he : (fun z => S V z - S W z) = S U := by
    funext z
    unfold S U
    rw [recenter_sub_bdd (μ := μ) hV hC hW hD, pairAggr_sub]
  rw [he]
  have hq := (deleted_second hN I μ _ hc).trans
    (mul_le_mul_right (recenter_square (μ:=μ) (V:=U) hU) _)
  refine (pow_le_pow_left₀ bot_le hq 2).trans_eq ?_
  change (2 * (4 * eLpNorm (Function.uncurry U) 2 (μ.prod μ))) ^ 2 =
    64 * (eLpNorm (Function.uncurry U) 2 (μ.prod μ)) ^ 2
  ring

theorem mid_B_bounds (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    {D : ℝ} {Cp : ℝ → ℝ}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    (hN : 2 ≤ N) (hQ : WindowBounds K χ ψ f (aAt a₀ Zf) T N e c₀ r R b l h D Cp Q)
    (ht : t ∈ Icc (0:ℝ) T) (c : Bool) :
    let U := B K χ ψ f (aAt a₀ Zf) r b l h c Q
    StronglyMeasurable (fun z : Phase d × Phase d => U (t,z)) ∧
      ∃ C : ℝ, ∀ z y, |U (t,z,y)| ≤ C := by
  intro U
  obtain ⟨hU,_,_⟩ := projected_transport hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr
    (hQ.hl.trans_le hQ.hlb) hN hQ.hR hQ.hR1 hQ.hh hQ.hh1 hQ.hr1 hQ.hb1 hQ.hl c hQ.path
  obtain ⟨M,_,hG⟩ := pairG_bound_lip hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hQ.hr
    (hQ.hl.trans_le hQ.hlb) hQ.hr1 hQ.hb1 hQ.hl c
  have hc : Continuous (fun z : Phase d × Phase d => U (t,z)) :=
    hU.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) (fun z => ⟨ht,mem_univ _⟩)
  exact ⟨hc.stronglyMeasurable,(M:ℝ)*h,fun z y =>
    (pairBA_bound hQ.hh ht (fun u hu => (hG u hu).1) Q (z,y)).1⟩

theorem mid_plain_power {D g : ℝ} (hN : 1 ≤ (N:ℝ)) (hr : r ∈ Ioc (0:ℝ) 1)
    (hrt : r ≤ (N:ℝ)^(-c₀)) (hh : h ∈ Ioc (0:ℝ) 1) (hD : 0 ≤ D)
    (hξ : 2*ξ ≤ κ) (hf : 0 < 2*xStar e-κ) (hg : g ≤ c₀*(2*xStar e-κ)) :
    ENNReal.ofReal (Acal d e N r) *
      (64 * ENNReal.ofReal (D * r^(2*xStar e) * lam d e κ N r * h) / (ENNReal.ofReal (r^ξ/8))^2) ≤
        ENNReal.ofReal (4096 * D * (N:ℝ)^(-g)) := by
  have hN₀ : (0:ℝ) < N := by linarith
  have h0 := hr.1
  have hh0 := hh.1
  have hl : 0 < lam d e κ N r := by unfold lam; positivity
  have ha : 0 < Acal d e N r := by unfold Acal; positivity
  have hξ' : 0 < r^ξ := by positivity
  have h64 : (64:ℝ≥0∞) = ENNReal.ofReal (64:ℝ) := by norm_num
  rw [h64,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_div_of_pos (by positivity),← ENNReal.ofReal_mul ha.le]
  apply ENNReal.ofReal_le_ofReal
  have hx : r^(2*xStar e) / (r^ξ)^2 ≤ 1 := by
    rw [div_le_one (by positivity),sq,← Real.rpow_add h0]
    exact Real.rpow_le_rpow_of_exponent_ge h0 hr.2 (by linarith)
  have hy : Acal d e N r * lam d e κ N r ≤ (N:ℝ)^(-g) := by
    rw [Acal,score_lambda_eq d e κ hN₀ h0]
    refine (Real.rpow_le_rpow h0.le hrt hf.le).trans ?_
    rw [← Real.rpow_mul hN₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  calc
    _ = 4096 * D * (Acal d e N r * lam d e κ N r) *
        (r^(2*xStar e)/(r^ξ)^2*h) := by ring
    _ ≤ 4096 * D * (Acal d e N r * lam d e κ N r) :=
      mul_le_of_le_one_right (by positivity) (mul_le_one₀ hx hh0.le hh.2)
    _ ≤ _ := mul_le_mul_of_nonneg_left hy (by positivity)

theorem mid_diff_tail {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → ℝ}
    {D g : ℝ} (hN : 1 ≤ (N:ℝ)) (hr : r ∈ Ioc (0:ℝ) 1)
    (hrt : r ≤ (N:ℝ)^(-c₀)) (hh : h ∈ Ioc (0:ℝ) 1) (hD : 0 ≤ D)
    (hξ : 2*ξ ≤ κ) (hf : 0 < 2*xStar e-κ) (hg : g ≤ c₀*(2*xStar e-κ))
    (h : (eLpNorm F 2 μ)^2 ≤ 64 * ENNReal.ofReal (D * r^(2*xStar e) * lam d e κ N r * h)) :
    ENNReal.ofReal (Acal d e N r) * μ {z | r^ξ/8 < |F z|} ≤
        ENNReal.ofReal (4096 * D * (N:ℝ)^(-g)) := by
  have hne : eLpNorm F 2 μ ≠ ⊤ := by
    intro he
    rw [he,ENNReal.top_pow two_ne_zero] at h
    exact lt_irrefl _ (h.trans_lt (by finiteness))
  have hr₀ := hr.1
  have hm := mid_markov (j:=2) (by decide) (show 0 < r^ξ/8 by positivity) (μ:=μ) (f:=F)
    (by simpa using hne)
  norm_num at hm
  refine le_trans (mul_le_mul_right (hm.trans (ENNReal.div_le_div_right h _)) _)
    (mid_plain_power hN hr hrt hh hD hξ hf hg)

#print axioms mid_deleted_difference
#print axioms mid_B_bounds
#print axioms mid_plain_power
#print axioms mid_diff_tail
end KineticRiesz.Pro.MainC
