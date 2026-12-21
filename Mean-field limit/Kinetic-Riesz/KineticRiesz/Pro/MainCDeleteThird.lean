module
public import KineticRiesz.Pro.MainCDeleteBad
public import KineticRiesz.Pro.MainCDeleteBound
public import KineticRiesz.Pro.MainCBudget
public import KineticRiesz.Impl.LaneC.PropGradientTAsmFinal

/-! Equation (midclip), third range. We use the actual fixed-source T conjunct
at a table row, so the deleted estimate holds pointwise in both retained labels. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneM.Grad KineticRiesz.Impl.LaneB.Vacuum

open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u s CK Ca e : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Impl.LaneC.ShiftsAux
theorem fine_primitive_clipping (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hd35 : 3 ≤ d ∧ d ≤ 5)
    {e₂ xs ε a c₀ c₁ c₂ : ℝ} (hx : 5 ≤ d → 0 < xs ∧ xs < 1 / 4 ∧ s ≤ ((d : ℝ) - 1) / 2 - xs)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂) :
    ∃ κ₁ ξ₁ : ℝ, 0 < κ₁ ∧ 0 < ξ₁ ∧ ∀ κ ∈ Ioo (0:ℝ) κ₁, ∀ ξ ∈ Ioo (0:ℝ) ξ₁,
    ∃ δ₁ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₁,
    ∃ h0bar > 0, ∀ h₀ ∈ Ioc (0 : ℝ) h0bar,
    ∃ rbar > 0, ∀ n₀ : ℕ, (2 : ℝ) ^ (-(n₀ : ℝ)) ≤ rbar →
    ∃ N₀ : ℕ, ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ n : ℕ, n₀ ≤ n →
      (N : ℝ) ^ (-c₂) ≤ (2 : ℝ) ^ (-(n : ℝ)) → (2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₁) →
      ∀ q m₀ : ℝ,
        IsParamsRow d xs c₀ c₁ (-Real.log ((2 : ℝ) ^ (-(n : ℝ))) / Real.log N) q m₀ →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ m : ℕ, 1 ≤ m →
        let r := (2:ℝ)^(-(n:ℝ))
        let r₀ := (2:ℝ)^(-(n₀:ℝ))
        let M := (N:ℝ)^(-m₀)
        let b := bb d e κ N r
        let h := h₀ * r^a
        ∫⁻ Z, clipCostAt (amplitude ξ m n) (fine K χ ψ r₀ M δ (alpha d e) r b h f a₀ Zf (t,Z))
          (ustat (fluct (Kr K χ r) (f t)) Z) ∂prodLaw (f t) N ≤
          ENNReal.ofReal (C * (N:ℝ)^(-γ)) := by
  obtain ⟨κG,hκG,hgrad⟩ := prop_gradient_T hd hd35 K s hs hK2 CK hKb hr w f₀ hw hf₀
    a₀ Ca ha₀ T hT χ hχ ψ hψ f Φ hsol Zf hZ hx hrow
  obtain ⟨-,he0,he1,hα1,hαs,-,-,-,ha,hc₀,hc₁,hc₁₂,hc₂α,_⟩ := row_facts hd35 hr hx hrow
  obtain ⟨κS,hκS,δR,hδR,hδR1,hreg⟩ := tasm_regime hd35 hr hx hrow
  obtain ⟨γ,hγ,hrate⟩ := tasm_rate hd35 hrow
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  have hx0 : 0 < xStar e := by unfold xStar; linarith
  have hκb : 0 < (1 - c₂ * (alpha d e - 1))/c₂ := div_pos (by linarith) hc₂
  refine ⟨min κG (min (xStar e) ((1 - c₂ * (alpha d e - 1))/c₂)),
    min (xStar e) (γ/(2*c₂)),lt_min hκG (lt_min hx0 hκb),lt_min hx0 (by positivity),?_⟩
  intro κ hκ ξ hξ
  obtain ⟨hκ',hκe,hκb'⟩ := (show κ < κG ∧ κ < xStar e ∧ κ < (1 - c₂ * (alpha d e - 1))/c₂
    by simpa only [lt_min_iff] using hκ.2)
  have hκc : c₂ * (alpha d e - 1 + κ) ≤ 1 := by
    rw [lt_div_iff₀ hc₂] at hκb'; nlinarith
  obtain ⟨hξe,hξγ⟩ := lt_min_iff.mp hξ.2
  rw [lt_div_iff₀ (by positivity : 0 < 2*c₂)] at hξγ
  have hγ' := markGamma_pos hc₁ hξe hξ.1 (show 2*c₂*ξ < γ by linarith)
  obtain ⟨δG,hδG,hgrad⟩ := hgrad κ ⟨hκ.1,hκ'⟩
  refine ⟨min δR δG,lt_min hδR hδG,?_⟩
  intro δ hδ
  obtain ⟨hδr,hδg⟩ := lt_min_iff.mp hδ.2
  have hδ1 := hδr.trans_le hδR1
  obtain ⟨hG,hhG,hgrad⟩ := hgrad δ ⟨hδ.1,hδg⟩
  refine ⟨min 1 hG,lt_min one_pos hhG,?_⟩
  intro h₀ hh₀
  obtain ⟨hh,hg⟩ := le_min_iff.mp hh₀.2
  obtain ⟨rG,hrG,hgrad⟩ := hgrad h₀ ⟨hh₀.1,hg⟩
  refine ⟨min (1/2) rG,lt_min (by norm_num) hrG,?_⟩
  intro n₀ hn₀
  obtain ⟨hr₀1,hr₀G⟩ := le_min_iff.mp hn₀
  let r₀ := (2:ℝ)^(-(n₀:ℝ))
  have hr₀ : 0 < r₀ := by unfold r₀; positivity
  have hr₀d : ∃ n₀ : ℕ, r₀ = (2:ℝ)^(-(n₀:ℝ)) := ⟨n₀,rfl⟩
  obtain ⟨N₁,CG,hCG,γG,hγG,hgrad⟩ := hgrad n₀ hr₀G
  obtain ⟨N₂,hreg⟩ := hreg δ hδ.1 hδr h₀ hh₀.1 hh _ hr₀
  obtain ⟨N₃,hrate⟩ := hrate κ hκ.1 hκe.le h₀ hh₀.1 hh
  obtain ⟨G,hG,N₄,hbnd⟩ := markBad_bound hK2 hs hKb hr hw hf₀ hT hsol hZ hr₀ hd35 hr₀d
    hκS hαs δ hδ.1 hδ1 c₂
  obtain ⟨A,B,C₀,C₁,C₂,C₃,hA,hB,hC₀,hC₁,hC₂,hC₃,N₅,hclip⟩ :=
    fine_clip_rate hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hr₀ hd35 hr₀d hκS hαs δ hδ.1 hδ1 hψ
  refine ⟨max (max (max 2 N₁) (max N₂ N₃)) (max N₄ N₅),fineClipConst A B C₀ C₁ C₂ C₃ CK s CG G,
    markGamma e γ c₁ c₂ ξ,?_,hγ',?_⟩
  · unfold fineClipConst markPowConst singleCoef doubleCoef weightCoef markC
    positivity
  intro N hN n hn hrb hrt q m₀ hpr t ht m hm r r₀' M b h
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 : 0 < (N:ℝ) := by linarith
  have hr0 : 0 < r := by unfold r; positivity
  have hr12 : r ≤ 1/2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    (neg_le_neg (Nat.cast_le.mpr hn))).trans hr₀1
  have hr1 : r ≤ 1 := by linarith
  have hβ : 0 ≤ beta e := by unfold beta; linarith
  obtain ⟨hbl,hb1⟩ := bb_bounds (κ := κ) hN1 hr0 hr1 hrb hc₂.le hβ (by linarith [hκ.1]) hκc
  have hb0 : 0 < b := (Real.rpow_pos_of_pos hN0 _).trans_le hbl
  have hh0 : 0 < h := mul_pos hh₀.1 (Real.rpow_pos_of_pos hr0 _)
  have hh1 : h ≤ 1 := (mul_le_mul hh (Real.rpow_le_one hr0.le hr1 ha.le)
    (Real.rpow_nonneg hr0.le _) zero_le_one).trans_eq (one_mul _)
  have hR := hreg N (by omega) r hrb hrt q m₀ hpr
  have hE := hrate N (by omega) r hrb hrt q m₀ hpr
  have hD := hbnd N (by omega) h M hR t ht r b hrb hbl
  have hL : r^ξ ≤ amplitude ξ m n :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast hm : 1 ≤ (m:ℝ))
  refine le_trans (hclip N (by omega) h M hR t ht b ⟨hb0,hb1⟩ r ⟨hr0,hr12⟩
      (amplitude ξ m n) (amplitude_pos hm _ _) (ENNReal.ofReal CG) ?_)
    (fineClipRate_bound hd hαs hN2 ⟨hr0,hr1⟩ hrb hrt hξ.1 hξe hγ hL ⟨hh0,hh1⟩ hb0
      hA hB hC₀ hC₁ hCG hG hD hE)
  intro del hdel x
  have hc₀₁ : c₀ ≤ c₁ := by
    rcases hrow with ⟨h,-⟩ | ⟨h,_,_,h₀,h₁,_⟩ | ⟨h,_,_,h₀,h₁,_⟩ |
      ⟨h,_,_,h₀,h₁,_⟩ | ⟨h,-⟩
    · omega
    · rw [h₀,h₁]; norm_num
    · rw [h₀,h₁]; norm_num
    · rw [h₀,h₁]; norm_num
    · omega
  have hr₀' : r < (N:ℝ)^(-c₀) := hrt.trans_le
    (Real.rpow_le_rpow_of_exponent_le hN1 (neg_le_neg hc₀₁))
  have hgrad' := hgrad CG le_rfl γG ⟨hγG,le_rfl⟩ N (by omega) hN2 n hn hrb hr₀' q m₀ hpr
    t ht del hdel (clipTriangle t h) (clipTriangle_meas _ _) (clipTriangle_le _ _) hrt true x
  simp only [if_neg (not_le.mpr hrt),ite_true] at hgrad'
  exact hgrad'.1.trans (ENNReal.ofReal_le_ofReal (hgrad'.2.trans
    (mul_le_of_le_one_right hCG (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)))))

#print axioms fine_primitive_clipping

end KineticRiesz.Pro.MainC
