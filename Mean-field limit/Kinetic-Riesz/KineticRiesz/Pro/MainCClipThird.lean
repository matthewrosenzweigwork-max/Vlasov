module
public import KineticRiesz.Pro.MainCClipParams
public import KineticRiesz.Pro.MainCClipThirdSum
public import KineticRiesz.Pro.MainCDeleteThird

/-! Manuscript lines 2960–2968 and 3101–3109. For the position-shifted
primitive the clipping cost vanishes after summing and integrating in time.
The starting dyadic index precedes m and N. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneB.Vacuum
open KineticRiesz.Impl.LaneC.LemPairAux
variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {s CK Ca e : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

theorem fine_primitive_clipping_sum (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    {e₂ xs ε a c₀ c₁ c₂ : ℝ} (hx : 5 ≤ d → 0 < xs ∧ xs < 1 / 4 ∧ s ≤ ((d : ℝ) - 1) / 2 - xs)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂) :
    ∃ κ₁ ξ₁ : ℝ, 0 < κ₁ ∧ 0 < ξ₁ ∧ ∀ κ ∈ Ioo (0:ℝ) κ₁, ∀ ξ ∈ Ioo (0:ℝ) ξ₁,
    ∃ δ₁ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₁,
    ∃ h0bar > 0, ∀ h₀ ∈ Ioc (0 : ℝ) h0bar,
    ∃ rbar > 0, ∀ i : ℕ, (2 : ℝ) ^ (-(i : ℝ)) ≤ rbar →
    ∀ N₀ m : ℕ, 1 ≤ m →
      let r := fun n : ℕ => (2:ℝ)^(-(n:ℝ))
      let c := fun (N n : ℕ) => -Real.log (r n) / Real.log N
      let M := fun (N n : ℕ) => (N:ℝ)^(-shiftM d xs c₀ c₁ (c N n))
      let S := fun (N n : ℕ) => fine (N := N) K χ ψ (r i) (M N n) δ (alpha d e)
        (r n) (bb d e κ N (r n)) (h₀ * (r n)^a) f a₀ Zf
      Tendsto (fun N => ∫⁻ t in Icc (0:ℝ) T, ∫⁻ Z,
        ∑ n ∈ (kept i N₀ N c₂ \ kept i N₀ N c₁),
          clipCostAt (amplitude ξ m n) (S N n (t,Z))
            (ustat (fluct (Kr K χ (r n)) (f t)) Z) ∂prodLaw (f t) N)
        atTop (𝓝 0) := by
  by_cases hd35 : 3 ≤ d ∧ d ≤ 5
  · obtain ⟨κ₁,ξ₁,hκ₁,hξ₁,hk⟩ :=
      fine_primitive_clipping hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hd35 hx hrow
    refine ⟨κ₁,ξ₁,hκ₁,hξ₁,?_⟩
    intro κ hκ ξ hξ
    obtain ⟨δ₁,hδ₁,hd'⟩ := hk κ hκ ξ hξ
    refine ⟨δ₁,hδ₁,?_⟩
    intro δ hδ
    obtain ⟨H,hH,hH'⟩ := hd' δ hδ
    refine ⟨H,hH,?_⟩
    intro h₀ hh₀
    obtain ⟨R,hR,hR'⟩ := hH' h₀ hh₀
    refine ⟨R,hR,?_⟩
    intro i hi N₀ m hm r c M S
    obtain ⟨N₁,C,γ,_,hγ,hclip⟩ := hR' i hi
    have hc : 0 < c₂ ∧ c₀ ≤ c₁ := by
      rcases hrow with ⟨h,-⟩ | ⟨_,_,_,h₀,h₁,h₂⟩ | ⟨_,_,_,h₀,h₁,h₂⟩ |
        ⟨_,_,_,h₀,h₁,h₂⟩ | ⟨h,-⟩
      · omega
      · rw [h₀,h₁,h₂]; norm_num
      · rw [h₀,h₁,h₂]; norm_num
      · rw [h₀,h₁,h₂]; norm_num
      · omega
    refine force_clip_sum_decay hK2 hf₀ hsol hχ (S := S) (C := C) hc.1 hγ ?_
    filter_upwards [eventually_ge_atTop N₁] with N hN₁
    intro n hn
    obtain ⟨hn₂,hn₁⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hN,hN₀,hin,hr₂⟩ := mem_kept.mp hn₂
    have hr₁ : r n < (N:ℝ)^(-c₁) :=
      lt_of_not_ge fun h => hn₁ (mem_kept.mpr ⟨hN,hN₀,hin,h⟩)
    have hN1 : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
    have hr₀ : r n < (N:ℝ)^(-c₀) := hr₁.trans_le
      (Real.rpow_le_rpow_of_exponent_le hN1.le (neg_le_neg hc.2))
    obtain ⟨_,_,hpr⟩ := shift_params_radius hrow hN1 hr₂ hr₀
    refine ⟨hr₂,?_⟩
    intro t ht
    refine ⟨?_,hclip N hN₁ n hin hr₂ hr₁ _ _ hpr t ht m hm⟩
    have hrp : 0 < r n := by unfold r; positivity
    have hrip : 0 < r i := by unfold r; positivity
    have hNp : 0 < (N:ℝ) := by linarith
    have hMp : 0 < M N n := by unfold M; positivity
    have hbp : 0 < bb d e κ N (r n) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hrp _) (le_max_left _ _)
    have hhp : 0 < h₀ * (r n)^a := mul_pos hh₀.1 (Real.rpow_pos_of_pos hrp _)
    have he (Z : Config d N) : S N n (t,Z) =
        orderedField (fineTerm K χ ψ (r i) (M N n) δ (alpha d e)
          (r n) (bb d e κ N (r n)) (h₀ * (r n)^a) f a₀ Zf t) Finset.univ Z :=
      (fineTerm_all hhp ht.1 Z).symm
    simp_rw [he]
    exact orderedField_meas
      (fineTerm_meas hd hK2 hs hKb hr hw hf₀ ha₀ hsol hZ hχ hψ hrip hMp ht hrp hbp hhp) _
  · have hc : c₂ = c₁ := by
      rcases hrow with ⟨_,_,_,_,h₁,h₂⟩ | ⟨h,-⟩ | ⟨h,-⟩ | ⟨h,-⟩ | ⟨_,_,_,_,h₁,h₂⟩
      · exact h₂.trans h₁.symm
      · omega
      · omega
      · omega
      · exact h₂.trans h₁.symm
    refine ⟨1,1,one_pos,one_pos,fun κ _ ξ _ => ⟨1,one_pos,fun δ _ =>
      ⟨1,one_pos,fun h₀ _ => ⟨1,one_pos,?_⟩⟩⟩⟩
    intro i _ N₀ m _ r c M S
    simp [hc]

#print axioms fine_primitive_clipping_sum
end KineticRiesz.Pro.MainC
