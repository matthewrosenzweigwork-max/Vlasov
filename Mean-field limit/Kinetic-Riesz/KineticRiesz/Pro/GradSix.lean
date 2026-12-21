module

public import KineticRiesz.Pro.GradSixRate
public import KineticRiesz.Pro.GradFinalBad
public import KineticRiesz.Pro.GradFinalSplit

/-! # G6-Q. The removal contribution for every coloring.

Use the shift concentration estimate at a power enlarged by 1 + alpha to
pay for the dyadic summation. Use the squared velocity scale in qasm_bad
for the remaining weight. The color sets discharge the incidence conditions.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneB.Vacuum
open scoped ENNReal NNReal

variable {d N : ℕ}
  {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {s CK Ca : ℝ} {w f₀ a₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}



open KineticRiesz.Impl.LaneM.Grad

theorem qrem_bad_weight {M α P C q : ℝ} (hN : (2 : ℝ) ≤ N)
    (hM : (N:ℝ)^(-(1:ℝ)) ≤ M) (hα : 0 ≤ α) (hP : 0 ≤ P) (hC : 0 ≤ C)
    (h : P ≤ C * (N:ℝ)^(-(q + (1 + α)))) :
    0 ≤ (1 + (max 1 0 / Real.log 2 * Real.log N + 2) * M ^ (-α)) * P ∧
    (1 + (max 1 0 / Real.log 2 * Real.log N + 2) * M ^ (-α)) * P ≤
      (3 + 1 / Real.log 2) * C * (N:ℝ)^(-q) := by
  have hN1 : (1:ℝ) ≤ N := by linarith
  have hN0 : (0:ℝ) < N := by linarith
  have hM0 : 0 < M := (Real.rpow_pos_of_pos hN0 _).trans_le hM
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlg : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hlg' : Real.log N ≤ N := by linarith [Real.log_le_sub_one_of_pos hN0]
  have hMa : M ^ (-α) ≤ (N:ℝ)^α := by
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hN0 _) hM (neg_nonpos.2 hα)).trans_eq ?_
    rw [← Real.rpow_mul hN0.le,show -(1:ℝ) * -α = α by ring]
  have hcoef : 1 / Real.log 2 * Real.log N + 2 ≤ (1 / Real.log 2 + 2) * N := by
    linarith [mul_le_mul_of_nonneg_left hlg' (by positivity : (0:ℝ) ≤ 1 / Real.log 2)]
  rw [show (max 1 0 : ℝ) = 1 by norm_num]
  refine ⟨by positivity,?_⟩
  have hW : 1 + (1 / Real.log 2 * Real.log N + 2) * M ^ (-α) ≤ (3 + 1 / Real.log 2) * (N:ℝ)^(1+α) := by
    refine (add_le_add (Real.one_le_rpow hN1 (by linarith : 0 ≤ 1 + α))
      (mul_le_mul hcoef hMa (by positivity) (by positivity))).trans_eq ?_
    rw [Real.rpow_add hN0,Real.rpow_one]; ring
  refine (mul_le_mul hW h hP (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.rpow_add hN0,show 1 + α + -(q + (1 + α)) = -q by ring]

theorem qrem_absorb {C D L X A b R Z W P B : ℝ}
    (hC : 0 ≤ C) (hX : 0 ≤ X) (hL : Real.sqrt X ≤ L) (hR : 0 < R) (hZ : 0 < Z)
    (hB : 0 ≤ B) (h : (A * b⁻¹ * R⁻¹)^2 * (W * P) ≤ B * Z^2) :
    C * D ^ 2 * X + C * D ^ 2 * (X * (W * (b⁻¹ ^ 2 * A ^ 2 * P)) / (R * Z) ^ 2) ≤
      C * (1+B) * (D * L)^2 := by
  have hXL : X ≤ L^2 := (Real.sq_sqrt hX).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hL 2)
  have h' := (div_le_div_of_nonneg_right h (sq_nonneg Z)).trans_eq (mul_div_cancel_right₀ B (by positivity))
  calc _ = C * D^2 * X * (1 + ((A * b⁻¹ * R⁻¹)^2 * (W * P)) / Z^2) := by
             field_simp
             <;> ring
       _ ≤ C * D^2 * X * (1+B) := mul_le_mul_of_nonneg_left (add_le_add le_rfl h') (by positivity)
       _ ≤ C * D^2 * L^2 * (1+B) := by gcongr
       _ = _ := by ring

theorem qasm_removal (hd : 2 ≤ d) (hd35 : 3 ≤ d ∧ d ≤ 5) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (hψ : IsScoreCutoff ψ) :
    ∃ τ₀ > 0, ∀ r₀ > 0, (∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) →
    ∀ e κ : ℝ, 0 < κ → 1 + s ≤ alpha d e → 0 < e → e < 1 / 2 →
    ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ c : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ H M : ℝ, ShiftRegime d e κ 1 r₀ δ N H M →
    ∀ t ∈ Icc (0 : ℝ) T, ∀ keep : Finset (Fin N), ∀ ζ ∈ Icc (0 : ℝ) 1,
    ∀ r ∈ Ioc (0 : ℝ) (1/2), (N : ℝ) ^ (-c) ≤ r → ∀ b > 0, r ^ beta e ≤ b → ∀ h ∈ Ioc (0 : ℝ) τ₀,
    ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
    ∀ P : ℝ → Phase d → Pos d →L[ℝ] Pos d, StronglyMeasurable (Function.uncurry P) →
    (∀ u z, ‖P u z‖ ≤ 1) → ∀ Achoice scoreAt orient : Bool,

    ∀ col : Fin N → Fin 3,
      let I₂ := keep.filter (fun k => col k = 2)
      let Pr := (keep.filter (fun i => col i = 0)) ×ˢ (keep.filter (fun j => col j = 1))
      let g := fun S => qPair K χ ψ r₀ M δ H (alpha d e) r b h (max (t-h) 0) t ζ f a₀ Zf S ξ P
        Achoice scoreAt orient I₂
      let Λ := 1 / (N * r ^ (((d : ℝ) - 1) / 2) * Real.sqrt h) + 1 / Real.sqrt N + Real.sqrt (h * H / (N * r))
      let Dp := Acal d e N r * h ^ 2 * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) / r
      qasmRemoval (densAtN f t N) Pr g keep ≤ C * (Dp * Λ)^2 := by
  obtain ⟨τ₀,hτ₀,hraw⟩ := qPair_removal_rate_zd hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hd35 ha₀ hT hψ
  refine ⟨τ₀,hτ₀,?_⟩
  intro r₀ hr₀ hdy e κ hκ hαs he he' δ hδ c
  obtain ⟨CA,hCA,C,hC,N₀,hRate⟩ := hraw r₀ hr₀ hdy e κ 1 hκ hαs he he' δ hδ.1 hδ.2
  obtain ⟨Cg,Ng,hgood⟩ := shift_good hd35 K s hs hK2 CK hKb hr w f₀ hw hf₀ T hT f Φ hsol Zf hZ
    r₀ hr₀ hdy e κ 1 hκ hαs δ hδ.1 hδ.2 (qasmPower d e c + (1 + alpha d e))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCg : 0 ≤ max Cg 0 := le_max_right _ _
  refine ⟨C * (1 + (qasmA CA)^2 * ((3 + 1 / Real.log 2) * max Cg 0)),by positivity,max N₀ Ng,?_⟩
  intro N hN H M hreg t ht keep ζ hζ r hrr hrl b hb hbl h hh ξ hξ hξ1 P hP hP1 Achoice scoreAt orient col I₂ Pr g Λ Dp
  obtain ⟨hN2,hM,hH,-⟩ := regime_basic hκ hreg
  have hN0 : (0:ℝ) < N := by linarith
  have hrpos := hrr.1
  have hhpos := hh.1
  let u₀ := max (t - h) 0
  have hu₀t : u₀ ≤ t := max_le (sub_le_self t hh.1.le) ht.1
  have htu₀ : t - u₀ ≤ h := by unfold u₀; linarith [le_max_left (t-h) 0]
  have hτ : max (t-τ₀) 0 ≤ u₀ := max_le_max (sub_le_sub_left hh.2 _) le_rfl
  have hPr (p : Fin N × Fin N) (hp : p ∈ Pr) : p.1 ≠ p.2 ∧ p.1 ∈ keep ∧ p.2 ∈ keep := by
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hp
    obtain ⟨h1,h10⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2,h21⟩ := Finset.mem_filter.mp h2
    refine ⟨fun h => ?_,h1,h2⟩
    rw [h,h21] at h10
    contradiction
  have hI (p : Fin N × Fin N) (hp : p ∈ Pr) : p.1 ∉ I₂ ∧ p.2 ∉ I₂ := by
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hp
    refine ⟨fun h => ?_,fun h => ?_⟩
    · exact (by decide : (0 : Fin 3) ≠ 2)
        ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h).2)
    · exact (by decide : (1 : Fin 3) ≠ 2)
        ((Finset.mem_filter.mp h2).2.symm.trans (Finset.mem_filter.mp h).2)

  have hR := hRate N ((le_max_left _ _).trans hN) H M hreg t ht b hb keep keep (by simp) ∅
    (by simp) 0 Pr hPr ζ hζ scoreAt r hrr.1 hrr.2 h hh.1 ξ hξ hξ1 P hP hP1 orient I₂ Achoice
    (by simp) hI u₀ hτ hu₀t htu₀
  have hzd : ∀ Y : Config d N, zdMap ∅ (0 : Config d N) Y = Y := by
    intro Y
    funext k
    exact zdMap_of_notMem (by simp) _ _
  simp only [hzd] at hR
  have hPg : (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y}).toReal ≤
      max Cg 0 * (N:ℝ)^(-(qasmPower d e c + (1 + alpha d e))) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((hgood N ((le_max_right _ _).trans hN) H M hreg t ht keep).trans ?_)
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN0.le _))
  have hα : 0 ≤ alpha d e := by linarith
  obtain ⟨hW0,hW⟩ := qrem_bad_weight hN2 hreg.2.2.2.2.2.1 hα ENNReal.toReal_nonneg hCg hPg
  have hbad := qasm_bad he hα hκ hreg hrr.1 hrl hbl hCA.le hW0 hW (by positivity)
  refine hR.trans (qrem_absorb hC (by positivity) ?_ (by positivity) (by positivity) (by positivity) hbad)
  exact le_add_of_nonneg_left (by positivity)

#print axioms qasm_removal

end KineticRiesz.Impl.LaneC.PropGradientAux
end
