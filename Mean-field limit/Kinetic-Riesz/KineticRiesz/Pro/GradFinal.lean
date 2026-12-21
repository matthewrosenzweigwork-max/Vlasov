module

public import KineticRiesz.Pro.GradFinalQ

/-!
# Reduction of the gradient proposition to the fixed-time estimate

The implication below isolates the remaining analytic estimate, in its
own namespace. The consequent preserves the common constants for both
ranges and the exact order of all parameters in the frozen proposition.
See lines 2478–2503.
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


open Classical in
theorem gradient_of_qfixed (hd : 2 ≤ d) (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (a₀ : Phase d → ℝ) (Ca : ℝ)
    (ha₀ : (∃ L : ℝ≥0, LipschitzWith L a₀) ∧ (∀ z, a₀ z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z, 0 < a₀ z ↔ 0 < f₀ z) ∧ (∀ z, 0 < f₀ z → f₀ z ≤ Ca * w z * a₀ z ^ 2) ∧
      (∀ᵐ z, 0 < f₀ z →
        a₀ z * ‖fderiv ℝ f₀ z‖ + a₀ z ^ 2 * ‖fderiv ℝ (fderiv ℝ f₀) z‖ ≤ Ca * f₀ z) ∧
      IntegrableOn (fun z => f₀ z * a₀ z ^ (-(5 / 2 : ℝ))) {z | 0 < f₀ z})
    (T : ℝ≥0) (_hT0 : 0 < (T : ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ) (ψ : ℝ → ℝ) (hψ : IsScoreCutoff ψ)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    QFixed s K χ ψ f a₀ Zf →
    ∃ θ₁ > 0, ∀ e₂ xs : ℝ,
      (d = 2 → s ≤ e₂ ∧ 5 - Real.sqrt 22 - θ₁ < e₂ ∧ e₂ < 5 - Real.sqrt 22) →
      (5 ≤ d → 0 < xs ∧ xs < θ₁ ∧ s ≤ ((d : ℝ) - 1) / 2 - xs) →
    ∃ ε₁ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₁, ∀ e a c₀ c₁ c₂ : ℝ, IsTableRow d e₂ xs ε e a c₀ c₁ c₂ →
    ∃ κ₁ > 0, ∀ κ ∈ Ioo (0 : ℝ) κ₁,
    ∃ δ₁ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₁,
    ∃ h0bar > 0, ∀ h₀ ∈ Ioc (0 : ℝ) h0bar,
    ∃ rbar > 0, ∀ n₀ : ℕ, (2 : ℝ) ^ (-(n₀ : ℝ)) ≤ rbar →
    ∃ N₀ : ℕ, ∃ C : ℝ, ∃ γ > (0 : ℝ),
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ n : ℕ, n₀ ≤ n →
      (N : ℝ) ^ (-c₂) ≤ (2 : ℝ) ^ (-(n : ℝ)) → (2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₀) →
      ∀ q m₀ : ℝ,
        IsParamsRow d xs c₀ c₁ (-Real.log ((2 : ℝ) ^ (-(n : ℝ))) / Real.log N) q m₀ →
      ∀ t ∈ Icc (0 : ℝ) T,
      ∀ del : Finset (Fin N), del.card ≤ 2 →
      ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
        let r : ℝ := (2 : ℝ) ^ (-(n : ℝ))
        let r₀ : ℝ := (2 : ℝ) ^ (-(n₀ : ℝ))
        let h : ℝ := h₀ * r ^ a
        let b : ℝ := bb d e κ N r
        let H : ℝ := if (N : ℝ) ^ (-c₁) ≤ r then (N : ℝ) ^ (-q) else h
        let M : ℝ := (N : ℝ) ^ (-m₀)
        let α : ℝ := alpha d e
        let u₀ : ℝ := max (t - h) 0
        let keep : Finset (Fin N) := Finset.univ \ del
        let Λ : ℝ := 1 / (N * r ^ (((d : ℝ) - 1) / 2) * Real.sqrt h) + 1 / Real.sqrt N +
          Real.sqrt (h * H / (N * r))
        let Zp : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)
        let Bp : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (3 / 2 : ℝ) * M ^ (-(1 - xStar e))
        let Dp : ℝ := Acal d e N r * h ^ 2 * Zp / r
        ((N : ℝ) ^ (-c₁) ≤ r →
          ∀ P : ℝ → Phase d → Pos d →L[ℝ] Pos d, StronglyMeasurable (Function.uncurry P) →
            (∀ u z, ‖P u z‖ ≤ 1) → ∀ Achoice scoreAt orient : Bool, ∀ ζ ∈ Icc (0 : ℝ) 1,
            eLpNorm (Qgrad K χ ψ r₀ M δ H α r b h u₀ t ζ f a₀ Zf keep ξ P Achoice scoreAt orient) 2
                (densAtN f t N) ≤ ENNReal.ofReal (C * Dp * (Λ + Bp + r * H ^ e)) ∧
              C * Dp * (Λ + Bp + r * H ^ e) ≤ C * (N : ℝ) ^ (-γ)) ∧
        (r < (N : ℝ) ^ (-c₁) → ∀ retain : Bool, ∀ Zfix : Config d N,
            eLpNorm (fun Z => Tfine K χ ψ r₀ M δ H α r b h u₀ t f a₀ Zf keep
                (if retain then Finset.univ else keep) ξ (fun k => if k ∈ del then Zfix k else Z k)) 2
                (densAtN f t N) ≤
              ENNReal.ofReal (C * Acal d e N r * (Λ + h ^ 2 + b ^ (3 / 2 : ℝ))) ∧
            C * Acal d e N r * (Λ + h ^ 2 + b ^ (3 / 2 : ℝ)) ≤ C * (N : ℝ) ^ (-γ)) := by
  intro hfix
  obtain ⟨τ₀,hτ₀,hQ⟩ := qasm_of_fixed hd hd35 hs0 hKreg hK hrange hχ hw hf₀ ha₀ hT hf hZ hψ hfix
  refine ⟨1/1000,by norm_num,?_⟩
  intro e₂ xs _ hxs
  have hx : 5 ≤ d → 0 < xs ∧ xs < 1 / 4 ∧ s ≤ ((d : ℝ) - 1) / 2 - xs :=
    fun h => ⟨(hxs h).1,(hxs h).2.1.trans (by norm_num),(hxs h).2.2⟩
  have hx5 : d = 5 → 0 < xs ∧ xs < 1/1000 := fun h =>
    ⟨(hxs h.ge).1,(hxs h.ge).2.1⟩
  refine ⟨1,one_pos,?_⟩
  intro ε _ e a c₀ c₁ c₂ hrow
  obtain ⟨κ₁,hκ₁,hTκ⟩ := prop_gradient_T hd hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀
    a₀ Ca ha₀ T hT χ hχ ψ hψ f Φ hf Zf hZ hx hrow
  obtain ⟨he,he',hαs,κS,hκS,δQ,hδQ,hδ1,hreg⟩ := qasm_regime hd35 hrange hx hrow hτ₀
  obtain ⟨γQ,hγQ,Ng,hg⟩ := qasm_rate hd35 hx5 hrow
  refine ⟨κ₁,hκ₁,?_⟩
  intro κ hκ
  obtain ⟨δT,hδT,hTδ⟩ := hTκ κ hκ
  refine ⟨min δT δQ,lt_min hδT hδQ,?_⟩
  intro δ hδ
  obtain ⟨hδt,hδq⟩ := lt_min_iff.mp hδ.2
  obtain ⟨hT₀,hhT₀,hTh⟩ := hTδ δ ⟨hδ.1,hδt⟩
  refine ⟨min hT₀ (min 1 τ₀),lt_min hhT₀ (lt_min one_pos hτ₀),?_⟩
  intro h₀ hh₀
  obtain ⟨hht,hhq⟩ := le_min_iff.mp hh₀.2
  obtain ⟨rT,hrT,hTr⟩ := hTh h₀ ⟨hh₀.1,hht⟩
  refine ⟨min rT (1/2),lt_min hrT (by norm_num),?_⟩
  intro n₀ hn₀
  obtain ⟨hnt,hnq⟩ := le_min_iff.mp hn₀
  have hr₀ : (0:ℝ) < (2:ℝ)^(-(n₀:ℝ)) := by positivity
  have hd₀ : ∃ n : ℕ, (2:ℝ)^(-(n₀:ℝ)) = (2:ℝ)^(-(n:ℝ)) := ⟨n₀,rfl⟩
  obtain ⟨NT,CT,hCT,γT,hγT,hTN⟩ := hTr n₀ hnt
  obtain ⟨NR,hR⟩ := hreg δ ⟨hδ.1,hδq⟩ h₀ ⟨hh₀.1,hhq⟩ _ hr₀
  obtain ⟨CQ,hCQ,NQ,hQN⟩ := hQ _ hr₀ hd₀ e κS hκS hαs he he' δ ⟨hδ.1,hδq.trans_le hδ1⟩ c₂
  let C := max CT CQ
  have hC : 0 ≤ C := hCT.trans (le_max_left _ _)
  refine ⟨max NT (max NR (max NQ Ng)), C, min γT γQ, lt_min hγT hγQ, ?_⟩
  intro N hN hN2 n hn hrl hru q m₀ hp t ht del hdel ξ hξ hξ1
  simp only [max_le_iff] at hN
  intro r r₀ h b H M α u₀ keep Λ Zp Bp Dp
  constructor
  · intro hr P hP hP1 Achoice scoreAt orient ζ hζ
    have hH : H = (N : ℝ)^(-q) := ite_eq_left hr
    obtain ⟨hreg',_,_,hh,hτ,_⟩ := hR N hN.2.1 r hr hru q m₀ hp
    have hreg'' : ShiftRegime d e κS 1 r₀ δ N H M := hH.symm ▸ hreg'
    have hrr : 0 < r := by unfold r; positivity
    have hr₀' : r ≤ r₀ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      exact_mod_cast neg_le_neg (Nat.cast_le.2 hn))
    have hb : r ^ beta e ≤ b := le_max_left _ _
    have hbp : 0 < b := (Real.rpow_pos_of_pos hrr _).trans_le hb
    refine ⟨hQN C (le_max_right _ _) N hN.2.2.1 H M hreg'' t ht keep ζ hζ r
      ⟨hrr,hr₀'.trans hnq⟩ hrl b hbp hb h ⟨hh,hτ⟩ ξ hξ hξ1 P hP hP1 Achoice scoreAt orient,?_⟩
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    unfold Dp Λ Bp Zp
    rw [hH]
    exact hg _ ⟨lt_min hγT hγQ,min_le_right _ _⟩ h₀ ⟨hh₀.1,hhq.trans (min_le_left _ _)⟩
      N hN.2.2.2 hN2 r hr q m₀ hp
  · exact hTN C (le_max_left _ _) _ ⟨lt_min hγT hγQ,min_le_left _ _⟩ N hN.1 hN2 n hn hrl hru
      q m₀ hp t ht del hdel ξ hξ hξ1

#print axioms gradient_of_qfixed
end KineticRiesz.Impl.LaneC.PropGradientAux
end
