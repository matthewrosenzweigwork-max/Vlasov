module

public import KineticRiesz.Pro.GradFinalJoin
public import KineticRiesz.Pro.GradOuter
public import KineticRiesz.Pro.GradSix

/-!
# Q estimate at the shift scales, from the fixed-time estimate

The common time window is chosen before the dyadic scale r₀. The constant
may be enlarged to accommodate the T estimate at the same exponent.
Lines 2478–2503, 2519–2550 and 2728–2744.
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


theorem qasm_of_fixed (hd : 2 ≤ d) (hd35 : 3 ≤ d ∧ d ≤ 5) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (hψ : IsScoreCutoff ψ)
    (hfix : QFixed s K χ ψ f a₀ Zf) :
    ∃ τ₀ > 0, ∀ r₀ > 0, (∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) →
    ∀ e κ : ℝ, 0 < κ → 1 + s ≤ alpha d e → 0 < e → e < 1 / 2 →
    ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ c : ℝ, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ N₀ : ℕ,
    ∀ C : ℝ, C₀ ≤ C → ∀ N : ℕ, N₀ ≤ N →
    ∀ H M : ℝ, ShiftRegime d e κ 1 r₀ δ N H M →
    ∀ t ∈ Icc (0 : ℝ) T, ∀ keep : Finset (Fin N), ∀ ζ ∈ Icc (0 : ℝ) 1,
    ∀ r ∈ Ioc (0 : ℝ) (1/2), (N : ℝ) ^ (-c) ≤ r → ∀ b > 0, r ^ beta e ≤ b → ∀ h ∈ Ioc (0 : ℝ) τ₀,
    ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
    ∀ P : ℝ → Phase d → Pos d →L[ℝ] Pos d, StronglyMeasurable (Function.uncurry P) →
    (∀ u z, ‖P u z‖ ≤ 1) → ∀ Achoice scoreAt orient : Bool,
      let Λ := 1 / (N * r ^ (((d : ℝ) - 1) / 2) * Real.sqrt h) + 1 / Real.sqrt N + Real.sqrt (h * H / (N * r))
      let Bp := (N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (3 / 2 : ℝ) * M ^ (-(1 - xStar e))
      let Dp := Acal d e N r * h ^ 2 * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) / r
      eLpNorm (Qgrad K χ ψ r₀ M δ H (alpha d e) r b h (max (t-h) 0) t ζ f a₀ Zf keep ξ P
        Achoice scoreAt orient) 2 (densAtN f t N) ≤ ENNReal.ofReal (C * Dp * (Λ + Bp + r * H ^ e)) := by
  obtain ⟨τI,hτI,hQ⟩ := qasm_color hd hd35 hs hK2 hKb hr hχ hw hf₀ ha₀ hT hsol hZ hψ
  obtain ⟨τR,hτR,hR⟩ := qasm_removal hd hd35 hs hK2 hKb hr hχ hw hf₀ ha₀ hT hsol hZ hψ
  obtain ⟨τM,hτM,hMe⟩ := qasm_mean_le_of_fixed hd hs hK2 hKb hr hχ hw hf₀ hsol hZ ha₀ hT hψ hfix
  refine ⟨min τI (min τR τM),lt_min hτI (lt_min hτR hτM),?_⟩
  intro r₀ hr₀ hdy e κ hκ hαs he he' δ hδ c
  obtain ⟨CA,hCA,CQ,hCQ,NQ,hQN⟩ := hQ r₀ hr₀ hdy e κ hκ hαs he he' δ hδ
  obtain ⟨R,hR,NR,hRN⟩ := hR r₀ hr₀ hdy e κ hκ hαs he he' δ hδ c
  obtain ⟨W,hW,Km,Kq,_,_,NM,hMN⟩ := hMe r₀ hr₀ hdy e κ 1 hκ hαs he he' δ hδ.1 hδ.2
  obtain ⟨Cp,Np,hgood⟩ := shift_good hd35 K s hs hK2 CK hKb hr w f₀ hw hf₀ T hT f Φ hsol Zf hZ
    r₀ hr₀ hdy e κ 1 hκ hαs δ hδ.1 hδ.2 (qasmPower d e c + 1)
  let I := CQ * (1 + qasmA CA^2 * max Cp 0)
  let U := 4 * Km^2
  let V := 4 * Kq^2 * qasmA W^2 * max Cp 0
  have hI : 0 ≤ I := by unfold I; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  refine ⟨27 * Real.sqrt (I + U + V + R),by positivity,max (max NQ NR) (max NM Np),?_⟩
  intro C hC N hN H M hreg t ht keep ζ hζ r hrr hrl b hbp hb h hh ξ hξ hξ1 P hP hP1 Achoice
    scoreAt orient Λ Bp Dp
  simp only [max_le_iff] at hN
  simp only [mem_Ioc,le_min_iff] at hh
  obtain ⟨hh,hτi,hτr,hτm⟩ := hh
  obtain ⟨hN2,hM,hH,-⟩ := regime_basic hκ hreg
  have hN0 : (0:ℝ) < N := by linarith
  have hrr0 := hrr.1
  have hPb : (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y}).toReal ≤
      max Cp 0 * (N:ℝ)^(-(qasmPower d e c + 1)) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((hgood N hN.2.2 H M hreg t ht keep).trans ?_)
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN0.le _))
  have hPb' := hPb.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ N)
      (by linarith : -(qasmPower d e c + 1) ≤ -qasmPower d e c)) (le_max_right _ _))
  have hb' := qasm_bad he (by linarith : 0 ≤ alpha d e) hκ hreg hrr0 hrl hb hCA.le
    ENNReal.toReal_nonneg hPb' (le_max_right _ _)
  have hab := qasm_absorb (by omega) hN0 hrr0 hh hCQ (le_max_right _ _) hb'
  have hQI := (hQN N hN.1.1 H M hreg t ht b hbp keep ζ hζ r hrr h
    ⟨hh,hτi⟩ ξ hξ hξ1 P hP hP1 Achoice scoreAt orient).mono hab
  have hΛ : 0 ≤ Λ := by unfold Λ; positivity
  have hD : 0 ≤ Dp := by unfold Dp Acal; positivity
  have hJ : 0 ≤ Bp + r * H ^ e := by unfold Bp; positivity
  have hn : 1 / (N : ℝ) ≤ Λ^2 := by
    obtain ⟨_,h2,-⟩ := tasm_lam_sq (by omega : 1 ≤ d) hN0 hrr0 hh
    rw [← h2]
    apply pow_le_pow_left₀ (by positivity) _ 2
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hrem := hRN N hN.1.2 H M hreg t ht keep ζ hζ r hrr hrl b hbp hb h ⟨hh,hτr⟩
    ξ hξ hξ1 P hP hP1 Achoice scoreAt orient
  rw [add_assoc Λ]
  refine QasmEstimate.finish hI hR hU hV hΛ hJ hD hn hC hQI hrem ?_
  intro I₂ p q hp hp₁ hp₂ hpq hIp hIq
  have hm := hMN N hN.2.1 H M hreg t ht b hbp keep I₂ p q hp hp₁ hp₂ hpq hIp hIq ζ hζ r hrr h hh
    ξ hξ hξ1 P hP hP1 Achoice scoreAt orient (max (t-h) 0)
    (max_le_max (sub_le_sub_left hτm _) le_rfl) (max_le (sub_le_self t hh.le) ht.1)
    (by linarith [le_max_left (t-h) 0])
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (N:ℝ)^4)).trans ?_
  exact qasm_mean_absorb he hs hαs hκ hreg hrr0 (hrr.2.trans (by norm_num)) hrl hb hW.le
    ENNReal.toReal_nonneg hPb (le_max_right _ _) h Km Kq (Bp + r * H ^ e)

#print axioms qasm_of_fixed
end KineticRiesz.Impl.LaneC.PropGradientAux
end
