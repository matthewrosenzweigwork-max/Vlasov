module
public import KineticRiesz.Pro.MainCCanonTailKr
public import KineticRiesz.Impl.LaneC.PropGradientPairs
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz.Exponents KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Impl.LaneC.ShiftsAux
open Metric KineticRiesz.Impl.LaneC.PropGradientAux
variable {R l e c₀ C : ℝ} {Cp : ℝ → ℝ}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

theorem tail_speed_cost (hd3 : 3 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hα : 1+s ≤ alpha d e) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r ∈ Ioc (0:ℝ) (1/2), ∀ t ∈ Icc (0:ℝ) T,
      ∀ b ∈ Ioc (0:ℝ) 1, ∀ l > (0:ℝ), l ^ (2/3:ℝ) ≤ b →
      let G := fun c => pairG K χ ψ r b l c (f t) (aAt a₀ Zf t)
      ∫⁻ p : Phase d × Phase d, ‖p.1.2-p.2.2‖ₑ ^ (-1:ℝ) * ‖G false p.1 p.2 - G true p.1 p.2‖ₑ ^ (2:ℝ)
        ∂(densMeas (f t)).prod (densMeas (f t)) ≤
        ENNReal.ofReal (D * r^(rho d e-alpha d e) * l) := by
  have hd : 2 ≤ d := by omega
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd3
  obtain ⟨A,hA,hK⟩ := kr_avg_speed hd3 hK2 hs hKb hw hsol hχ hα
  obtain ⟨D,hD⟩ := scorebounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
  obtain ⟨J,hJ⟩ := scorebounds_moment hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ (d+1) (by positivity)
  let V := max CK 0 * 2^(1+s)
  let W := max D 0
  have hV : 0 ≤ V := by unfold V; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  refine ⟨max J 0 * (W^2*V*A),by positivity,?_⟩
  intro r hR t ht b hb l hl hlb G
  have hrp := hR.1
  have hbp := hb.1
  have hr1 := hR.2.trans (show (1:ℝ)/2 ≤ 1 by norm_num)
  have hμ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hs' := (hD b hb t ht).2.1
  have hg (c : Bool) : Measurable (Function.uncurry (G c)) := by
    obtain ⟨B,L,h⟩ := pairG_bound_lip hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
      hR.1 hb.1 hR.2 hb.2 hl c
    exact (h t ht).2.continuous.measurable
  have hm : Measurable (fun p : Phase d × Phase d =>
      ‖p.1.2-p.2.2‖ₑ ^ (-1:ℝ) * ‖G false p.1 p.2-G true p.1 p.2‖ₑ ^ (2:ℝ)) :=
    ((measurable_fst.snd.sub measurable_snd.snd).enorm.pow_const _).mul
      (((hg false).sub (hg true)).enorm.pow_const _)
  have hmom : ∫⁻ z, ENNReal.ofReal (regSigma b (aAt a₀ Zf t) z ^ ((d:ℝ)+1)) ∂densMeas (f t) ≤
      ENNReal.ofReal (max J 0 * b ^ (-((d:ℝ)-3/2))) := by
    refine (hJ b hb t ht).trans ?_
    rw [max_eq_left (show 0 ≤ (d:ℝ)+1-5/2 by linarith),show (d:ℝ)+1-5/2 = d-3/2 by ring]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rw [lintegral_prod _ hm.aemeasurable]
  calc
    _ ≤ ENNReal.ofReal (max J 0 * b ^ (-((d:ℝ)-3/2))) *
        ENNReal.ofReal (W^2*V*A*r^(rho d e-alpha d e)*l^(d-1)) := by
      refine le_trans ?_ (mul_le_mul_left hmom _)
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun z => ?_
      let σ := regSigma b (aAt a₀ Zf t) z
      have hσ : 0 < σ := inv_pos.mpr (add_pos_of_nonneg_of_pos (ha₀.2.1 _).1 hbp)
      have hs'' : ‖regScore ψ b (aAt a₀ Zf t) (f t) z‖ ≤ W*σ :=
        (hs' z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hσ.le)
      have hk (y : Pos d) : ‖Kr K χ r y‖ₑ ≤ ENNReal.ofReal (V*r^(-alpha d e)) := by
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ((Kr_norm_le_const hd hs hKb hχ hrp hR.2 y).trans ?_)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          (Real.rpow_le_rpow_of_exponent_ge hrp hr1 (neg_le_neg hα)) (by positivity) hV
      let E := ENNReal.ofReal (W*σ)^2 * ENNReal.ofReal (V*r^(-alpha d e))
      have hE : E ≠ ⊤ := by unfold E; finiteness
      refine le_trans ?_ ((mul_le_mul_right (hK r hR t ht z.1 z.2 (l*σ) (mul_pos hl hσ)) E).trans ?_)
      · rw [← lintegral_const_mul' _ _ hE]
        refine lintegral_mono fun y => ?_
        have hpt : ‖G false z y - G true z y‖ₑ ≤ ENNReal.ofReal (W*σ) *
            (‖Kr K χ r (z.1-y.1)‖ₑ * ENNReal.ofReal (χ ((l*σ)⁻¹ • (z.2-y.2)))) :=
          (speed_point (a:=aAt a₀ Zf t) (g:=f t) hχ K ψ r b l true z y).trans
            (mul_le_mul_left (ENNReal.ofReal_le_ofReal hs'') _)
        rw [ENNReal.rpow_two]
        refine (mul_le_mul_right (pow_le_pow_left₀ zero_le hpt 2) _).trans ?_
        rw [mul_pow,mul_pow,sq ‖Kr K χ r (z.1-y.1)‖ₑ]
        refine le_trans (mul_le_mul_right (mul_le_mul_right
          (mul_le_mul_left (mul_le_mul_left (hk _) _) _) _) _) ?_
        exact le_of_eq (by unfold E; ring)
      · change _ ≤ ENNReal.ofReal (σ^((d:ℝ)+1))*_
        unfold E
        rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
          Real.rpow_add hσ,Real.rpow_natCast,Real.rpow_one,Real.rpow_sub hrp,
          Real.rpow_neg hrp.le,mul_pow l]
        have he : σ^d = σ^(d-1) * σ := by
          conv_lhs => rw [show d = d-1+1 by omega,pow_succ]
        rw [he]
        exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    _ ≤ _ := by
      have hl1 : l ≤ 1 := by
        by_contra! h
        exact (not_lt_of_ge (hlb.trans hb.2)) (Real.one_lt_rpow h (by norm_num))
      have he : l^(d-1)*b^(-((d:ℝ)-3/2)) ≤ l := by
        refine (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hl _) hlb (by linarith :
            -((d:ℝ)-3/2) ≤ 0)) (by positivity : 0 ≤ l^(d-1))).trans ?_
        rw [← Real.rpow_mul hl.le,← Real.rpow_natCast,Nat.cast_sub (by omega : 1 ≤ d),
          Nat.cast_one,← Real.rpow_add hl]
        conv_rhs => rw [← Real.rpow_one l]
        exact Real.rpow_le_rpow_of_exponent_ge hl hl1 (by linarith)
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he
        (by positivity : 0 ≤ max J 0 * (W^2*V*A) * r^(rho d e-alpha d e)))
      ring

#print axioms tail_speed_cost
end KineticRiesz.Pro.MainC
