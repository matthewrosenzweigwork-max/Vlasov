module

public import KineticRiesz.Pro.GradSixPoint

/-! # G6-Q. Pointwise bound with two velocity hits and a joining edge.

Following PropGradientRemoveF, square each score together with the norm of
its own field. The integration window of the joining edge begins at
max (t − H) 0, independently of the starting time of the other two hits.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.LemFieldderAux
open scoped ENNReal NNReal

variable {d : ℕ}

section Regular

variable (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G6-Q (pointwise majorant of the removal term).** The constants are independent of `M`. -/
theorem q_rem_pointwise {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) {e : ℝ}
    (hαs : 1 + s ≤ alpha d e) :
    ∃ Cσ₁ CL Cσ₂ A₂ Cq B A : ℝ, 0 ≤ Cσ₁ ∧ 0 ≤ CL ∧ 0 ≤ Cσ₂ ∧ 0 ≤ A₂ ∧ 0 ≤ Cq ∧ 0 ≤ B ∧ 0 ≤ A ∧
      ∀ (M : ℝ), 0 < M → ∀ (κ K₀ δ H : ℝ) (N : ℕ), ShiftRegime d e κ K₀ r₀ δ (N : ℝ) H M →
      ∀ n : ℕ, (∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M) →
      ∀ (r b h u₀ t ζ : ℝ) (src src2 I₂ : Finset (Fin N)) (ξ : ℝ → ℝ)
        (P : ℝ → Phase d → Pos d →L[ℝ] Pos d) (Achoice scoreAt orient : Bool)
        (Z : Config d N) (i j k l : Fin N),
      ζ ∈ Icc (0 : ℝ) 1 → StronglyMeasurable (Function.uncurry P) → (∀ u z, ‖P u z‖ ≤ 1) →
      i ≠ j → 0 < r → r ≤ 1 / 2 → 0 < b → 0 < h → Measurable ξ → (∀ u, |ξ u| ≤ 1) →
      t ∈ Icc (0 : ℝ) T → 0 ≤ u₀ → u₀ ≤ t →
      ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ Z i j -
          qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf (src \ {k, l}) ξ P Achoice scoreAt orient I₂ Z i j| *
        ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src2 ξ P Achoice scoreAt orient I₂ Z k l| ≤
      ENNReal.ofReal ((h / ((N : ℝ) - 1) * (Cσ₁ * (CL * r ^ (-(3 + s))))) *
          (h / ((N : ℝ) - 1) * (Cσ₂ * (A₂ * r ^ (-(1 + s + 1)))))) *
        ENNReal.ofReal (Cq * (t - u₀) * ((N : ℝ) - 1)⁻¹) *
        ∫⁻ u in Ioc u₀ t, ∫⁻ u' in Ioc u₀ t, ∫⁻ v in Ioc (max (t - H) 0) t,
          ((ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Z (if scoreAt then i else j)) ^ 2) *
            ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z i j t Achoice‖ₑ ^ 2) +
              (ENNReal.ofReal (KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) (Z (if scoreAt then k else l)) ^ 2) *
            ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z k l t Achoice‖ₑ ^ 2)) *
            (((closedBall (0 : Pos d) (2 * r)).indicator 1
                  (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Z i j t u) +
                (closedBall (0 : Pos d) (2 * r)).indicator 1
                  (hitDiff K χ r₀ M δ H (alpha d e) f Zf (src \ {k, l}) (Sum.inr (Sum.inl ζ)) Z i j t u)) *
              (closedBall (0 : Pos d) (2 * r)).indicator 1
                (hitDiff K χ r₀ M δ H (alpha d e) f Zf src2 (Sum.inr (Sum.inl ζ)) Z k l t u') *
              ∑ a ∈ ({i, j} : Finset (Fin N)), ∑ m ∈ ({k, l} : Finset (Fin N)),
                (ENNReal.ofReal B +
                  ∑ mm ∈ (Finset.range n).filter
                      (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀),
                    ENNReal.ofReal (A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e))) *
                      (closedBall (0 : Pos d) (2 * (2 : ℝ) ^ (-(mm : ℝ)))).indicator 1
                        (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) Z a m t v))) := by
  obtain ⟨Cσ₁, hCσ₁, CL, hCL, Cσ₂, hCσ₂, A₂, hA₂, hmul⟩ :=
    qPair_sub_mul_le_hit hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ ha₀ hT hψ
  obtain ⟨Cq, hCq, B, A, hB, hA, hsub⟩ := hitDiff_vel_sub_le hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hαs
  refine ⟨Cσ₁, CL, Cσ₂, A₂, Cq, B, A, hCσ₁, hCL, hCσ₂, hA₂, hCq, hB, hA, fun M hM κ K₀ δ H N hR n hn r b h u₀ t ζ src src2 I₂ ξ P
    Achoice scoreAt orient Z i j k l hζ hPm hP1 hij hrp hr1 hb hh hξm hξ ht hu₀ hu₀t => ?_⟩
  have hN1 : 1 < (N : ℝ) := by have := hR.1; linarith
  have h1 := hmul M hM δ H (alpha d e) r b h u₀ t ζ N src (src \ {k, l}) src2 I₂ ξ P
    Achoice scoreAt orient Z i j k l hrp hr1 hb (shiftRegime_H_pos hR) hh.le hN1 hξm hξ hPm hP1 ht hu₀ hu₀t
  set W : Set ℝ := Ioc u₀ t with hWd
  set σ : Phase d → ℝ := fun z => KineticRiesz.Impl.LaneB.Vacuum.regSigma b (aAt a₀ Zf t) z with hσd
  have ha01 : ∀ z, aAt a₀ Zf t z ∈ Icc (0 : ℝ) 1 := fun z => ha₀.2.1 _
  have hσ0 : ∀ z, 0 ≤ σ z := fun z => by
    simp only [hσd, KineticRiesz.Impl.LaneB.Vacuum.regSigma]
    exact inv_nonneg.2 (by linarith [(ha01 z).1])
  set Ip : ℝ → ℝ≥0∞ := fun u => (closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Z i j t u) with hIp
  set Ip' : ℝ → ℝ≥0∞ := fun u => (closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf (src \ {k, l}) (Sum.inr (Sum.inl ζ)) Z i j t u) with hIp'
  set Iq : ℝ → ℝ≥0∞ := fun u => (closedBall (0 : Pos d) (2 * r)).indicator 1
    (hitDiff K χ r₀ M δ H (alpha d e) f Zf src2 (Sum.inr (Sum.inl ζ)) Z k l t u) with hIq
  set ZZ : ℝ → ℝ≥0∞ := fun v => ∑ a ∈ ({i, j} : Finset (Fin N)), ∑ m ∈ ({k, l} : Finset (Fin N)),
    (ENNReal.ofReal B +
      ∑ mm ∈ (Finset.range n).filter
          (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀),
        ENNReal.ofReal (A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e))) *
          (closedBall (0 : Pos d) (2 * (2 : ℝ) ^ (-(mm : ℝ)))).indicator 1
            (hitDiff K χ r₀ M δ H (alpha d e) f Zf (∅ : Finset (Fin N)) (Sum.inl ()) Z a m t v)) with hZZ
  set sw : ℝ≥0∞ := (ENNReal.ofReal (σ (Z (if scoreAt then i else j)) ^ 2) *
            ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z i j t Achoice‖ₑ ^ 2) + (ENNReal.ofReal (σ (Z (if scoreAt then k else l)) ^ 2) *
            ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z k l t Achoice‖ₑ ^ 2) with hsw
  set κt : ℝ≥0∞ := ENNReal.ofReal (Cq * (t - u₀) * ((N : ℝ) - 1)⁻¹) with hκt
  have hswt : sw ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top enorm_ne_top),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top enorm_ne_top)⟩
  have hind : ∀ (S : Set (Pos d)) (x : Pos d), S.indicator (1 : Pos d → ℝ≥0∞) x ≠ ⊤ := fun S x =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (indicator_one_le S x)
  have hPQt : ∀ u u', (Ip u + Ip' u) * Iq u' ≠ ⊤ := fun u u' =>
    ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨hind _ _, hind _ _⟩) (hind _ _)
  -- the removal difference is bounded pointwise in `u` by the scale decomposition
  have hX : ∀ u ∈ W, ENNReal.ofReal ‖hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Z i j t u -
      hitDiff K χ r₀ M δ H (alpha d e) f Zf (src \ {k, l}) (Sum.inr (Sum.inl ζ)) Z i j t u‖ ≤
      κt * ∫⁻ v in Ioc (max (t-H) 0) t, ZZ v := fun u hu =>
    hsub M hM κ K₀ δ H N hR n hn src {k, l} Z i j hij ζ t u₀ u hζ ht hu₀ hu.1.le hu.2
  -- step 1: the first two factors
  let wt : Fin N → Fin N → ℝ := fun a c => σ (Z (if scoreAt then a else c)) *
    ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z a c t Achoice‖
  have hσσ : ENNReal.ofReal (wt i j) * ENNReal.ofReal (wt k l) ≤ sw := by
    refine (ofReal_mul_le_sq_add_sq (show 0 ≤ wt i j from mul_nonneg (hσ0 _) (norm_nonneg _)) _).trans
      (le_of_eq ?_)
    simp only [wt, hsw, mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine h1.trans ?_
  set Dl : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal ‖hitDiff K χ r₀ M δ H (alpha d e) f Zf src (Sum.inr (Sum.inl ζ)) Z
      i j t u - hitDiff K χ r₀ M δ H (alpha d e) f Zf (src \ {k, l}) (Sum.inr (Sum.inl ζ)) Z i j t u‖ with hDl
  have hI12 : ∫⁻ u in W, ∫⁻ u' in W, Dl u * (Ip u + Ip' u) * Iq u' ≤
      ∫⁻ u in W, ∫⁻ u' in W, (κt * ∫⁻ v in Ioc (max (t-H) 0) t, ZZ v) * (Ip u + Ip' u) * Iq u' := by
    refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
    refine lintegral_mono fun u' => ?_
    exact mul_le_mul' (mul_le_mul' (hX u hu) le_rfl) le_rfl
  have hI : sw * ∫⁻ u in W, ∫⁻ u' in W, (κt * ∫⁻ v in Ioc (max (t-H) 0) t, ZZ v) * (Ip u + Ip' u) * Iq u' =
      κt * ∫⁻ u in W, ∫⁻ u' in W, ∫⁻ v in Ioc (max (t-H) 0) t, sw * ((Ip u + Ip' u) * Iq u' * ZZ v) := by
    have hκtt : κt ≠ ⊤ := ENNReal.ofReal_ne_top
    calc sw * ∫⁻ u in W, ∫⁻ u' in W, (κt * ∫⁻ v in Ioc (max (t-H) 0) t, ZZ v) * (Ip u + Ip' u) * Iq u'
        = ∫⁻ u in W, sw * ∫⁻ u' in W, (κt * ∫⁻ v in Ioc (max (t-H) 0) t, ZZ v) * (Ip u + Ip' u) * Iq u' :=
          (lintegral_const_mul' _ _ hswt).symm
      _ = ∫⁻ u in W, ∫⁻ u' in W, sw * ((κt * ∫⁻ v in Ioc (max (t-H) 0) t, ZZ v) * (Ip u + Ip' u) * Iq u') :=
          lintegral_congr fun u => (lintegral_const_mul' _ _ hswt).symm
      _ = ∫⁻ u in W, ∫⁻ u' in W, κt * ∫⁻ v in Ioc (max (t-H) 0) t, sw * ((Ip u + Ip' u) * Iq u' * ZZ v) := by
          refine lintegral_congr fun u => lintegral_congr fun u' => ?_
          have e3 : ∫⁻ v in Ioc (max (t-H) 0) t, sw * ((Ip u + Ip' u) * Iq u' * ZZ v) =
              sw * (((Ip u + Ip' u) * Iq u') * ∫⁻ v in Ioc (max (t-H) 0) t, ZZ v) := by
            rw [lintegral_const_mul' _ _ hswt, lintegral_const_mul' _ _ (hPQt u u')]
          rw [e3]
          ring
      _ = ∫⁻ u in W, κt * ∫⁻ u' in W, ∫⁻ v in Ioc (max (t-H) 0) t, sw * ((Ip u + Ip' u) * Iq u' * ZZ v) :=
          lintegral_congr fun u => lintegral_const_mul' _ _ hκtt
      _ = κt * ∫⁻ u in W, ∫⁻ u' in W, ∫⁻ v in Ioc (max (t-H) 0) t, sw * ((Ip u + Ip' u) * Iq u' * ZZ v) :=
          lintegral_const_mul' _ _ hκtt
  have key : (ENNReal.ofReal (wt i j) * ENNReal.ofReal (wt k l)) * ∫⁻ u in W, ∫⁻ u' in W, Dl u * (Ip u + Ip' u) * Iq u' ≤
      κt * ∫⁻ u in W, ∫⁻ u' in W, ∫⁻ v in Ioc (max (t-H) 0) t, sw * ((Ip u + Ip' u) * Iq u' * ZZ v) :=
    (mul_le_mul' hσσ hI12).trans (le_of_eq hI)
  exact (mul_assoc _ _ _).trans_le ((mul_le_mul' le_rfl key).trans_eq (mul_assoc _ _ _).symm)

#print axioms q_rem_pointwise

end Regular

end KineticRiesz.Impl.LaneC.PropGradientAux
