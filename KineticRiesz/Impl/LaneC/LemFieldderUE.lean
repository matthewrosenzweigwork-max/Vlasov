module

public import KineticRiesz.Impl.LaneC.LemFieldderGeneric
public import KineticRiesz.Impl.LaneC.LemFieldderA2Conc
public import KineticRiesz.Impl.LaneC.LemFieldderMaj
public import KineticRiesz.Impl.LaneC.LemFieldderLpD

/-!
# lem:fieldder, eq:fieldder in the second and third ranges (l.2198-2280)

`fieldder_U`: second range, `P_i = U_i^{ij}` (pair kernel `PikU`). `fieldder_E`: third range,
`P_i = E_i^{ij}(u)/(t-u)` (pair kernel `PikE`). Both instantiate `fieldder_generic` with the majorant
(`fieldder_majorant`), the A2 bound (`fieldder_A2_gen`) and the eq:fieldlp moments (`fieldder_fieldlp`).
Consumer: the provider `KineticRiesz.Impl.LaneC.lem_fieldder_v2` (LemFieldderV2).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory Set Filter Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}
/-- Second range (`N^{-c₁} ≤ r`, unshifted `P^U`), eq:fieldder (l.2198-2280). -/
theorem fieldder_U (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ Ca)
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ) (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₀2 : r₀ ≤ 1 / 2)
    (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) (e κ K₀ : ℝ) (hκ : 0 < κ)
    (he : e < 1 / 2) (hα1 : 1 < alpha d e) (hαs : 1 + s ≤ alpha d e) (hαd : alpha d e + 1 < d)
    {e₂ xs ε a c₀ c₁ c₂ : ℝ} (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    (hxs : d = 5 → 0 < xs ∧ xs < 1 / 4)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (Ar Ab : ℝ) (hAr : 0 ≤ Ar) (hAb : 0 ≤ Ab) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M → H ≤ τ₀ →
      (N : ℝ) ^ (-1 + δ) * H ^ (-alpha d e) ≤ 1 → ∀ t ∈ Icc (0 : ℝ) T,
      ∀ u : ℝ, 0 ≤ u → u ≤ t → t - u ≤ τ₀ → ∀ kind : HitKind,
      (∀ ζ : ℝ, kind = (Sum.inr (Sum.inl ζ) : HitKind) → ζ ∈ Icc (0 : ℝ) 1) →
      (kind = (Sum.inr (Sum.inr ()) : HitKind) → t - H ≤ u) →
      ∀ i j : Fin N, i ≠ j → ∀ r : ℝ, 0 < r → r ≤ 1 → (N : ℝ) ^ (-Ar) ≤ r →
      ∀ b : ℝ, (N : ℝ) ^ (-Ab) ≤ b → b ≤ 1 → ∀ li lj : ℕ, li ≤ 2 → lj ≤ 2 →
      ∫⁻ Z, ENNReal.ofReal
          ((if ‖hitDiff K χ r₀ M δ H (alpha d e) f Zf Finset.univ kind Z i j t u‖ ≤ 2 * r
              then 1 else 0) *
            (aAt a₀ Zf t (Z i) + b)⁻¹ ^ li * (aAt a₀ Zf t (Z j) + b)⁻¹ ^ lj *
            ‖∑ k : Fin N, vDeriv (fun Z' => Ushift K χ r₀ M δ H (alpha d e) f Zf Finset.univ Z' i j t)
              Z k (DeltaK K (f t) Z k)‖) ∂(densAtN f t N) ≤
        ENNReal.ofReal (C * r ^ d * (H ^ 2 * (N : ℝ) ^ (-etaStar d) +
          H ^ 2 / N * (r + (t - u)) ^ (-alpha d e) + 1 / N)) := by
  have hd : 2 ≤ d := by omega
  obtain ⟨Cm, hCm, hmaj⟩ := fieldder_majorant hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ
    hf Zf hZ χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1
  obtain ⟨p₀, hp1, hpd, Ca2, hCa2, hA2⟩ := fieldder_A2_gen hd35 hKreg hs0 hK hrange hw hf₀ hf hZ
    hrow hxs hαs
  obtain ⟨Cl, hCl, hlp⟩ := fieldder_fieldlp hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ hf
    Zf hZ χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs hp1 hpd δ hδ0 hδ1
  obtain ⟨τ₀, hτ₀, C, N₀, hG⟩ := fieldder_generic hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ ha₀
    T hT f Φ hf Zf hZ χ hχ r₀ hr₀ hr₀2 hr₀d e κ K₀ hκ he hα1 hαs hαd δ hδ0 hδ1 Ar Ab hAr hAb
    Cm (Ca2 * Cl) hCm.le (mul_nonneg hCa2 hCl)
  refine ⟨τ₀, hτ₀, C, N₀, fun N hN hN2 H M hR hHτ hN4 t ht u hu0 hut hτ kind hkind hpos i j hij
    r hr0 hr1 hNr b hbN hb1 li lj hli hlj => ?_⟩
  have hN2r : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨-, -, -, -, -, hRM, hRMH, -⟩ := id hR
  have hM0 : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hRM
  have hH0 : 0 < H := lt_of_lt_of_le hM0 hRMH
  have hPc := PikU_continuous (K := K) (χ := χ) (Φ := Φ) (f := f) (Zf := Zf) hd hKreg hs0 hK hrange hχ hw hf₀ hf hZ hr₀ hM0
    (N : ℝ) δ hH0.le (alpha d e) ht
  refine hG N hN hN2 H M hR hHτ hN4 t ht u hu0 hut hτ kind hkind hpos i j hij r hr0 hr1 hNr b hbN
    hb1 li lj hli hlj (PikU K χ r₀ M N δ H (alpha d e) f Zf t) _ hPc
    (Eventually.of_forall fun Z k _ =>
      ⟨PikU_differentiableAt_fst (Φ := Φ) hd hKreg hs0 hK hrange hχ hw hf₀ hf hZ hr₀ hM0 (N : ℝ) δ hH0.le _ ht (Z i).1 (Z k) (Z i).2,
       PikU_differentiableAt_snd (Φ := Φ) hd hKreg hs0 hK hrange hχ hw hf₀ hf hZ hr₀ hM0 (N : ℝ) δ hH0.le _ ht (Z i) (Z k).1 (Z k).2⟩)
    (fun a z => (hmaj N H M hR t ht a.1 a.2 z.1 z.2).2.1)
    (fun a z => (hmaj N H M hR t ht a.1 a.2 z.1 z.2).1)
    (Eventually.of_forall fun z₀ => ?_)
    (fun Z => Ushift_eq_sum (K := K) (χ := χ) (Φ := Φ) hd hKreg hs0 hK hrange hχ hw hf₀ hf hZ hr₀ hM0 δ hH0.le (alpha d e) Z i j ht)
  have h := hA2 t ht (PikU K χ r₀ M N δ H (alpha d e) f Zf t) hPc (Cl * H ^ 2) (by positivity) z₀
    (PikU_fderiv_mean_zero (Φ := Φ) hd hKreg hs0 hK hrange hχ hw hf₀ hf hZ hr₀ hM0 (N : ℝ) δ hH0 (alpha d e) ht z₀)
    (hlp N H M hR hN4 t ht z₀.1 z₀.2).2.1 (hlp N H M hR hN4 t ht z₀.1 z₀.2).1 N (by omega)
    (Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j))
  simp only [a2Sum]
  refine h.trans (le_of_eq ?_)
  congr 1; ring

/-- Third range (`r < N^{-c₁}`, shifted `P^E/(t-u)`), eq:fieldder (l.2198-2280). -/
theorem fieldder_E (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ Ca)
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ) (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₀2 : r₀ ≤ 1 / 2)
    (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) (e κ K₀ : ℝ) (hκ : 0 < κ)
    (he : e < 1 / 2) (hα1 : 1 < alpha d e) (hαs : 1 + s ≤ alpha d e) (hαd : alpha d e + 1 < d)
    {e₂ xs ε a c₀ c₁ c₂ : ℝ} (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    (hxs : d = 5 → 0 < xs ∧ xs < 1 / 4)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (Ar Ab : ℝ) (hAr : 0 ≤ Ar) (hAb : 0 ≤ Ab) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M → H ≤ τ₀ →
      (N : ℝ) ^ (-1 + δ) * H ^ (-alpha d e) ≤ 1 → ∀ t ∈ Icc (0 : ℝ) T,
      ∀ u : ℝ, 0 ≤ u → u < t → t - H ≤ u → t - u ≤ τ₀ → ∀ kind : HitKind,
      (∀ ζ : ℝ, kind = (Sum.inr (Sum.inl ζ) : HitKind) → ζ ∈ Icc (0 : ℝ) 1) →
      ∀ i j : Fin N, i ≠ j → ∀ r : ℝ, 0 < r → r ≤ 1 → (N : ℝ) ^ (-Ar) ≤ r →
      ∀ b : ℝ, (N : ℝ) ^ (-Ab) ≤ b → b ≤ 1 → ∀ li lj : ℕ, li ≤ 2 → lj ≤ 2 →
      ∫⁻ Z, ENNReal.ofReal
          ((if ‖hitDiff K χ r₀ M δ H (alpha d e) f Zf Finset.univ kind Z i j t u‖ ≤ 2 * r
              then 1 else 0) *
            (aAt a₀ Zf t (Z i) + b)⁻¹ ^ li * (aAt a₀ Zf t (Z j) + b)⁻¹ ^ lj *
            ‖∑ k : Fin N, vDeriv (fun Z' => (t - u)⁻¹ •
                Eshift K χ r₀ M δ H (alpha d e) f Zf Finset.univ Z' i j t u)
              Z k (DeltaK K (f t) Z k)‖) ∂(densAtN f t N) ≤
        ENNReal.ofReal (C * r ^ d * (H ^ 2 * (N : ℝ) ^ (-etaStar d) +
          H ^ 2 / N * (r + (t - u)) ^ (-alpha d e) + 1 / N)) := by
  have hd : 2 ≤ d := by omega
  obtain ⟨Cm, hCm, hmaj⟩ := fieldder_majorant hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ
    hf Zf hZ χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1
  obtain ⟨p₀, hp1, hpd, Ca2, hCa2, hA2⟩ := fieldder_A2_gen hd35 hKreg hs0 hK hrange hw hf₀ hf hZ
    hrow hxs hαs
  obtain ⟨Cl, hCl, hlp⟩ := fieldder_fieldlp hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ hf
    Zf hZ χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs hp1 hpd δ hδ0 hδ1
  obtain ⟨τ₀, hτ₀, C, N₀, hG⟩ := fieldder_generic hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ ha₀
    T hT f Φ hf Zf hZ χ hχ r₀ hr₀ hr₀2 hr₀d e κ K₀ hκ he hα1 hαs hαd δ hδ0 hδ1 Ar Ab hAr hAb
    Cm (Ca2 * Cl) hCm.le (mul_nonneg hCa2 hCl)
  refine ⟨τ₀, hτ₀, C, N₀, fun N hN hN2 H M hR hHτ hN4 t ht u hu0 hut huH hτ kind hkind i j hij
    r hr0 hr1 hNr b hbN hb1 li lj hli hlj => ?_⟩
  have hN2r : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨-, -, -, -, -, hRM, hRMH, -⟩ := id hR
  have hM0 : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hRM
  haveI := isProbabilityMeasure_densAt hf₀ hf ht
  have huI : u ∈ Icc (max (t - H) 0) t := ⟨max_le huH hu0, hut.le⟩
  have hPc := PikE_continuous (K := K) (χ := χ) (Φ := Φ) (f := f) (Zf := Zf) hd hKreg hs0 hK hrange hχ hw hf₀ hf hZ hr₀ hM0
    (N : ℝ) δ H (alpha d e) hu0 hut.le ht.2
  have hfst : ∀ᵐ Z ∂(densAtN f t N), ∀ k : Fin N, k ≠ i → DifferentiableAt ℝ
      (fun v => PikE K χ r₀ M N δ H (alpha d e) f Zf t u ((Z i).1, v) (Z k)) (Z i).2 := by
    rw [ae_all_iff]
    intro k
    by_cases hki : k = i
    · exact Eventually.of_forall fun Z h => absurd hki h
    · filter_upwards [PikE_ae_differentiableAt_fst (K := K) (χ := χ) (Φ := Φ) hd hKreg hs0 hK hrange hχ hw hf₀ hf hZ hr₀ hM0
        (N : ℝ) δ H (alpha d e) hu0 hut.le ht.2 i k hki (densAt f t) (densAt_ac f t)] with Z hZ' _
      exact hZ'
  refine hG N hN hN2 H M hR hHτ hN4 t ht u hu0 hut.le hτ kind hkind (fun _ => huH) i j hij r hr0
    hr1 hNr b hbN hb1 li lj hli hlj (PikE K χ r₀ M N δ H (alpha d e) f Zf t u) _ hPc
    (hfst.mono fun Z hZ' k hk =>
      ⟨hZ' k (Finset.mem_filter.1 hk).2.1,
       PikE_differentiableAt_snd (Φ := Φ) hd hKreg hs0 hK hrange hχ hw hf₀ hf hZ hr₀ hM0 (N : ℝ) δ H _ hu0 hut.le ht.2 (Z i)
        (Z k).1 (Z k).2⟩)
    (fun a z => ((hmaj N H M hR t ht a.1 a.2 z.1 z.2).2.2 u huI hut).2)
    (fun a z => ((hmaj N H M hR t ht a.1 a.2 z.1 z.2).2.2 u huI hut).1)
    ?_
    (fun Z => Eshift_div_eq_sum (K := K) (χ := χ) (Φ := Φ) hd hKreg hs0 hK hrange hχ hw hf₀ hf hZ hr₀ hM0 δ H (alpha d e) Z i j hu0
      hut.le ht.2)
  filter_upwards [ae_mean_zero_PikE hd hKreg hs0 hK hrange hχ hw hf₀ hf hZ hr₀ hM0 (N : ℝ) δ H
    (alpha d e) hu0 hut.le ht.2] with z₀ hz₀
  have h := hA2 t ht (PikE K χ r₀ M N δ H (alpha d e) f Zf t u) hPc (Cl * H ^ 2) (by positivity) z₀
    hz₀ ((hlp N H M hR hN4 t ht z₀.1 z₀.2).2.2 u huI hut).2
    ((hlp N H M hR hN4 t ht z₀.1 z₀.2).2.2 u huI hut).1 N (by omega)
    (Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j))
  simp only [a2Sum]
  refine h.trans (le_of_eq ?_)
  congr 1; ring

end KineticRiesz.Impl.LaneC.LemFieldderAux
