module

public import KineticRiesz.Pro.GradFinalSplit

/-!
# The Q term reduced to one coloring and its disjoint contributions

The third color never contains either endpoint of a summation pair. This
gives both the G5 incidence hypothesis and the invariance under resampling
needed for the second-moment decomposition. No estimates of the two
remaining disjoint terms are assumed. See lines 2505–2550.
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


def QasmEstimate (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ)
    (r₀ M δ H e r b h t ζ : ℝ) (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ) {T : ℝ≥0}
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) {N : ℕ} (keep : Finset (Fin N))
    (ξ : ℝ → ℝ) (P : ℝ → Phase d → Pos d →L[ℝ] Pos d) (Achoice scoreAt orient : Bool)
    (A : ℝ) : Prop :=
    ∃ col : Fin N → Fin 3, ∃ Mm : ℝ, 0 ≤ Mm ∧
      let I₂ := keep.filter (fun k => col k = 2)
      let Pr := (keep.filter (fun i => col i = 0)) ×ˢ (keep.filter (fun j => col j = 1))
      let g := fun S => qPair K χ ψ r₀ M δ H (alpha d e) r b h (max (t-h) 0) t ζ f a₀ Zf S ξ P
        Achoice scoreAt orient I₂
      qasmMax (densAt f t) Pr g keep Mm ∧
      eLpNorm (Qgrad K χ ψ r₀ M δ H (alpha d e) r b h (max (t-h) 0) t ζ f a₀ Zf keep ξ P
        Achoice scoreAt orient) 2 (densAtN f t N) ≤
        27 * ENNReal.ofReal (Real.sqrt (A + (N : ℝ)^4 * Mm + qasmRemoval (densAtN f t N) Pr g keep))

theorem qasm_color (hd : 2 ≤ d) (hd35 : 3 ≤ d ∧ d ≤ 5) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hχ : IsRadialCutoff χ)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (hψ : IsScoreCutoff ψ) :
    ∃ τ₀ > 0, ∀ r₀ > 0, (∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) →
    ∀ e κ : ℝ, 0 < κ → 1 + s ≤ alpha d e → 0 < e → e < 1 / 2 →
    ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ CA > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ H M : ℝ, ShiftRegime d e κ 1 r₀ δ N H M →
    ∀ t ∈ Icc (0 : ℝ) T, ∀ b > 0, ∀ keep : Finset (Fin N), ∀ ζ ∈ Icc (0 : ℝ) 1,
    ∀ r ∈ Ioc (0 : ℝ) (1/2), ∀ h ∈ Ioc (0 : ℝ) τ₀,
    ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
    ∀ P : ℝ → Phase d → Pos d →L[ℝ] Pos d, StronglyMeasurable (Function.uncurry P) →
    (∀ u z, ‖P u z‖ ≤ 1) → ∀ Achoice scoreAt orient : Bool,
      QasmEstimate K χ ψ r₀ M δ H e r b h t ζ f a₀ Zf keep ξ P Achoice scoreAt orient
        (C * (Acal d e N r * h ^ 2 * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) / r) ^ 2 *
            (1 / N + 1 / (N ^ 2 * r ^ (d - 1) * h)) +
          C * (Acal d e N r * h ^ 2 * afieldBndU CA 1 δ H M (alpha d e) N / r) ^ 2 *
            (b⁻¹ ^ 2 * (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t keep Y}).toReal / (N * (r ^ d) ^ 2))) := by
  obtain ⟨τ₀,hτ₀,hG5⟩ := qPair_intersecting_rate_A_u hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hd35 ha₀ hT hψ
  obtain ⟨Cs,hCs,V,hV,habs⟩ := qPair_abs_le hd hs hK2 hKb hr hχ hw hf₀ hsol hZ ha₀ hT hψ
  refine ⟨τ₀,hτ₀,?_⟩
  intro r₀ hr₀ hdy e κ hκ hαs he he' δ hδ
  obtain ⟨CA,hCA,C,hC,N₀,hA⟩ := hG5 r₀ hr₀ hdy e κ 1 hκ hαs he he' δ hδ.1 hδ.2
  obtain ⟨W,_,hW⟩ := Afield_norm_le hd hs hK2 hKb hχ hw hsol hαs hr₀
  refine ⟨CA,hCA,C,hC,N₀,?_⟩
  intro N hN H M hreg t ht b hb keep ζ hζ r hrr h hh ξ hξ hξ1 P hP hP1 Achoice scoreAt orient
  obtain ⟨hN2,hM,hH,-⟩ := regime_basic hκ hreg
  let u₀ := max (t - h) 0
  have hu₀ : 0 ≤ u₀ := le_max_right _ _
  have hu₀t : u₀ ≤ t := max_le (sub_le_self t hh.1.le) ht.1
  have htu₀ : t - u₀ ≤ h := by unfold u₀; linarith [le_max_left (t-h) 0]
  have hτ : max (t-τ₀) 0 ≤ u₀ := max_le_max (sub_le_sub_left hh.2 _) le_rfl
  let I := fun (c : Fin N → Fin 3) (j : Fin 3) => keep.filter (fun i => c i = j)
  let Y := fun (c : Fin N → Fin 3) => QgradCol K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf keep ξ P
    Achoice scoreAt orient (I c 0) (I c 1) (I c 2)
  obtain ⟨col,_,hcol⟩ := Finset.univ.exists_max_image
    (fun c => eLpNorm (Y c) 2 (densAtN f t N)) Finset.univ_nonempty
  have hQ := eLpNorm_Qgrad_le_of_coloring K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf keep ξ P
    Achoice scoreAt orient (densAtN f t N) (Eventually.of_forall fun Z => ⟨
      fun i _ k _ => Lsharp_intervalIntegrable hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ hH _ Z i k ht,
      fun i _ j _ => qIntegrand_intervalIntegrable hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM ha₀
        hT hψ hb δ hH _ hrr.1 ζ ht hu₀ hu₀t keep hξ hξ1 hP hP1 scoreAt orient Z i j⟩)
    (eLpNorm (Y col) 2 (densAtN f t N)) (fun c => hcol c (Finset.mem_univ c))
  let Pr := I col 0 ×ˢ I col 1
  let I₂ := I col 2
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
  let g := fun S => qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf S ξ P Achoice scoreAt orient I₂
  have hm : ∀ S i j, Measurable fun Z => g S Z i j := fun S i j =>
    measurable_qPair hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM ha₀.1 ha₀.2.1 hψ hb
      δ hH _ r h ζ ht hu₀ hu₀t S I₂ hξ hP Achoice scoreAt orient i j
  have hbd : ∀ S i j Z, |g S Z i j| ≤ h / ((N : ℝ) - 1) * ((t - u₀) *
      (Cs * b⁻¹ * (V * r ^ (-(1+s+1)) * afieldBndU W 1 δ H M (alpha d e) N))) := by
    intro S i j Z
    refine (habs r₀ M δ H (alpha d e) r b h u₀ t ζ N S I₂ ξ P Achoice scoreAt orient Z i j
      hrr.1 hrr.2 hb hh.1.le (by linarith) hξ1 hP1 ht hu₀ hu₀t).trans ?_
    have ht' := sub_nonneg.mpr hu₀t
    have hdiv : 0 ≤ h / ((N : ℝ) - 1) := div_nonneg hh.1.le (by linarith)
    have hr' := hrr.1
    gcongr
    exact hW κ 1 δ H M N hκ hreg t ht I₂ Z i j Achoice
  have hres : ∀ p ∈ Pr, ∀ q ∈ Pr, Disjoint (pairSet p) (pairSet q) → ∀ Z Y,
      g (keep \ pairSet q) (resample (pairSet q) Z Y) p.1 p.2 = g (keep \ pairSet q) Z p.1 p.2 := by
    intro p hp q hq hpq Z Y
    have hI₂ : Disjoint I₂ (pairSet q) := by
      refine Finset.disjoint_left.mpr fun k hk hk' => ?_
      rcases mem_pairSet.mp hk' with rfl | rfl
      · exact (hI _ hq).1 hk
      · exact (hI _ hq).2 hk
    exact qPair_resample_sdiff K χ r₀ M δ H (alpha d e) f Zf ψ r b h u₀ t ζ a₀ keep (pairSet q)
      ξ P Achoice scoreAt orient hI₂ (Finset.disjoint_left.mp hpq (mem_pairSet.mpr (Or.inl rfl)))
        (Finset.disjoint_left.mp hpq (mem_pairSet.mpr (Or.inr rfl))) Z Y
  have hprob : IsProbabilityMeasure (densAt f t) := isProbabilityMeasure_densAt hf₀ hsol ht
  have hG := hA N hN H M hreg t ht b hb keep Pr hPr ζ hζ r hrr.1 hrr.2 h hh.1 ξ hξ1 P hP1
    I₂ Achoice scoreAt orient hI u₀ hτ hu₀t htu₀
  obtain ⟨Mm,hMm,hmax,hL⟩ := qasm_split (densAt f t) Pr g keep hm hbd hres hG
  have heq : Y col = fun Z => ∑ p ∈ Pr, g keep Z p.1 p.2 := by
    funext Z
    unfold Y Pr
    rw [QgradCol_eq_sum_qPair, Finset.sum_product]
  refine ⟨col,Mm,hMm,hmax,hQ.trans ?_⟩
  rw [heq]
  exact mul_le_mul_right hL _

#print axioms qasm_color
end KineticRiesz.Impl.LaneC.PropGradientAux
end
