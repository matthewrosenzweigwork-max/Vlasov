module
public import KineticRiesz.Impl.LaneC.PropGradientHilbertPt
public import KineticRiesz.Impl.LaneC.LemFieldderGeneric
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents KineticRiesz.Impl.LaneC.ShiftsAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ H α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
open KineticRiesz.Impl.LaneC.PropGradientAux

theorem sharp_poly (hd : 2 ≤ d) {s CK e : ℝ}
    (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (hK : KernelBounds s CK K)
    (hχ : IsRadialCutoff χ) (hαs : 1 + s ≤ alpha d e) (hr₀ : 0 < r₀)
    (hw : IsAdmissibleWeight w) (hf : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ K₀ δ H M : ℝ, ∀ N : ℕ, 0 < κ →
      ShiftRegime d e κ K₀ r₀ δ N H M → ∀ t ∈ Icc (0 : ℝ) T,
      ∀ (Z : Config d N) (i j : Fin N), i ≠ j →
      ‖Bfield K χ r₀ M δ H (alpha d e) f Zf Finset.univ Z i j t t‖ ≤
        C * (N : ℝ) ^ (K₀ * (alpha d e + 1)) := by
  obtain ⟨B,A,hB,hA,hscl⟩ := Lsharp_norm_scales hd hs hKreg hK hχ hαs hr₀ hw hf
  refine ⟨B+2*A,by positivity,fun κ K₀ δ H M N hκ hR t ht Z i j hij => ?_⟩
  obtain ⟨hN,hM,hH,hMH,hH1,_⟩ := regime_basic hκ hR
  have hN0 : (0:ℝ) < N := by linarith
  have hN2 : 2 ≤ N := by exact_mod_cast hN
  have hM1 := hMH.trans hH1
  obtain ⟨n,hn⟩ := exists_dyadic_lt_of_pos hM
  have h0 : 0 ≤ alpha d e := by linarith
  have hX : M ^ (-alpha d e - 1) ≤ (N:ℝ) ^ (K₀ * (alpha d e + 1)) := by
    have hmk : (N:ℝ)^(-K₀) ≤ M := hR.2.2.2.2.2.1
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hN0 _) hmk
      (show -alpha d e - 1 ≤ 0 by linarith)).trans_eq ?_
    rw [←Real.rpow_mul hN0.le,show -K₀ * (-alpha d e - 1) = K₀ * (alpha d e + 1) by ring]
  have h1 : 1 ≤ M ^ (-alpha d e - 1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hM hM1 (by linarith)
  have aux (x y : Phase d) :
      ‖Lsharp K χ r₀ M N δ H (alpha d e) (f t) x y‖ ≤
        (B+2*A) * (N:ℝ) ^ (K₀ * (alpha d e + 1)) := by
    refine (hscl κ K₀ δ N H M hR n hn t ht x y).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ B+2*A))
    rw [add_mul, mul_assoc 2, mul_comm 2]
    refine add_le_add (le_mul_of_one_le_right hB h1) ?_
    refine (Finset.sum_le_sum (g := fun m => A * M ^ (-alpha d e - 1) * (1/2:ℝ)^m)
      fun m hm => ?_).trans ?_
    · have hm' := (Finset.mem_filter.mp hm).2.1
      set L : ℝ := 2 ^ (-(m:ℝ))
      have hL : 0 < L := by positivity
      refine (mul_le_of_le_one_right (by positivity) (indicator_le_self' (fun _ _ => zero_le_one) _)).trans ?_
      rw [←two_rpow_neg_nat, Real.rpow_sub hM, Real.rpow_one]
      have hb := Real.rpow_le_rpow_of_nonpos hM hm' (neg_nonpos.mpr h0)
      have hx : 0 ≤ M ^ (-alpha d e) := by positivity
      rw [←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hM]
      gcongr
    · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun m _ _ => by positivity)) ?_
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_geometric_two_le n) (by positivity)
  unfold Bfield
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (by linarith))).trans ?_
  rw [inv_mul_le_iff₀ (by linarith : 0 < (N:ℝ) - 1)]
  refine (Finset.sum_le_sum (fun k _ => aux _ _)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((card_filter_ne_two hN2 hij).trans (by linarith)) (by positivity)

#print axioms sharp_poly
end KineticRiesz.Pro.MainC
