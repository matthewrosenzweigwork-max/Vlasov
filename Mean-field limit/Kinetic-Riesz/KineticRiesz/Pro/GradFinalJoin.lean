module

public import KineticRiesz.Pro.GradFinalSchedule
public import KineticRiesz.Pro.GradFinalMean

/-!
# From disjoint estimates to the second gradient bound

The disjoint contribution is counted using the square of the number of
ordered pairs. At a fixed scale and time all constants are retained explicitly.
See lines 2505–2528 and 2728–2744 of the supplied manuscript.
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


theorem qasm_enlarge {x I R U V Λ J D W C n : ℝ}
    (hx : x ≤ I * (D * Λ)^2 + W + R * (D * Λ)^2)
    (hI : 0 ≤ I) (hR : 0 ≤ R) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hΛ : 0 ≤ Λ) (hJ : 0 ≤ J) (hD : 0 ≤ D) (hn : n ≤ Λ^2)
    (hW : W ≤ U * (D * J)^2 + V * D^2 * n)
    (hC : 27 * Real.sqrt (I + U + V + R) ≤ C) :
    27 * ENNReal.ofReal (Real.sqrt x) ≤ ENNReal.ofReal (C * D * (Λ + J)) := by
  have hΛ' : (D * Λ)^2 ≤ (D * (Λ+J))^2 := by gcongr; exact le_add_of_nonneg_right hJ
  have hJ' : (D * J)^2 ≤ (D * (Λ+J))^2 := by gcongr; exact le_add_of_nonneg_left hΛ
  have hn' : D^2 * n ≤ (D * (Λ+J))^2 :=
    (mul_le_mul_of_nonneg_left hn (sq_nonneg D)).trans (by rw [← mul_pow]; exact hΛ')
  have hsum : x ≤ (I + U + V + R) * (D * (Λ+J))^2 := by
    rw [show I+U+V+R = I+(U+V)+R by ring,add_mul,add_mul,add_mul]
    refine hx.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hΛ' hI)
      (hW.trans (add_le_add (mul_le_mul_of_nonneg_left hJ' hU) ?_))) (mul_le_mul_of_nonneg_left hΛ' hR))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hn' hV
  have hs := Real.sqrt_le_sqrt hsum
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hs
  have h27 : (27 : ℝ≥0∞) = ENNReal.ofReal 27 := by norm_num
  rw [h27, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hs (by norm_num)).trans ?_)
  rw [← mul_assoc, mul_assoc C]
  exact mul_le_mul_of_nonneg_right hC (by positivity)

theorem qasm_incidence {S : Finset (Fin N)} {c : Fin N → Fin 3} {p : Fin N × Fin N}
    (hp : p ∈ (S.filter (fun k => c k = 0)) ×ˢ (S.filter (fun k => c k = 1))) :
    p.1 ≠ p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S ∧ Disjoint (S.filter (fun k => c k = 2)) (pairSet p) := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
  obtain ⟨h₁,h10⟩ := Finset.mem_filter.mp h₁
  obtain ⟨h₂,h21⟩ := Finset.mem_filter.mp h₂
  refine ⟨fun h => ?_,h₁,h₂,Finset.disjoint_left.mpr fun k hk hk' => ?_⟩
  · rw [h,h21] at h10
    contradiction
  · rcases mem_pairSet.mp hk' with rfl | rfl
    · exact (by decide : (0 : Fin 3) ≠ 2) (h10.symm.trans (Finset.mem_filter.mp hk).2)
    · exact (by decide : (1 : Fin 3) ≠ 2) (h21.symm.trans (Finset.mem_filter.mp hk).2)

theorem QasmEstimate.finish {r₀ M δ H e r b h t ζ I R U V C D Λ J : ℝ}
    {keep : Finset (Fin N)} {ξ : ℝ → ℝ} {P : ℝ → Phase d → Pos d →L[ℝ] Pos d}
    {Achoice scoreAt orient : Bool}
    (hI : 0 ≤ I) (hR : 0 ≤ R) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hΛ : 0 ≤ Λ) (hJ : 0 ≤ J) (hD : 0 ≤ D) (hn : 1 / (N : ℝ) ≤ Λ^2)
    (hC : 27 * Real.sqrt (I + U + V + R) ≤ C)
    (hQ : QasmEstimate K χ ψ r₀ M δ H e r b h t ζ f a₀ Zf keep ξ P Achoice scoreAt orient
      (I * (D * Λ)^2))
    (hrem : ∀ col : Fin N → Fin 3,
      let I₂ := keep.filter (fun k => col k = 2)
      let Pr := (keep.filter (fun i => col i = 0)) ×ˢ (keep.filter (fun j => col j = 1))
      let g := fun S => qPair K χ ψ r₀ M δ H (alpha d e) r b h (max (t-h) 0) t ζ f a₀ Zf S ξ P
        Achoice scoreAt orient I₂
      qasmRemoval (densAtN f t N) Pr g keep ≤ R * (D * Λ)^2)
    (hme : ∀ I₂ : Finset (Fin N), ∀ p q : Fin N × Fin N,
      p.1 ≠ p.2 → p.1 ∈ keep → p.2 ∈ keep → Disjoint (pairSet p) (pairSet q) →
      Disjoint I₂ (pairSet p) → Disjoint I₂ (pairSet q) →
      (N : ℝ)^4 * (∫ Z, cmean (fun _ : Fin N => densAt f t) (pairSet p)
        (fun Y => qPair K χ ψ r₀ M δ H (alpha d e) r b h (max (t-h) 0) t ζ f a₀ Zf (keep \ pairSet q)
          ξ P Achoice scoreAt orient I₂ Y p.1 p.2) Z ^ 2 ∂densAtN f t N) ≤
      U * (D * J)^2 + V * D^2 * (1 / N)) :
    eLpNorm (Qgrad K χ ψ r₀ M δ H (alpha d e) r b h (max (t-h) 0) t ζ f a₀ Zf keep ξ P
      Achoice scoreAt orient) 2 (densAtN f t N) ≤ ENNReal.ofReal (C * D * (Λ + J)) := by
  obtain ⟨col,Mm,_,hmax,hL⟩ := hQ
  refine hL.trans (qasm_enlarge (add_le_add le_rfl (hrem col)) hI hR hU hV hΛ hJ hD hn ?_ hC)
  rcases hmax with rfl | ⟨p,hp,q,hq,hpq,rfl⟩
  · rw [mul_zero]; positivity
  · obtain ⟨hp₀,hp₁,hp₂,hIp⟩ := qasm_incidence hp
    exact hme _ p q hp₀ hp₁ hp₂ hpq hIp (qasm_incidence hq).2.2.2

#print axioms QasmEstimate.finish
end KineticRiesz.Impl.LaneC.PropGradientAux
end
