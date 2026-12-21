module

public import KineticRiesz.Impl.LaneC.PropGradientRemoveH

/-!
# prop:gradient, node G6e (part 11): the clean integrated removal term

Author B. `rem_term_pi`: for two disjoint pairs `(i,j)`, `(k,l)` the removal term
`∫ |T_ij(src) - T_ij(src \ {k,l})| |T_kl(src2)| ∘ Zdel ≤ C (N-1)⁻³ (t-u₀)⁴ h⁻² r^{-(3+2s)} ((r^d)² + Wn b⁻² P(bad))`,
`Wn = 1 + (K₀⁺ log N / log 2 + 2) M^{-α}`; the constant `C` is independent of `N, H, M, t, b, r, h, u₀` (source l.2552-2585).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneM.Grad
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The real algebra behind `rem_term_pi`. -/
theorem rem_real_le {c Cq X E h' rr Kc Cd B A Cb P2 P3 r2 Sρ β sd sa n nb Mα D1 : ℝ}
    (hc : c = E ^ 2 * h' ^ 2 * Kc * rr) (hD1 : D1 = Cd * P2 * r2)
    (hCq : 0 ≤ Cq) (hX : 0 ≤ X) (hE : 0 ≤ E) (hh' : 0 ≤ h') (hrr : 0 ≤ rr) (hKc : 0 ≤ Kc)
    (hCd : 0 ≤ Cd) (hB : 0 ≤ B) (hA : 0 ≤ A) (hCb : 0 ≤ Cb) (hP2 : 0 ≤ P2) (hP3 : 0 ≤ P3)
    (hr2 : 0 ≤ r2) (hSρ : 0 ≤ Sρ) (hβ : 0 ≤ β) (hn : 0 ≤ n) (hnb : n ≤ nb) (hMα : 0 ≤ Mα)
    (hsd : sd ≤ A * Cb * P3 * r2 * Sρ) (hsa : sa ≤ n * (A * Mα)) :
    c * (Cq * X * E) * (X ^ 3 * (4 * (4 * ((D1 + β) * B + (sd + β * sa))))) ≤
      16 * Kc * Cq * ((Cd * B * P2 + A * Cb * P3 * Sρ) + (B + A)) * E ^ 3 * X ^ 4 * h' ^ 2 * rr *
        (r2 + (1 + nb * Mα) * β) := by
  have hnb0 : 0 ≤ nb := hn.trans hnb
  have hWn : 0 ≤ 1 + nb * Mα := by positivity
  have hC1 : 0 ≤ Cd * B * P2 + A * Cb * P3 * Sρ := by positivity
  have h2 : B + n * (A * Mα) ≤ (B + A) * (1 + nb * Mα) := by
    nlinarith [mul_le_mul_of_nonneg_right hnb (mul_nonneg hA hMα),
      mul_nonneg (mul_nonneg hB hnb0) hMα, hA]
  have h1 : (D1 + β) * B + (sd + β * sa) ≤
      Cd * B * P2 * r2 + A * Cb * P3 * Sρ * r2 + β * (B + n * (A * Mα)) := by
    rw [hD1]
    nlinarith [mul_le_mul_of_nonneg_left hsa hβ]
  have h3 : Cd * B * P2 * r2 + A * Cb * P3 * Sρ * r2 + β * (B + n * (A * Mα)) ≤
      ((Cd * B * P2 + A * Cb * P3 * Sρ) + (B + A)) * (r2 + (1 + nb * Mα) * β) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hβ, mul_nonneg hC1 (mul_nonneg hWn hβ),
      mul_nonneg (add_nonneg hB hA) hr2]
  have hinner := h1.trans h3
  have hP : 0 ≤ 16 * Kc * Cq * E ^ 3 * X ^ 4 * h' ^ 2 * rr := by positivity
  calc c * (Cq * X * E) * (X ^ 3 * (4 * (4 * ((D1 + β) * B + (sd + β * sa))))) =
        (16 * Kc * Cq * E ^ 3 * X ^ 4 * h' ^ 2 * rr) * ((D1 + β) * B + (sd + β * sa)) := by
        rw [hc]; ring
    _ ≤ (16 * Kc * Cq * E ^ 3 * X ^ 4 * h' ^ 2 * rr) *
        (((Cd * B * P2 + A * Cb * P3 * Sρ) + (B + A)) * (r2 + (1 + nb * Mα) * β)) :=
        mul_le_mul_of_nonneg_left hinner hP
    _ = 16 * Kc * Cq * ((Cd * B * P2 + A * Cb * P3 * Sρ) + (B + A)) * E ^ 3 * X ^ 4 * h' ^ 2 * rr *
        (r2 + (1 + nb * Mα) * β) := by ring

section Regular

variable (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ : ℝ} (hr₀ : 0 < r₀)

include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ in
/-- **G6e-9 (integrated removal term, clean form).** -/
theorem rem_term_pi (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {e κ K₀ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ del : Finset (Fin N), (∀ k ∈ ext, k ∉ del) → ∀ Zfix : Config d N,
      ∀ i j k l : Fin N, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      i ∉ ext → j ∉ ext → k ∉ ext → l ∉ ext → i ∉ del → j ∉ del → k ∉ del → l ∉ del →
      ∀ src src2 : Finset (Fin N), (src \ ext).card ≤ 10 → (src2 \ ext).card ≤ 10 →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ h : ℝ, 0 < h → ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
      ∀ u₀ : ℝ, max (t - H) 0 ≤ u₀ → u₀ ≤ t →
      ∫⁻ Y, ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src ξ (zdMap del Zfix Y) i j -
            tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf (src \ {k, l}) ξ (zdMap del Zfix Y) i j| *
          ENNReal.ofReal |tPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t f a₀ Zf src2 ξ (zdMap del Zfix Y) k l|
        ∂densAtN f t N ≤
      ENNReal.ofReal (C * (((N : ℝ) - 1)⁻¹) ^ 3 * (t - u₀) ^ 4 * (h⁻¹) ^ 2 * r ^ (-(3 + 2 * s)) *
        ((r ^ d) ^ 2 + (1 + (max K₀ 0 / Real.log 2 * Real.log N + 2) * M ^ (-alpha d e)) *
          (b⁻¹ ^ 2 * (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}).toReal))) := by
  obtain ⟨Cσ₁, CL, Cσ₂, Cq, B, A, Cd, Cb, hCσ₁, hCL, hCσ₂, hCq, hB, hA, hCd, hCb, N₀, hraw⟩ :=
    rem_term_pi_raw hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hd35 hr₀d hκ hαs ha₀ hT hψ δ hδ0 hδ1
  have hCK : 0 ≤ CK := by
    have hK0 := hKb 0 (Nat.zero_le _)
    simp only [norm_iteratedFDeriv_zero, CharP.cast_eq_zero, add_zero] at hK0
    let e' : Pos d := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he' : ‖e'‖ = 1 := by simp [e']
    exact (norm_nonneg _).trans (hK0.2 e' he'.ge)
  set Sρ : ℝ := max (r₀ ^ rho d e / (1 - (2 : ℝ) ^ (-(rho d e)))) 0 with hSρ
  have hSρ0 : 0 ≤ Sρ := le_max_right _ _
  set Kc : ℝ := Cσ₁ * CL * Cσ₂ * CK * 2 ^ (1 + s) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have h2d : (0 : ℝ) ≤ 2 ^ (2 * d) := by positivity
  have h3d : (0 : ℝ) ≤ 2 ^ (3 * d) := by positivity
  have hC10 : 0 ≤ Cd * B * 2 ^ (2 * d) + A * Cb * 2 ^ (3 * d) * Sρ :=
    add_nonneg (mul_nonneg (mul_nonneg hCd hB) h2d) (mul_nonneg (mul_nonneg (mul_nonneg hA hCb) h3d) hSρ0)
  refine ⟨16 * Kc * Cq * ((Cd * B * 2 ^ (2 * d) + A * Cb * 2 ^ (3 * d) * Sρ) + (B + A)),
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hKc0) hCq) (add_nonneg hC10 (add_nonneg hB hA)), N₀,
    fun N hN H M hR t ht b hb ext del hed Zfix i j k l hij hkl hik hil hjk hjl hiE hjE hkE hlE hiD hjD hkD hlD
      src src2 hs1 hs2 r hrp hr1 h hh ξ hξm hξ u₀ hu₀ hu₀t => ?_⟩
  have hM : 0 < M := shiftRegime_M_pos hR
  have hN2 : (2 : ℝ) ≤ N := hR.1
  have hρ1 : 1 < rho d e := hR.2.1
  have hMK : (N : ℝ) ^ (-K₀) ≤ M := hR.2.2.2.2.2.1
  have hα0 : 0 < alpha d e := by linarith
  obtain ⟨n, hn1, hn2⟩ := exists_scale_cut hM (by linarith) hMK
  have hraw' := hraw N hN H M hR n hn1 t ht b hb ext del hed Zfix i j k l hij hkl hik hil hjk hjl hiE hjE hkE
    hlE hiD hjD hkD hlD src src2 hs1 hs2 r hrp hr1 h hh ξ hξm hξ u₀ hu₀ hu₀t
  have hE0 : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hu₀0 : 0 ≤ u₀ := (le_max_right _ _).trans hu₀
  have hX0 : 0 ≤ t - u₀ := by linarith
  have hprob : IsProbabilityMeasure (densAtN f t N) := by
    have := isProbabilityMeasure_densAt hf₀ hsol ht
    unfold densAtN; infer_instance
  set μb := densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} with hμb
  have hμne : μb ≠ ⊤ := measure_ne_top _ _
  set β : ℝ := b⁻¹ ^ 2 * μb.toReal with hβ
  have hβ0 : 0 ≤ β := mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have hPb : ENNReal.ofReal (b⁻¹ ^ 2) * μb = ENNReal.ofReal β := by
    rw [hβ, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal hμne]
  rw [hPb] at hraw'
  have hrrs : r ^ (-(3 + 2 * s)) = r ^ (-(2 + s)) * r ^ (-(1 + s)) := by
    rw [← Real.rpow_add hrp]; congr 1; ring
  have hrr0 : 0 ≤ r ^ (-(3 + 2 * s)) := Real.rpow_nonneg hrp.le _
  have hrr1 : 0 ≤ r ^ (-(2 + s)) := Real.rpow_nonneg hrp.le _
  have hrr2 : 0 ≤ r ^ (-(1 + s)) := Real.rpow_nonneg hrp.le _
  have h2s : (0 : ℝ) ≤ 2 ^ (1 + s) := by positivity
  have hh0 : 0 ≤ h⁻¹ := inv_nonneg.2 hh.le
  have hc0 : 0 ≤ ((((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ₁ * (CL * r ^ (-(2 + s))))) *
      (((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ₂ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s)))))) := by positivity
  have hD10 : 0 ≤ Cd * ((2 * r) ^ d * (2 * r) ^ d) := by positivity
  have key := rhs_enn_eq
    ((((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ₁ * (CL * r ^ (-(2 + s))))) *
      (((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ₂ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s))))))
    Cq (t - u₀) (((N : ℝ) - 1)⁻¹) (Cd * ((2 * r) ^ d * (2 * r) ^ d)) B β
    ((Finset.range n).filter
      (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀))
    (fun mm : ℕ => A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e)))
    (fun mm : ℕ => Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d))
    hc0 hCq hX0 hE0 hD10 hB hβ0
    (fun mm _ => mul_nonneg hA (Real.rpow_nonneg (by positivity) _))
    (fun mm _ => by positivity)
  have hS1 := scale_sum_main (d := d) (e := e) (r₀ := r₀) (r := r) (A := A) (Cb := Cb) (by linarith) hrp hr₀ hA hCb
    ((Finset.range n).filter
      (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀))
    (fun m hm => (Finset.mem_filter.1 hm).2.2)
  have hS2 := scale_sum_beta (d := d) (e := e) (M := M) (r₀ := r₀) (A := A) n hα0 hM hA
  have hsplit : ∑ mm ∈ (Finset.range n).filter
        (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀),
      A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e)) *
        (Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d) + β) =
      ∑ mm ∈ (Finset.range n).filter
        (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀),
        A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e)) *
          (Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d)) +
      β * ∑ mm ∈ (Finset.range n).filter
        (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀),
        A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun mm _ => by ring
  have hsd : ∑ mm ∈ (Finset.range n).filter
        (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀),
      A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e)) *
        (Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d)) ≤
      A * Cb * 2 ^ (3 * d) * (r ^ d) ^ 2 * Sρ :=
    hS1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (mul_nonneg (mul_nonneg (mul_nonneg hA hCb) h3d) (sq_nonneg _)))
  have hreal := rem_real_le (c := (((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ₁ * (CL * r ^ (-(2 + s))))) *
        (((N : ℝ) - 1)⁻¹ * h⁻¹ * (Cσ₂ * (CK * 2 ^ (1 + s) * r ^ (-(1 + s))))))
      (Cq := Cq) (X := t - u₀) (E := ((N : ℝ) - 1)⁻¹) (h' := h⁻¹) (rr := r ^ (-(3 + 2 * s)))
      (Kc := Kc) (Cd := Cd) (B := B) (A := A) (Cb := Cb) (P2 := 2 ^ (2 * d)) (P3 := 2 ^ (3 * d))
      (r2 := (r ^ d) ^ 2) (Sρ := Sρ) (β := β)
      (sd := ∑ mm ∈ (Finset.range n).filter
        (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀),
        A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e)) *
          (Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d)))
      (sa := ∑ mm ∈ (Finset.range n).filter
        (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀),
        A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e)))
      (n := (n : ℝ)) (nb := max K₀ 0 / Real.log 2 * Real.log N + 2) (Mα := M ^ (-alpha d e))
      (D1 := Cd * ((2 * r) ^ d * (2 * r) ^ d))
      (by rw [hKc, hrrs]; ring) (by ring) hCq hX0 hE0 hh0 hrr0 hKc0 hCd hB hA hCb h2d h3d (by positivity) hSρ0 hβ0
      (Nat.cast_nonneg n) hn2 (Real.rpow_nonneg hM.le _) hsd hS2
  calc _ ≤ _ := hraw'
    _ = _ := key
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hsplit]
      refine hreal.trans (le_of_eq ?_)
      ring

end Regular

end KineticRiesz.Impl.LaneC.PropGradientAux
