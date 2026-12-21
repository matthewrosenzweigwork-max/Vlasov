module

public import KineticRiesz.Pro.GradSixIntegrated
public import KineticRiesz.Impl.LaneC.PropGradientRemoveH

/-! # G6-Q. Summation over removal scales.
Extend the algebra in PropGradientRemoveH and PropGradientRemoveI
to two different time windows and to the weighted root estimate.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneM.Grad
open scoped ENNReal NNReal

variable {d : ℕ}

theorem q_rhs_enn_eq (c Cq X V E D1 B β : ℝ) (S : Finset ℕ) (a Db : ℕ → ℝ) (hc : 0 ≤ c) (hCq : 0 ≤ Cq)
    (hX : 0 ≤ X) (hV : 0 ≤ V) (hE : 0 ≤ E) (hD1 : 0 ≤ D1) (hB : 0 ≤ B) (hβ : 0 ≤ β) (ha : ∀ m ∈ S, 0 ≤ a m)
    (hDb : ∀ m ∈ S, 0 ≤ Db m) :
    ENNReal.ofReal c * ENNReal.ofReal (Cq * X * E) * (ENNReal.ofReal X ^ 2 * ENNReal.ofReal V * (4 * ((2 * 2 : ℝ≥0∞) *
      ((ENNReal.ofReal D1 + ENNReal.ofReal β) * ENNReal.ofReal B +
        ∑ m ∈ S, ENNReal.ofReal (a m) * (ENNReal.ofReal (Db m) + ENNReal.ofReal β))))) =
    ENNReal.ofReal (c * (Cq * X * E) * (X ^ 2 * V * (4 * (4 * ((D1 + β) * B + ∑ m ∈ S, a m * (Db m + β)))))) := by
  have hs : ∑ m ∈ S, ENNReal.ofReal (a m) * (ENNReal.ofReal (Db m) + ENNReal.ofReal β) =
      ENNReal.ofReal (∑ m ∈ S, a m * (Db m + β)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun m hm => mul_nonneg (ha m hm) (add_nonneg (hDb m hm) hβ))]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [ENNReal.ofReal_mul (ha m hm), ENNReal.ofReal_add (hDb m hm) hβ]
  have hsum0 : 0 ≤ ∑ m ∈ S, a m * (Db m + β) :=
    Finset.sum_nonneg fun m hm => mul_nonneg (ha m hm) (add_nonneg (hDb m hm) hβ)
  have hin : (ENNReal.ofReal D1 + ENNReal.ofReal β) * ENNReal.ofReal B +
      ∑ m ∈ S, ENNReal.ofReal (a m) * (ENNReal.ofReal (Db m) + ENNReal.ofReal β) =
      ENNReal.ofReal ((D1 + β) * B + ∑ m ∈ S, a m * (Db m + β)) := by
    rw [hs, ENNReal.ofReal_add (mul_nonneg (add_nonneg hD1 hβ) hB) hsum0,
      ENNReal.ofReal_mul (add_nonneg hD1 hβ), ENNReal.ofReal_add hD1 hβ]
  have hin0 : 0 ≤ (D1 + β) * B + ∑ m ∈ S, a m * (Db m + β) :=
    add_nonneg (mul_nonneg (add_nonneg hD1 hβ) hB) hsum0
  have e1 : ENNReal.ofReal (X ^ 2 * V) = ENNReal.ofReal X ^ 2 * ENNReal.ofReal V := by
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hX]
  have e2 : (4 : ℝ≥0∞) * ((2 * 2 : ℝ≥0∞) * ENNReal.ofReal ((D1 + β) * B + ∑ m ∈ S, a m * (Db m + β))) =
      ENNReal.ofReal (4 * (4 * ((D1 + β) * B + ∑ m ∈ S, a m * (Db m + β)))) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
    have h22' : (2 * 2 : ℝ≥0∞) = 4 := by norm_num
    rw [h22']
    simp
  rw [hin, e2, ← e1, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg X) hV), ← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_mul (mul_nonneg hc (mul_nonneg (mul_nonneg hCq hX) hE))]

theorem q_rem_real_le {c Cq X V E h' rr Kc Cd B A Cb P2 P3 r2 Sρ β sd sa n nb Mα D1 : ℝ}
    (hc : c = E ^ 2 * h' ^ 2 * Kc * rr) (hD1 : D1 = Cd * P2 * r2)
    (hCq : 0 ≤ Cq) (hX : 0 ≤ X) (hV : 0 ≤ V) (hE : 0 ≤ E) (hh' : 0 ≤ h') (hrr : 0 ≤ rr) (hKc : 0 ≤ Kc)
    (hCd : 0 ≤ Cd) (hB : 0 ≤ B) (hA : 0 ≤ A) (hCb : 0 ≤ Cb) (hP2 : 0 ≤ P2) (hP3 : 0 ≤ P3)
    (hr2 : 0 ≤ r2) (hSρ : 0 ≤ Sρ) (hβ : 0 ≤ β) (hn : 0 ≤ n) (hnb : n ≤ nb) (hMα : 0 ≤ Mα)
    (hsd : sd ≤ A * Cb * P3 * r2 * Sρ) (hsa : sa ≤ n * (A * Mα)) :
    c * (Cq * X * E) * (X ^ 2 * V * (4 * (4 * ((D1 + β) * B + (sd + β * sa))))) ≤
      16 * Kc * Cq * ((Cd * B * P2 + A * Cb * P3 * Sρ) + (B + A)) * E ^ 3 * X ^ 3 * V * h' ^ 2 * rr *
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
  have hP : 0 ≤ 16 * Kc * Cq * E ^ 3 * X ^ 3 * V * h' ^ 2 * rr := by positivity
  calc c * (Cq * X * E) * (X ^ 2 * V * (4 * (4 * ((D1 + β) * B + (sd + β * sa))))) =
        (16 * Kc * Cq * E ^ 3 * X ^ 3 * V * h' ^ 2 * rr) * ((D1 + β) * B + (sd + β * sa)) := by
        rw [hc]; ring
    _ ≤ (16 * Kc * Cq * E ^ 3 * X ^ 3 * V * h' ^ 2 * rr) *
        (((Cd * B * P2 + A * Cb * P3 * Sρ) + (B + A)) * (r2 + (1 + nb * Mα) * β)) :=
        mul_le_mul_of_nonneg_left hinner hP
    _ = 16 * Kc * Cq * ((Cd * B * P2 + A * Cb * P3 * Sρ) + (B + A)) * E ^ 3 * X ^ 3 * V * h' ^ 2 * rr *
        (r2 + (1 + nb * Mα) * β) := by ring

section Regular

variable (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
include hd hs hK2 hKb hr hχ hw hf₀ hsol hZ in
theorem q_rem_term_pi (hd35 : 3 ≤ d ∧ d ≤ 5) {a₀ : Phase d → ℝ} {C₀ : ℝ}
    (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ C₀)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) {ψ : ℝ → ℝ} (hψ : IsScoreCutoff ψ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (r₀ : ℝ), 0 < r₀ → (∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) →
      ∀ (e κ K₀ : ℝ), 0 < κ → 1 + s ≤ alpha d e → 0 < e → e < 1 / 2 → ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ ext : Finset (Fin N),
      ∀ del : Finset (Fin N), (∀ k ∈ ext, k ∉ del) → ∀ Zfix : Config d N,
      ∀ (I₂ : Finset (Fin N)) (Achoice : Bool) (Ab : ℝ),
      (∀ (Z : Config d N) (m n : Fin N), ‖Afield K χ r₀ M δ H (alpha d e) f Zf I₂ Z m n t Achoice‖ ≤ Ab) →
      (∀ k ∈ I₂, k ∉ del) →
      ∀ i j k l : Fin N, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      i ∉ ext → j ∉ ext → k ∉ ext → l ∉ ext → i ∉ del → j ∉ del → k ∉ del → l ∉ del →
      i ∉ I₂ → j ∉ I₂ → k ∉ I₂ → l ∉ I₂ →
      ∀ ζ ∈ Icc (0 : ℝ) 1, ∀ scoreAt : Bool,
      ∀ src src2 : Finset (Fin N), (src \ ext).card ≤ 10 → (src2 \ ext).card ≤ 10 →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ h : ℝ, 0 < h → ∀ ξ : ℝ → ℝ, Measurable ξ → (∀ u, |ξ u| ≤ 1) →
      ∀ P : ℝ → Phase d → Pos d →L[ℝ] Pos d, StronglyMeasurable (Function.uncurry P) →
        (∀ u z, ‖P u z‖ ≤ 1) → ∀ orient : Bool,
      ∀ u₀ : ℝ, max (t - τ₀) 0 ≤ u₀ → u₀ ≤ t →
      ∫⁻ Y, ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) i j -
            qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf (src \ {k, l}) ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) i j| *
          ENNReal.ofReal |qPair K χ ψ r₀ M δ H (alpha d e) r b h u₀ t ζ f a₀ Zf src2 ξ P Achoice scoreAt orient I₂ (zdMap del Zfix Y) k l|
        ∂densAtN f t N ≤

      ENNReal.ofReal (C * (((N : ℝ) - 1)⁻¹) ^ 3 * (t - u₀) ^ 3 * (t - max (t-H) 0) * h ^ 2 * r ^ (-(5 + 2 * s)) *
        ((r ^ d) ^ 2 * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e)) ^ 2 + (1 + (max K₀ 0 / Real.log 2 * Real.log N + 2) * M ^ (-alpha d e)) *
          (b⁻¹ ^ 2 * Ab ^ 2 * (densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y}).toReal))) := by
  obtain ⟨τ₀,hτ₀,hraw0⟩ := q_rem_term_pi_raw hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hd35 ha₀ hT hψ
  refine ⟨τ₀,hτ₀,?_⟩
  intro r₀ hr₀ hr₀d e κ K₀ hκ hαs he he2 δ hδ0 hδ1
  obtain ⟨Cσ₁,CL,Cσ₂,A₂,Cq,B,A,Cd,Cb,hCσ₁,hCL,hCσ₂,hA₂,hCq,hB,hA,hCd,hCb,N₀,hraw⟩ :=
    hraw0 r₀ hr₀ hr₀d e κ K₀ hκ hαs he he2 δ hδ0 hδ1
  set Sρ : ℝ := max (r₀ ^ rho d e / (1 - (2 : ℝ) ^ (-(rho d e)))) 0 with hSρ
  have hSρ0 : 0 ≤ Sρ := le_max_right _ _
  set Kc : ℝ := Cσ₁ * CL * Cσ₂ * A₂ with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have h2d : (0 : ℝ) ≤ 2 ^ (2 * d) := by positivity
  have h3d : (0 : ℝ) ≤ 2 ^ (3 * d) := by positivity
  have hC10 : 0 ≤ Cd * B * 2 ^ (2 * d) + A * Cb * 2 ^ (3 * d) * Sρ :=
    add_nonneg (mul_nonneg (mul_nonneg hCd hB) h2d) (mul_nonneg (mul_nonneg (mul_nonneg hA hCb) h3d) hSρ0)
  refine ⟨16 * Kc * Cq * ((Cd * B * 2 ^ (2 * d) + A * Cb * 2 ^ (3 * d) * Sρ) + (B + A)),
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hKc0) hCq) (add_nonneg hC10 (add_nonneg hB hA)), N₀,?_⟩
  intro N hN H M hR t ht b hb ext del hed Zfix I₂ Achoice Ab hAb hI₂D
    i j k l hij hkl hik hil hjk hjl hiE hjE hkE hlE hiD hjD hkD hlD hiI hjI hkI hlI ζ hζ scoreAt
    src src2 hs1 hs2 r hrp hr1 h hh ξ hξm hξ P hPm hP1 orient u₀ hu₀ hu₀t
  have hM : 0 < M := shiftRegime_M_pos hR
  have hN2 : (2 : ℝ) ≤ N := hR.1
  have hρ1 : 1 < rho d e := hR.2.1
  have hMK : (N : ℝ) ^ (-K₀) ≤ M := hR.2.2.2.2.2.1
  have hα0 : 0 < alpha d e := by linarith
  obtain ⟨n, hn1, hn2⟩ := exists_scale_cut hM (by linarith) hMK
  have hraw' := hraw N hN H M hR n hn1 t ht b hb ext del hed Zfix I₂ Achoice Ab hAb hI₂D
    i j k l hij hkl hik hil hjk hjl hiE hjE hkE hlE hiD hjD hkD hlD hiI hjI hkI hlI ζ hζ scoreAt
    src src2 hs1 hs2 r hrp hr1 h hh ξ hξm hξ P hPm hP1 orient u₀ hu₀ hu₀t
  have hE0 : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hu₀0 : 0 ≤ u₀ := (le_max_right _ _).trans hu₀
  have hX0 : 0 ≤ t - u₀ := by linarith
  have hprob : IsProbabilityMeasure (densAtN f t N) := by
    have := isProbabilityMeasure_densAt hf₀ hsol ht
    unfold densAtN; infer_instance
  set μb := densAtN f t N {Y | ¬ GoodEvent 1 e r₀ δ H M Zf t ext Y} with hμb
  have hμne : μb ≠ ⊤ := measure_ne_top _ _
  set β : ℝ := b⁻¹ ^ 2 * Ab ^ 2 * μb.toReal with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hPb : ENNReal.ofReal (b⁻¹ ^ 2 * Ab ^ 2) * μb = ENNReal.ofReal β := by
    rw [hβ, ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)), ENNReal.ofReal_toReal hμne]
  rw [hPb] at hraw'
  have hrrs : r ^ (-(5 + 2 * s)) = r ^ (-(3 + s)) * r ^ (-(1 + s + 1)) := by
    rw [← Real.rpow_add hrp]; congr 1; ring
  have hrr0 : 0 ≤ r ^ (-(5 + 2 * s)) := Real.rpow_nonneg hrp.le _
  have hrr1 : 0 ≤ r ^ (-(3 + s)) := Real.rpow_nonneg hrp.le _
  have hrr2 : 0 ≤ r ^ (-(1 + s + 1)) := Real.rpow_nonneg hrp.le _

  have hH := shiftRegime_H_pos hR
  have hV0 : 0 ≤ t - max (t-H) 0 := sub_nonneg.mpr (max_le (by linarith) ht.1)
  have hh0 : 0 ≤ h := hh.le
  have hN1 : 0 < (N : ℝ) - 1 := by linarith
  set Z := (N : ℝ) ^ (-(1 / 2 : ℝ)) * H ^ (-e) with hZd
  have hc0 : 0 ≤ ((h / ((N : ℝ) - 1) * (Cσ₁ * (CL * r ^ (-(3 + s))))) *
          (h / ((N : ℝ) - 1) * (Cσ₂ * (A₂ * r ^ (-(1 + s + 1)))))) := by positivity
  have hD10 : 0 ≤ Cd * ((2 * r) ^ d * (2 * r) ^ d) * Z ^ 2 := by positivity
  have key := q_rhs_enn_eq
    ((h / ((N : ℝ) - 1) * (Cσ₁ * (CL * r ^ (-(3 + s))))) *
          (h / ((N : ℝ) - 1) * (Cσ₂ * (A₂ * r ^ (-(1 + s + 1))))))
    Cq (t - u₀) (t - max (t-H) 0) (((N : ℝ) - 1)⁻¹) (Cd * ((2 * r) ^ d * (2 * r) ^ d) * Z ^ 2) B β
    ((Finset.range n).filter
      (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀))
    (fun mm : ℕ => A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e)))
    (fun mm : ℕ => Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d) * Z ^ 2)
    hc0 hCq hX0 hV0 hE0 hD10 hB hβ0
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
        (Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d) * Z ^ 2 + β) =
      ∑ mm ∈ (Finset.range n).filter
        (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀),
        A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e)) *
          (Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d) * Z ^ 2) +
      β * ∑ mm ∈ (Finset.range n).filter
        (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀),
        A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun mm _ => by ring
  have hsd : ∑ mm ∈ (Finset.range n).filter
        (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀),
      A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e)) *
        (Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d) * Z ^ 2) ≤
      A * Cb * 2 ^ (3 * d) * ((r ^ d) ^ 2 * Z ^ 2) * Sρ := by
    have hmain := mul_le_mul_of_nonneg_right (hS1.trans (mul_le_mul_of_nonneg_left
      (le_max_left _ (0 : ℝ)) (mul_nonneg (mul_nonneg (mul_nonneg hA hCb) h3d) (sq_nonneg _)))) (sq_nonneg Z)
    rw [Finset.sum_mul] at hmain
    refine le_trans (le_of_eq ?_) (hmain.trans (le_of_eq ?_))
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · rw [hSρ]; ring
  have hreal := q_rem_real_le (c := ((h / ((N : ℝ) - 1) * (Cσ₁ * (CL * r ^ (-(3 + s))))) *
          (h / ((N : ℝ) - 1) * (Cσ₂ * (A₂ * r ^ (-(1 + s + 1)))))))
      (Cq := Cq) (X := t - u₀) (V := t - max (t-H) 0) (E := ((N : ℝ) - 1)⁻¹) (h' := h) (rr := r ^ (-(5 + 2 * s)))
      (Kc := Kc) (Cd := Cd) (B := B) (A := A) (Cb := Cb) (P2 := 2 ^ (2 * d)) (P3 := 2 ^ (3 * d))
      (r2 := (r ^ d) ^ 2 * Z ^ 2) (Sρ := Sρ) (β := β)
      (sd := ∑ mm ∈ (Finset.range n).filter
        (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀),
        A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e)) *
          (Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d) * Z ^ 2))
      (sa := ∑ mm ∈ (Finset.range n).filter
        (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀),
        A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e)))
      (n := (n : ℝ)) (nb := max K₀ 0 / Real.log 2 * Real.log N + 2) (Mα := M ^ (-alpha d e))
      (D1 := Cd * ((2 * r) ^ d * (2 * r) ^ d) * Z ^ 2)
      (by rw [hKc, hrrs, div_eq_mul_inv]; ring) (by ring) hCq hX0 hV0 hE0 hh0 hrr0 hKc0 hCd hB hA hCb h2d h3d (by positivity) hSρ0 hβ0
      (Nat.cast_nonneg n) hn2 (Real.rpow_nonneg hM.le _) hsd hS2
  calc _ ≤ _ := hraw'
    _ = _ := key
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hsplit]
      refine hreal.trans (le_of_eq ?_)
      ring

#print axioms q_rem_term_pi

end Regular

end KineticRiesz.Impl.LaneC.PropGradientAux
