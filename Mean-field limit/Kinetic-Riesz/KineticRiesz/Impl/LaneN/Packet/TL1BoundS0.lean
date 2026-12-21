module

public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Impl.LaneN.Packet.Section0
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # lem:packet S-B3 `T_L1_bound` (plan item S-B3, amended 1 by H, 2026-12-15), source l.7551-7556
Author: Lane N (Haiku 5.5, xhigh), 2026-12-15. Plan: Workers/H/notes/P12_P16_SPLIT.txt, S-B3 and amendment 1.
`CkB`, `Bent` and `Tmap` are imported from the shared section-0 file `KineticRiesz.Impl.LaneN.Packet.Section0` (S0 re-point, LANES 71; the definitions are unchanged).
Statement: for each d, k (k in {1,2} is carried; the proof is uniform in k), for every R0 >= 0 there is C >= 0 depending on
(d, R0, k) such that for all r > 0, K, A, B with `CkB k K A`, `A = 0` for `‖ξ‖ > R0`, and `CkB k (K/r) (Bent B l i)` for all l i,
and every list `idx` of length k, the function `F = Tmap B i_k (... (Tmap B i_1 A))` is integrable and
`∫⁻ ‖F‖ₑ ≤ ofReal (C (1+K)^(k+1) r^(-k))`.
QUANTIFIER NOTE (Q3 in Workers/N/QUESTIONS.txt): C is placed after `∀ R0`, because the constant must depend on R0
(the literal order `∃ C, ∀ R0` is false for d ≥ 2). No hypothesis is added or weakened relative to the amended text. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneN.Packet

open MeasureTheory Metric Set Filter Topology

variable {d : ℕ}

theorem CkB.mono {k m : ℕ} {K : ℝ} {f : Pos d → ℝ} (h : CkB k K f) (hm : m ≤ k) : CkB m K f :=
  ⟨h.1.of_le (by exact_mod_cast hm), fun j hj x => h.2 j (hj.trans hm) x⟩

theorem CkB.le_bound {k : ℕ} {K K' : ℝ} {f : Pos d → ℝ} (h : CkB k K f) (hK : K ≤ K') : CkB k K' f :=
  ⟨h.1, fun j hj x => (h.2 j hj x).trans hK⟩

theorem norm_e (l : Fin d) : ‖(EuclideanSpace.single l (1 : ℝ) : Pos d)‖ = 1 := by simp

/-- Directional derivative: `‖∂^q (x ↦ ∂_v G x) ξ‖ ≤ ‖v‖ ‖∂^(q+1) G ξ‖`. -/
theorem norm_iteratedFDeriv_dir_le (G : Pos d → ℝ) (v : Pos d) (q : ℕ) (hG : ContDiff ℝ (q + 1) G)
    (ξ : Pos d) :
    ‖iteratedFDeriv ℝ q (fun x => fderiv ℝ G x v) ξ‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (q + 1) G ξ‖ := by
  have hL : ‖ContinuousLinearMap.apply ℝ ℝ v‖ ≤ ‖v‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) (fun L => ?_)
    show ‖L v‖ ≤ ‖v‖ * ‖L‖
    rw [mul_comm]
    exact L.le_opNorm v
  have hfd : ContDiff ℝ (q : WithTop ℕ∞) (fderiv ℝ G) := hG.fderiv_right (by simp)
  have h1 := (ContinuousLinearMap.apply ℝ ℝ v).norm_iteratedFDeriv_comp_left
    (hfd.contDiffAt : ContDiffAt ℝ (q : WithTop ℕ∞) (fderiv ℝ G) ξ) (le_refl _)
  rw [norm_iteratedFDeriv_fderiv] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

/-- Leibniz bound: `‖∂^q (g F) ξ‖ ≤ 2^q M X` when `‖∂^j g‖ ≤ M` and `‖∂^j F‖ ≤ X` for `j ≤ n`, `q ≤ n`. -/
theorem norm_iteratedFDeriv_prod_le (g F : Pos d → ℝ) (n : ℕ) (hg : ContDiff ℝ n g) (hF : ContDiff ℝ n F)
    (M X : ℝ) (hM : 0 ≤ M) (_hX : 0 ≤ X)
    (hgb : ∀ j ≤ n, ∀ x : Pos d, ‖iteratedFDeriv ℝ j g x‖ ≤ M)
    (hFb : ∀ j ≤ n, ∀ x : Pos d, ‖iteratedFDeriv ℝ j F x‖ ≤ X)
    (q : ℕ) (hq : q ≤ n) (ξ : Pos d) :
    ‖iteratedFDeriv ℝ q (fun y => g y * F y) ξ‖ ≤ 2 ^ q * M * X := by
  have h := norm_iteratedFDeriv_mul_le hg hF ξ (by exact_mod_cast hq : (q : WithTop ℕ∞) ≤ (n : WithTop ℕ∞))
  refine h.trans ?_
  have hterm : ∀ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * ‖iteratedFDeriv ℝ i g ξ‖ *
      ‖iteratedFDeriv ℝ (q - i) F ξ‖ ≤ (q.choose i : ℝ) * M * X := by
    intro i hi
    have hi' : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hc : (0 : ℝ) ≤ (q.choose i : ℝ) := Nat.cast_nonneg _
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hgb i (hi'.trans hq) ξ) hc)
      (hFb (q - i) ((Nat.sub_le q i).trans hq) ξ) (norm_nonneg _) (mul_nonneg hc hM)
  have hch : ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) = 2 ^ q := by
    exact_mod_cast Nat.sum_range_choose q
  have hfin : ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * M * X = 2 ^ q * M * X := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, hch]
  exact (Finset.sum_le_sum hterm).trans hfin.le

/-- One application of `Tmap` loses one derivative and multiplies the bound by at most `d 2^(n+1) M`. -/
theorem Tmap_bound (B : Pos d → (Pos d →L[ℝ] Pos d)) (i : Fin d) (F : Pos d → ℝ) (n : ℕ) (M X : ℝ)
    (hM : 0 ≤ M) (hX : 0 ≤ X) (hB : ∀ l : Fin d, CkB (n + 1) M (Bent B l i)) (hF : CkB (n + 1) X F) :
    CkB n ((d : ℝ) * 2 ^ (n + 1) * M * X) (Tmap B i F) := by
  have hG : ∀ l : Fin d, ContDiff ℝ (n + 1) (fun x => Bent B l i x * F x) :=
    fun l => (hB l).1.mul hF.1
  have hsum_cd : ∀ q ≤ n, ∀ l ∈ (Finset.univ : Finset (Fin d)),
      ContDiff ℝ q (fun ξ => fderiv ℝ (fun x => Bent B l i x * F x) ξ (EuclideanSpace.single l (1 : ℝ))) := by
    intro q hq l _
    exact ((hG l).fderiv_right (m := q) (by exact_mod_cast (show q + 1 ≤ n + 1 by omega))).clm_apply
      contDiff_const
  refine ⟨ContDiff.sum (fun l hl => hsum_cd n le_rfl l hl), ?_⟩
  intro q hq ξ
  have hdiff : ∀ l ∈ (Finset.univ : Finset (Fin d)),
      ContDiff ℝ q (fun ξ => fderiv ℝ (fun x => Bent B l i x * F x) ξ (EuclideanSpace.single l (1 : ℝ))) :=
    fun l hl => hsum_cd q hq l hl
  have hsumeq := iteratedFDeriv_sum (𝕜 := ℝ) (i := q) hdiff
  have hTm : Tmap B i F = fun x => ∑ l ∈ (Finset.univ : Finset (Fin d)),
      fderiv ℝ (fun y => Bent B l i y * F y) x (EuclideanSpace.single l (1 : ℝ)) := rfl
  rw [hTm, hsumeq, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ l ∈ (Finset.univ : Finset (Fin d)),
      ‖iteratedFDeriv ℝ q (fun ξ => fderiv ℝ (fun x => Bent B l i x * F x) ξ
        (EuclideanSpace.single l (1 : ℝ))) ξ‖ ≤ (2 : ℝ) ^ (n + 1) * M * X := by
    intro l _
    have hGl : ContDiff ℝ (q + 1) (fun x => Bent B l i x * F x) :=
      (hG l).of_le (by exact_mod_cast (show q + 1 ≤ n + 1 by omega))
    have h1 := norm_iteratedFDeriv_dir_le (fun x => Bent B l i x * F x)
      (EuclideanSpace.single l (1 : ℝ)) q hGl ξ
    rw [norm_e, one_mul] at h1
    have hg' : ContDiff ℝ (q + 1) (Bent B l i) := ((hB l).mono (show q + 1 ≤ n + 1 by omega)).1
    have hF' : ContDiff ℝ (q + 1) F := (hF.mono (show q + 1 ≤ n + 1 by omega)).1
    have h2 := norm_iteratedFDeriv_prod_le (Bent B l i) F (q + 1) hg' hF' M X hM hX
      (fun j hj x => (hB l).2 j (hj.trans (by omega)) x)
      (fun j hj x => hF.2 j (hj.trans (by omega)) x) (q + 1) le_rfl ξ
    have h3 : (2 : ℝ) ^ (q + 1) * M * X ≤ (2 : ℝ) ^ (n + 1) * M * X := by
      have h4 : (2 : ℝ) ^ (q + 1) ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hM) hX
    exact h1.trans (h2.trans h3)
  have hfinal := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hfinal
  exact hfinal.trans (le_of_eq (by ring))

/-- `Tmap` preserves vanishing outside the ball. -/
theorem Tmap_support (B : Pos d → (Pos d →L[ℝ] Pos d)) (i : Fin d) (F : Pos d → ℝ) (R0 : ℝ)
    (hF : ∀ ξ : Pos d, R0 < ‖ξ‖ → F ξ = 0) : ∀ ξ : Pos d, R0 < ‖ξ‖ → Tmap B i F ξ = 0 := by
  intro ξ hξ
  unfold Tmap
  apply Finset.sum_eq_zero
  intro l _
  have hev : (fun x => Bent B l i x * F x) =ᶠ[𝓝 ξ] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hξ] with x hx
    simp [hF x hx]
  rw [hev.fderiv_eq]
  simp

/-- Iterated `Tmap` along a list of length at most `N ≤ k`, with the bound multiplied by `(d 2^k M)` per step. -/
theorem foldl_Tmap_bound (R0 : ℝ) (k : ℕ) (B : Pos d → (Pos d →L[ℝ] Pos d)) (M : ℝ) (hM : 0 ≤ M)
    (hB : ∀ l i : Fin d, CkB k M (Bent B l i)) :
    ∀ (idx : List (Fin d)) (F : Pos d → ℝ) (N : ℕ) (X : ℝ), idx.length ≤ N → N ≤ k → 0 ≤ X →
      CkB N X F → (∀ ξ : Pos d, R0 < ‖ξ‖ → F ξ = 0) →
      CkB (N - idx.length) (((d : ℝ) * 2 ^ k * M) ^ idx.length * X)
        (idx.foldl (fun F i => Tmap B i F) F) ∧
      (∀ ξ : Pos d, R0 < ‖ξ‖ → idx.foldl (fun F i => Tmap B i F) F ξ = 0) := by
  intro idx
  induction idx with
  | nil =>
    intro F N X _ _ _ hF hsupp
    refine ⟨?_, hsupp⟩
    simpa using hF
  | cons i idx ih =>
    intro F N X hlen hNk hX hF hsupp
    rw [List.length_cons] at hlen
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have hbd : (d : ℝ) * 2 ^ (n + 1) * M * X ≤ (d : ℝ) * 2 ^ k * M * X := by
      have h4 : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hNk
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg d)) hM) hX
    have hT : CkB n ((d : ℝ) * 2 ^ k * M * X) (Tmap B i F) :=
      (Tmap_bound B i F n M X hM hX (fun l => (hB l i).mono (by omega)) hF).le_bound hbd
    have hrec := ih (Tmap B i F) n ((d : ℝ) * 2 ^ k * M * X) (by omega) (by omega)
      (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (pow_nonneg (by norm_num) k)) hM) hX)
      hT (Tmap_support B i F R0 hsupp)
    have e1 : n + 1 - (idx.length + 1) = n - idx.length := by omega
    have e2 : ((d : ℝ) * 2 ^ k * M) ^ (idx.length + 1) * X =
        ((d : ℝ) * 2 ^ k * M) ^ idx.length * ((d : ℝ) * 2 ^ k * M * X) := by ring
    rw [List.length_cons, e1, e2, List.foldl_cons]
    exact ⟨hrec.1, hrec.2⟩

/-- **S-B3 `T_L1_bound`** (amended text; quantifier order: C depends on R0). -/
theorem T_L1_bound (k : ℕ) (_hk : k = 1 ∨ k = 2) :
    ∀ R0 : ℝ, 0 ≤ R0 → ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ K : ℝ, ∀ A : Pos d → ℝ,
      ∀ B : Pos d → (Pos d →L[ℝ] Pos d),
      CkB k K A → (∀ ξ : Pos d, R0 < ‖ξ‖ → A ξ = 0) → (∀ l i : Fin d, CkB k (K / r) (Bent B l i)) →
      ∀ idx : List (Fin d), idx.length = k →
        Integrable (idx.foldl (fun F i => Tmap B i F) A) ∧
        ∫⁻ ξ, ‖idx.foldl (fun F i => Tmap B i F) A ξ‖ₑ ≤
          ENNReal.ofReal ((((d : ℝ) * 2 ^ k) ^ k * (volume (closedBall (0 : Pos d) R0)).toReal) *
            (1 + K) ^ (k + 1) * r ^ (-(k : ℤ))) := by
  intro R0 hR0
  have hD : (0 : ℝ) ≤ ((d : ℝ) * 2 ^ k) ^ k :=
    pow_nonneg (mul_nonneg (Nat.cast_nonneg d) (pow_nonneg (by norm_num) k)) k
  refine ⟨((d : ℝ) * 2 ^ k) ^ k * (volume (closedBall (0 : Pos d) R0)).toReal,
    mul_nonneg hD ENNReal.toReal_nonneg, ?_⟩
  intro r hr K A B hA hAs hB idx hidx
  have hK : 0 ≤ K := le_trans (norm_nonneg _) (hA.2 0 (Nat.zero_le k) 0)
  have hM : 0 ≤ K / r := div_nonneg hK hr.le
  obtain ⟨hmainK, hsupp⟩ :=
    foldl_Tmap_bound R0 k B (K / r) hM hB idx A k K (by omega) le_rfl hK hA hAs
  rw [hidx, Nat.sub_self] at hmainK
  have hbound : ∀ ξ : Pos d, ‖idx.foldl (fun F i => Tmap B i F) A ξ‖ ≤
      ((d : ℝ) * 2 ^ k * (K / r)) ^ k * K := by
    intro ξ
    have h0 := hmainK.2 0 le_rfl ξ
    rwa [norm_iteratedFDeriv_zero] at h0
  have hX0 : (0 : ℝ) ≤ ((d : ℝ) * 2 ^ k * (K / r)) ^ k * K :=
    mul_nonneg (pow_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (pow_nonneg (by norm_num) k)) hM) k) hK
  have hlint : ∫⁻ ξ, ‖idx.foldl (fun F i => Tmap B i F) A ξ‖ₑ ≤
      ENNReal.ofReal (((d : ℝ) * 2 ^ k * (K / r)) ^ k * K) * volume (closedBall (0 : Pos d) R0) := by
    rw [← lintegral_indicator_const measurableSet_closedBall]
    refine lintegral_mono (fun ξ => ?_)
    by_cases hξ : ξ ∈ closedBall (0 : Pos d) R0
    · rw [Set.indicator_of_mem hξ, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hbound ξ)
    · have hξ' : R0 < ‖ξ‖ := not_le.1 (fun h => hξ (mem_closedBall_zero_iff.2 h))
      rw [Set.indicator_of_notMem hξ]
      simp [hsupp ξ hξ']
  have hconv : ENNReal.ofReal (((d : ℝ) * 2 ^ k * (K / r)) ^ k * K) * volume (closedBall (0 : Pos d) R0)
      = ENNReal.ofReal (((d : ℝ) * 2 ^ k * (K / r)) ^ k * K *
          (volume (closedBall (0 : Pos d) R0)).toReal) := by
    rw [ENNReal.ofReal_mul hX0, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  have key : (K / r) ^ k * K ≤ (1 + K) ^ (k + 1) * r ^ (-(k : ℤ)) := by
    have hz : r ^ (-(k : ℤ)) = (r⁻¹) ^ k := by rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hz, div_eq_mul_inv, mul_pow]
    have h1 : K ^ (k + 1) ≤ (1 + K) ^ (k + 1) := pow_le_pow_left₀ hK (by linarith) _
    have h2 : (0 : ℝ) ≤ (r⁻¹) ^ k := pow_nonneg (inv_nonneg.2 hr.le) _
    calc K ^ k * r⁻¹ ^ k * K = K ^ (k + 1) * r⁻¹ ^ k := by ring
      _ ≤ (1 + K) ^ (k + 1) * r⁻¹ ^ k := mul_le_mul_of_nonneg_right h1 h2
  have hV0 : (0 : ℝ) ≤ (volume (closedBall (0 : Pos d) R0)).toReal := ENNReal.toReal_nonneg
  have hineq : ((d : ℝ) * 2 ^ k * (K / r)) ^ k * K * (volume (closedBall (0 : Pos d) R0)).toReal ≤
      (((d : ℝ) * 2 ^ k) ^ k * (volume (closedBall (0 : Pos d) R0)).toReal) * (1 + K) ^ (k + 1) *
        r ^ (-(k : ℤ)) := by
    calc ((d : ℝ) * 2 ^ k * (K / r)) ^ k * K * (volume (closedBall (0 : Pos d) R0)).toReal
        = ((d : ℝ) * 2 ^ k) ^ k * ((K / r) ^ k * K) * (volume (closedBall (0 : Pos d) R0)).toReal := by
          rw [mul_pow]; ring
      _ ≤ ((d : ℝ) * 2 ^ k) ^ k * ((1 + K) ^ (k + 1) * r ^ (-(k : ℤ))) *
            (volume (closedBall (0 : Pos d) R0)).toReal :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left key hD) hV0
      _ = (((d : ℝ) * 2 ^ k) ^ k * (volume (closedBall (0 : Pos d) R0)).toReal) * (1 + K) ^ (k + 1) *
            r ^ (-(k : ℤ)) := by ring
  refine ⟨⟨hmainK.1.continuous.aestronglyMeasurable, ?_⟩, ?_⟩
  · exact lt_of_le_of_lt hlint (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top)
  · refine hlint.trans ?_
    rw [hconv]
    exact ENNReal.ofReal_le_ofReal hineq

end KineticRiesz.Impl.LaneN.Packet

end
