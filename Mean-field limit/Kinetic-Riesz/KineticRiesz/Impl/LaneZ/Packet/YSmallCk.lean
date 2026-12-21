module

public import KineticRiesz.Impl.LaneZ.Packet.YSmallCkStep
public import KineticRiesz.Impl.LaneN.Packet.Section0
public import KineticRiesz.Impl.LaneN.Packet.Section0c
public import KineticRiesz.Impl.LaneP.YSmallSupport

/-!
# lem:packet S-D2 `ysmall_Ck` (lane Z, Sonnet 5.5)

Source: l.7351-7372 (eq:Ysmall): for `1 ≤ k ≤ m-1`,
`D^k(Y_u - ξ - u w) = λ ∫_0^u (u-v) a(v) (DE_v(Y_v) D^k Y_v + R_{k,v}) dv`, `b_k ≤ C_k λ M/(s-δ) (1 + b_k)`; "taking `λ` small depending on `M`
and inducting gives `sup_u ‖Y_u - (ξ + u w)‖_{C^{m-1}} ≤ C_M λ`".  Plan: Workers/H/notes/P12_P16_SPLIT.txt (S-D2, Amendment 6 `state regularity`).

Statement (`ysmall_Ck`).  Fixed `d`, `m`, `s`, `δ < s`, `M` (the same hypothesis `δ < s` as S-D1).  There exist `λ₀ > 0` and `C ≥ 0`
(depending only on `d, m, s, δ, M`; in particular not on `u*`, `E`, `Y`) such that for `|λ| ≤ λ₀`, `u* < 1`, and
* `E_v` of class `C^{m-1}` with `‖D^j E_v‖ ≤ M (1-v)^(-δ)` for `j ≤ m-1`, `v ∈ [0, u*]`   (`CkB (m-1) (M (1-v)^(-δ)) (E v)`, Section 0),
* `Y_u(ξ, w)` satisfying the integral equation `Y_u = ξ + u w + λ ∫_0^u (u-v) (1-v)^(s-2) E_v(Y_v) dv` for every phase `(ξ, w)`,
* state regularity (qualitative, Amendment 6): `Y_v` of class `C^{m-1}` in the phase and the state derivatives of order `≤ m-1` of `E` (in space)
  and of `Y` (in the phase) jointly continuous in `(v, state)` on `[0, u*] × univ` (the class `JC` of `LaneD.JointCont`, finite order),
the conclusion holds for every `u ∈ [0, u*]`:  `CkBOn (m-1) (C |λ|) (Y_u - ξ - u w)` as a function of the phase `(ξ, w)` (Section 0c; `Phase d` carries the sup norm).

No uniform a-priori finiteness hypothesis on `b_k` is needed (the supremum over `u` is taken at each fixed phase, where it is finite by continuity on
the compact `[0, u*]`).  `ysmall_Ck_of_ode` takes the second-order system `Y'' = λ a(u) E_u(Y_u)`, `Y(0) = ξ`, `Y'(0) = w` instead of the integral equation, via lane P's staged `IE_of_ode`.
-/

set_option autoImplicit false

public section

open MeasureTheory intervalIntegral Set Filter Topology KineticRiesz KineticRiesz.Impl.LaneN.Packet

namespace KineticRiesz.Impl.LaneZ.Packet

/-- **S-D2 (`ysmall_Ck`).** -/
theorem ysmall_Ck (d m : ℕ) (s δ M : ℝ) (hδ : δ < s) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (lam ustar : ℝ), |lam| ≤ lam0 → ustar < 1 →
      ∀ (E : ℝ → Pos d → Pos d) (Y : ℝ → Phase d → Pos d),
        (∀ v ∈ Icc (0 : ℝ) ustar, CkB (m - 1) (M * (1 - v) ^ (-δ)) (E v)) →
        (∀ j : ℕ, j ≤ m - 1 → ContinuousOn (fun q : ℝ × Pos d => iteratedFDeriv ℝ j (E q.1) q.2)
          (Icc (0 : ℝ) ustar ×ˢ (univ : Set (Pos d)))) →
        (∀ v ∈ Icc (0 : ℝ) ustar, ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (Y v)) →
        (∀ j : ℕ, j ≤ m - 1 → ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ j (Y q.1) q.2)
          (Icc (0 : ℝ) ustar ×ˢ (univ : Set (Phase d)))) →
        (∀ p : Phase d, ∀ u ∈ Icc (0 : ℝ) ustar,
          Y u p = p.1 + u • p.2 +
            lam • ∫ v in (0 : ℝ)..u, (u - v) • ((1 - v) ^ (s - 2) • E v (Y v p))) →
        ∀ u ∈ Icc (0 : ℝ) ustar,
          CkBOn (m - 1) (C * |lam|) (fun p : Phase d => Y u p - p.1 - u • p.2) := by
  have hκ : 0 < s - δ := by linarith
  set N : ℕ := m - 1 with hN
  set Kmax : ℝ := ∑ i ∈ Finset.range (N + 1), ofpCard i with hKmax
  have hKmax0 : 0 ≤ Kmax := Finset.sum_nonneg (fun i _ => ofpCard_nonneg i)
  set a : ℝ := Kmax * |M| / (s - δ) with ha
  have ha0 : 0 ≤ a := div_nonneg (mul_nonneg hKmax0 (abs_nonneg _)) hκ.le
  have h3N : (1 : ℝ) ≤ 3 ^ N := one_le_pow₀ (by norm_num)
  have hT : 0 < 2 * 3 ^ N * (a + 1) := by positivity
  refine ⟨1 / (2 * 3 ^ N * (a + 1)), by positivity, 2 * 3 ^ N * a + |M| / (s - δ),
    by positivity, ?_⟩
  intro lam ustar hlam hu1 E Y hE hEc hYs hYc hIE u hu
  have hu0 : 0 ≤ ustar := hu.1.trans hu.2
  have hM : 0 ≤ M := M_nonneg_of hu0 hE
  have habs : |M| = M := abs_of_nonneg hM
  have hlamT : |lam| * (2 * 3 ^ N * (a + 1)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hlam hT.le
    rwa [one_div, inv_mul_cancel₀ hT.ne'] at this
  have hcard : ∀ k, k ≤ N → ofpCard k * M / (s - δ) ≤ a := by
    intro k hk
    have h1 : ofpCard k ≤ Kmax :=
      Finset.single_le_sum (f := fun i => ofpCard i) (fun i _ => ofpCard_nonneg i)
        (Finset.mem_range.2 (by omega))
    have h2 : ofpCard k * M ≤ Kmax * M := mul_le_mul_of_nonneg_right h1 hM
    calc ofpCard k * M / (s - δ) ≤ Kmax * M / (s - δ) := div_le_div_of_nonneg_right h2 hκ.le
      _ = a := by rw [ha, habs]
  have hsmall : ∀ k, 1 ≤ k → k ≤ N →
      2 * 3 ^ k * (|lam| * (ofpCard k * M / (s - δ))) ≤ 2 * 3 ^ N * a * |lam| := by
    intro k hk1 hkN
    have h3 : (3 : ℝ) ^ k ≤ 3 ^ N := pow_le_pow_right₀ (by norm_num) hkN
    have h4 : |lam| * (ofpCard k * M / (s - δ)) ≤ |lam| * a :=
      mul_le_mul_of_nonneg_left (hcard k hkN) (abs_nonneg _)
    have h5 : 0 ≤ |lam| * (ofpCard k * M / (s - δ)) :=
      mul_nonneg (abs_nonneg _) (div_nonneg (mul_nonneg (ofpCard_nonneg k) hM) hκ.le)
    calc 2 * 3 ^ k * (|lam| * (ofpCard k * M / (s - δ))) ≤ 2 * 3 ^ N * (|lam| * a) := by gcongr
      _ = 2 * 3 ^ N * a * |lam| := by ring
  have hsmall1 : ∀ k, 1 ≤ k → k ≤ N →
      2 * 3 ^ k * (|lam| * (ofpCard k * M / (s - δ))) ≤ 1 := by
    intro k hk1 hkN
    refine (hsmall k hk1 hkN).trans ?_
    calc 2 * 3 ^ N * a * |lam| ≤ 2 * 3 ^ N * (a + 1) * |lam| := by gcongr; linarith
      _ = |lam| * (2 * 3 ^ N * (a + 1)) := by ring
      _ ≤ 1 := hlamT
  have hall := Ck_all hδ hu0 hu1 E Y hE hEc hYs hYc hIE hsmall1
  unfold CkBOn
  refine ⟨contDiff_Zfun (hYs u hu), fun j hj q => ?_⟩
  show ‖iteratedFDeriv ℝ j (Zfun Y u) q‖ ≤ _
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · rw [norm_iteratedFDeriv_zero]
    have h0 := Z_zero_bound hδ hu1 E Y
      (fun v hv y => by
        have := (hE v hv).2 0 (Nat.zero_le _) y
        rwa [norm_iteratedFDeriv_zero] at this) hIE hu q
    refine h0.trans ?_
    have : M / (s - δ) ≤ 2 * 3 ^ N * a + |M| / (s - δ) := by
      have h1 : 0 ≤ 2 * 3 ^ N * a := by positivity
      rw [habs]; linarith
    calc |lam| * (M / (s - δ)) ≤ |lam| * (2 * 3 ^ N * a + |M| / (s - δ)) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = (2 * 3 ^ N * a + |M| / (s - δ)) * |lam| := by ring
  · refine (hall j hj1 hj u hu q).trans ?_
    refine (hsmall j hj1 hj).trans ?_
    have : 0 ≤ |M| / (s - δ) := div_nonneg (abs_nonneg _) hκ.le
    nlinarith [abs_nonneg lam]

/-- **S-D2 from the second-order system.** The same conclusion, with the integral equation replaced by the conformal system
`Y'' = λ a(u) E_u(Y_u)`, `Y(0) = ξ`, `Y'(0) = w` (`derivWithin` on `Icc 0 u*`, `Y(·, ξ, w)` of class `C²` there), through lane P's staged `IE_of_ode`. -/
theorem ysmall_Ck_of_ode (d m : ℕ) (s δ M : ℝ) (hδ : δ < s) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (lam ustar : ℝ), |lam| ≤ lam0 → ustar < 1 →
      ∀ (E : ℝ → Pos d → Pos d) (Y : ℝ → Phase d → Pos d),
        (∀ v ∈ Icc (0 : ℝ) ustar, CkB (m - 1) (M * (1 - v) ^ (-δ)) (E v)) →
        (∀ j : ℕ, j ≤ m - 1 → ContinuousOn (fun q : ℝ × Pos d => iteratedFDeriv ℝ j (E q.1) q.2)
          (Icc (0 : ℝ) ustar ×ˢ (univ : Set (Pos d)))) →
        (∀ v ∈ Icc (0 : ℝ) ustar, ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (Y v)) →
        (∀ j : ℕ, j ≤ m - 1 → ContinuousOn (fun q : ℝ × Phase d => iteratedFDeriv ℝ j (Y q.1) q.2)
          (Icc (0 : ℝ) ustar ×ˢ (univ : Set (Phase d)))) →
        (∀ p : Phase d, ContDiffOn ℝ 2 (fun u => Y u p) (Icc (0 : ℝ) ustar) ∧ Y 0 p = p.1 ∧
          derivWithin (fun u => Y u p) (Icc (0 : ℝ) ustar) 0 = p.2 ∧
          ∀ u ∈ Icc (0 : ℝ) ustar,
            derivWithin (derivWithin (fun u => Y u p) (Icc (0 : ℝ) ustar)) (Icc (0 : ℝ) ustar) u =
              lam • ((1 - u) ^ (s - 2) • E u (Y u p))) →
        ∀ u ∈ Icc (0 : ℝ) ustar,
          CkBOn (m - 1) (C * |lam|) (fun p : Phase d => Y u p - p.1 - u • p.2) := by
  obtain ⟨lam0, h0, C, hC, H⟩ := ysmall_Ck d m s δ M hδ
  refine ⟨lam0, h0, C, hC, fun lam ustar hlam hu1 E Y hE hEc hYs hYc hode u hu => ?_⟩
  refine H lam ustar hlam hu1 E Y hE hEc hYs hYc (fun p => ?_) u hu
  exact KineticRiesz.Impl.LaneP.YSmallSupport.IE_of_ode (s := s) (lam := lam) (ustar := ustar) E
    (fun u => Y u p) p.1 p.2 (hode p).1 (hode p).2.1 (hode p).2.2.1 (hode p).2.2.2

end KineticRiesz.Impl.LaneZ.Packet
