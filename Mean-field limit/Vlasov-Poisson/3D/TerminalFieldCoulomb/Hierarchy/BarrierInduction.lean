import Mathlib
import TerminalFieldCoulomb.Hierarchy.BarrierCompare
import TerminalFieldCoulomb.Hierarchy.NormAbsorb

/-!
# Barrier comparison and descending induction, integrated form (nodes `cmp_barrier`,
`lem_comparison`, the corresponding source passage, the corresponding source passage)

The weighted `L^q` identity is consumed in time-integrated form: `N_k(s) = N_k(0) + ∫₀ˢ g_k`
with `g_k = qR_k` only interval integrable, and an a.e. bound
`g_k ≤ q M_k^{q−1}·[right side of eq:normineq]`, `M_k = N_k^{1/q}` (`rhs_le_absorbed` turns the
output of `lq_rhs_le` into this form). No differentiability of `M_k` and no positivity of `N_k`
is needed: the bound is only used where `M_k` exceeds its barrier.

* `barB`, `barU`, `barPhi`: `B(s) = 2max(C₀,1)e^{(C+2)s}`, `U(s) = U₀ exp(C_*N∫₀ˢD(κ+b))`,
  `Φ_k = U B^k ρ_k`.
* `rpow_step_algebra`, `level_step_integrated`: one level of the comparison on `N_k = M_k^q`.
* `barrier_descending`: the descending induction from `N`.
* `eq_barrier_of_integrated`: eq:barrier, `M_k ≤ 2e^{16R} B_*^k exp(C_*N∫₀ˢD(κ+b))`.
* `ordWeight_succ_le`, `eq_ordinary_of_integrated`: eq:ordinary, `M_k ≤ 2B_*^k(1+2R/k)^{8k}`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Filter Topology MeasureTheory

/-- The level ratio `B(s) = 2 max(C₀, 1) e^{(C+2)s}` of the barrier (the corresponding source passage). -/
noncomputable def barB (C0 C s : ℝ) : ℝ := 2 * max C0 1 * Real.exp ((C + 2) * s)

/-- The barrier prefactor `U(s) = U₀ exp(C_* N ∫₀ˢ g)` (the corresponding source passage, `U₀ = 2e^{16R}`, `g = D(κ + b)`). -/
noncomputable def barU (U0 Cs : ℝ) (N : ℕ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  U0 * Real.exp (Cs * N * ∫ u in (0 : ℝ)..s, g u)

theorem barB_pos (C0 C s : ℝ) : 0 < barB C0 C s := by
  unfold barB; have : 0 < max C0 1 := lt_max_of_lt_right one_pos; positivity

theorem barB_mono {C0 C : ℝ} (hC : 0 ≤ C) {s s' : ℝ} (h : s ≤ s') : barB C0 C s ≤ barB C0 C s' := by
  unfold barB
  have : 0 < max C0 1 := lt_max_of_lt_right one_pos
  gcongr

theorem le_barB_zero (C0 C : ℝ) : C0 ≤ barB C0 C 0 := by
  unfold barB; simp only [mul_zero, Real.exp_zero, mul_one]
  have := le_max_left C0 1; have := le_max_right C0 1; linarith

theorem hasDerivAt_barB (C0 C s : ℝ) : HasDerivAt (barB C0 C) (barB C0 C s * (C + 2)) s := by
  have h : HasDerivAt (fun s => (C + 2) * s) (C + 2) s := by
    simpa using (hasDerivAt_id s).const_mul (C + 2)
  exact (h.exp.const_mul (2 * max C0 1)).congr_deriv (by unfold barB; ring)

theorem barU_pos {U0 : ℝ} (hU0 : 0 < U0) (Cs : ℝ) (N : ℕ) (g : ℝ → ℝ) (s : ℝ) :
    0 < barU U0 Cs N g s := by unfold barU; positivity

theorem hasDerivAt_barU (U0 Cs : ℝ) (N : ℕ) {g : ℝ → ℝ} (hg : Continuous g) (s : ℝ) :
    HasDerivAt (barU U0 Cs N g) (barU U0 Cs N g s * (Cs * N * g s)) s := by
  have h := ((hg.integral_hasStrictDerivAt 0 s).hasDerivAt.const_mul (Cs * N)).exp.const_mul U0
  exact h.congr_deriv (by unfold barU; ring)

/-- The level-`k` barrier `Φ_k = U B^k ρ_k`. -/
noncomputable def barPhi (U0 Cs C0 C : ℝ) (N : ℕ) (g : ℝ → ℝ) (ρ : ℕ → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  barU U0 Cs N g s * barB C0 C s ^ k * ρ k

theorem hasDerivAt_barPhi (U0 Cs C0 C : ℝ) (N : ℕ) {g : ℝ → ℝ} (hg : Continuous g) (ρ : ℕ → ℝ)
    (k : ℕ) (s : ℝ) :
    HasDerivAt (barPhi U0 Cs C0 C N g ρ k)
      (barPhi U0 Cs C0 C N g ρ k s * (Cs * N * g s) +
        barPhi U0 Cs C0 C N g ρ k s * (k * (C + 2))) s := by
  have h := (((hasDerivAt_barU U0 Cs N hg s).mul ((hasDerivAt_barB C0 C s).pow k)).mul_const (ρ k))
  refine h.congr_deriv ?_
  simp only [barPhi, Pi.pow_apply]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp; ring
  · have : barB C0 C s ^ (k - 1) * barB C0 C s = barB C0 C s ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have e : (k : ℝ) * barB C0 C s ^ (k - 1) * (barB C0 C s * (C + 2)) =
        k * (C + 2) * barB C0 C s ^ k := by rw [← this]; ring
    rw [e]; ring

/-- The `q`-th power algebra (the corresponding source passage read on `N = M^q`): with `0 < Φ < M`, `q ≥ 1`, `λ ≥ 0`,
`G ≤ q M^{q−1} R` and `R − Φλ ≤ c(M − Φ)` (`c ≥ 0`) give
`G − qΦ^{q−1}Φλ ≤ q(c + λ)(M^q − Φ^q)`. -/
theorem rpow_step_algebra {M Φ q lam c G R : ℝ} (hΦ : 0 < Φ) (hlt : Φ < M) (hq : 1 ≤ q)
    (hlam : 0 ≤ lam) (hc : 0 ≤ c) (hG : G ≤ q * M ^ (q - 1) * R)
    (hR : R - Φ * lam ≤ c * (M - Φ)) :
    G - q * Φ ^ (q - 1) * (Φ * lam) ≤ q * (c + lam) * (M ^ q - Φ ^ q) := by
  have hM : 0 < M := hΦ.trans hlt
  have eM : M ^ q = M * M ^ (q - 1) := by
    conv_lhs => rw [show q = 1 + (q - 1) by ring]
    rw [Real.rpow_add hM, Real.rpow_one]
  have eΦ : Φ ^ q = Φ * Φ ^ (q - 1) := by
    conv_lhs => rw [show q = 1 + (q - 1) by ring]
    rw [Real.rpow_add hΦ, Real.rpow_one]
  have hmon : Φ ^ (q - 1) ≤ M ^ (q - 1) :=
    Real.rpow_le_rpow hΦ.le hlt.le (by linarith)
  have hM1 : 0 ≤ M ^ (q - 1) := Real.rpow_nonneg hM.le _
  have hR' : R ≤ Φ * lam + c * (M - Φ) := by linarith
  have h1 := mul_le_mul_of_nonneg_left hR' (by positivity : 0 ≤ q * M ^ (q - 1))
  rw [eM, eΦ]
  have a1 : M ^ (q - 1) * (M - Φ) ≤ M * M ^ (q - 1) - Φ * Φ ^ (q - 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hmon hΦ.le]
  have a2 : Φ * M ^ (q - 1) - Φ * Φ ^ (q - 1) ≤ M * M ^ (q - 1) - Φ * Φ ^ (q - 1) := by
    nlinarith [mul_le_mul_of_nonneg_right hlt.le hM1]
  have hq0 : 0 ≤ q := by linarith
  have b1 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ q * c)
  have b2 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ q * lam)
  nlinarith

/-- **One level of the barrier comparison, integrated form** (the corresponding source passage). `N_k = ∫(P_kH_k)^q` is
continuous on `[0, t]` with `N_k(s) = N_k(0) + ∫₀ˢ g_k` (`g_k = qR` only interval integrable), and
for a.e. `u ∈ (0, t]` with `N_k(u) > 0` the absorbed identity gives
`g_k ≤ q M_k^{q−1}·[eq:normineq right side]`, `M_k = N_k^{1/q}`. If the next two levels obey
`M_{k+1} ≤ Φ_k Y`, `M_{k+2} ≤ Φ_k Y²` (`Y = B r`), the smallness conditions hold, and
`N_k(0) ≤ Φ_k(0)^q`, then `N_k ≤ Φ_k^q`, i.e. `M_k ≤ Φ_k = U B^k ρ_k`, on `[0, t]`. -/
theorem level_step_integrated {q t T C Q κ Cs U0 C0 r : ℝ} {NN k : ℕ} {Nk gk M1 M2 : ℝ → ℝ}
    {D A1 b : ℝ → ℝ} {ρ : ℕ → ℝ} (hq : 1 ≤ q) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hκ : 0 ≤ κ)
    (hCs0 : 0 ≤ Cs) (hU0 : 0 < U0) (hr : 0 ≤ r) (hρ : 0 < ρ k) (htT : t ≤ T)
    (hD : Continuous D) (hb : Continuous b) (hD0 : ∀ s, 0 ≤ D s) (hb0 : ∀ s, 0 ≤ b s)
    (hA0 : ∀ s ∈ Icc 0 t, 0 ≤ A1 s) (hNc : ContinuousOn Nk (Icc 0 t))
    (hgi : IntervalIntegrable gk volume 0 t)
    (hrep : ∀ s ∈ Icc 0 t, Nk s = Nk 0 + ∫ u in (0 : ℝ)..s, gk u)
    (hbd : ∀ᵐ u, u ∈ Ioc 0 t → 0 < Nk u → gk u ≤ q * (Nk u ^ (1 / q)) ^ (q - 1) *
      (C * k * Nk u ^ (1 / q) + C * k * Q * κ ^ 2 * M1 u ^ 2 / Nk u ^ (1 / q) +
        C * k * κ * A1 u * M1 u + C * NN * D u * (κ * M2 u + b u * M1 u)))
    (hM1 : ∀ s ∈ Icc 0 t, 0 ≤ M1 s ∧
      M1 s ≤ barPhi U0 Cs C0 C NN (fun u => D u * (κ + b u)) ρ k s * (barB C0 C s * r))
    (hM2 : ∀ s ∈ Icc 0 t,
      M2 s ≤ barPhi U0 Cs C0 C NN (fun u => D u * (κ + b u)) ρ k s * (barB C0 C s * r) ^ 2)
    (hinit : Nk 0 ≤ barPhi U0 Cs C0 C NN (fun u => D u * (κ + b u)) ρ k 0 ^ q)
    (hsmall : ∀ s ∈ Icc 0 t,
      C * Q * κ ^ 2 * (barB C0 C T * r) ^ 2 + C * κ * A1 s * (barB C0 C T * r) ≤ 1)
    (hCs : ∀ s, C * (barB C0 C T * r + (barB C0 C T * r) ^ 2) * D s ≤ Cs * D s) :
    ∀ s ∈ Icc 0 t, Nk s ≤ barPhi U0 Cs C0 C NN (fun u => D u * (κ + b u)) ρ k s ^ q := by
  set g : ℝ → ℝ := fun u => D u * (κ + b u) with hgdef
  have hgc : Continuous g := hD.mul (continuous_const.add hb)
  set Φ := barPhi U0 Cs C0 C NN g ρ k with hΦdef
  have hΦpos : ∀ s, 0 < Φ s := fun s =>
    mul_pos (mul_pos (barU_pos hU0 _ _ _ _) (pow_pos (barB_pos _ _ _) _)) hρ
  have hΦd := hasDerivAt_barPhi U0 Cs C0 C NN hgc ρ k
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun s => (hΦd s).continuousAt
  set lam : ℝ → ℝ := fun s => Cs * NN * g s + k * (C + 2) with hlam
  set F' : ℝ → ℝ := fun s => (Φ s * (Cs * NN * g s) + Φ s * (k * (C + 2))) * q *
    Φ s ^ (q - 1) with hF'
  have hFd : ∀ s, HasDerivAt (fun s => Φ s ^ q) (F' s) s := fun s =>
    (hΦd s).rpow_const (Or.inl (hΦpos s).ne')
  have hF'c : Continuous F' :=
    (((hΦc.mul (continuous_const.mul hgc)).add (hΦc.mul continuous_const)).mul
      continuous_const).mul (hΦc.rpow_const fun x => Or.inl (hΦpos x).ne')
  -- bound on λ over [0, t]
  obtain ⟨Λg, hΛg⟩ := isCompact_Icc.exists_bound_of_continuousOn (hgc.continuousOn (s := Icc 0 t))
  set Λ : ℝ := Cs * NN * Λg + k * (C + 2)
  have hlamΛ : ∀ s ∈ Icc 0 t, lam s ≤ Λ := fun s hs => by
    have := (le_abs_self _).trans (hΛg s hs)
    simp only [hlam]
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ Cs * NN)
    linarith
  have hlam0 : ∀ s, 0 ≤ lam s := fun s => by
    have : 0 ≤ g s := mul_nonneg (hD0 s) (add_nonneg hκ (hb0 s))
    simp only [hlam]; positivity
  set L : ℝ := q * (C * k + Λ)
  have hFint : ∀ s ∈ Icc 0 t, Φ s ^ q = Φ 0 ^ q + ∫ u in (0 : ℝ)..s, F' u := fun s _ => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hFd x)
      (hF'c.intervalIntegrable _ _)]
    ring
  refine le_of_integral_sub_le (k := fun u => gk u - F' u) (L := L) hNc
    (hΦc.rpow_const fun x => Or.inl (hΦpos x).ne').continuousOn
    (hgi.sub (hF'c.intervalIntegrable _ _)) (fun s hs => ?_) hinit ?_
  · have hgis : IntervalIntegrable gk volume 0 s :=
      hgi.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le (hs.1.trans hs.2)]; exact ⟨hs.1, hs.2⟩))
    rw [intervalIntegral.integral_sub hgis (hF'c.intervalIntegrable _ _), hrep s hs, hFint s hs]
    ring
  · filter_upwards [hbd] with u hu huI hlt
    have hu0 : u ∈ Icc 0 t := ⟨huI.1.le, huI.2⟩
    have hN0 : 0 < Nk u := (Real.rpow_pos_of_pos (hΦpos u) q).trans hlt
    set M := Nk u ^ (1 / q) with hMdef
    have hq0 : 0 < q := by linarith
    have hMq : M ^ q = Nk u := by
      rw [hMdef, ← Real.rpow_mul hN0.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
    have hΦM : Φ u < M := by
      have := Real.rpow_lt_rpow (Real.rpow_nonneg (hΦpos u).le q) hlt (by positivity : 0 < 1 / q)
      rwa [← Real.rpow_mul (hΦpos u).le, mul_one_div_cancel hq0.ne', Real.rpow_one] at this
    have hBT : barB C0 C u * r ≤ barB C0 C T * r :=
      mul_le_mul_of_nonneg_right (barB_mono hC (huI.2.trans htT)) hr
    have halg := barrier_algebra (Mk := M) (Mk1 := M1 u) (Mk2 := M2 u) (kk := k) (NN := NN)
      (Cs := Cs) (hΦpos u) hΦM (hM1 u hu0).1 (hM1 u hu0).2 (hM2 u hu0)
      (mul_nonneg (barB_pos _ _ _).le hr) hBT hC (Nat.cast_nonneg _) hQ hκ (hA0 u hu0)
      (Nat.cast_nonneg _) (hD0 u) (hb0 u) (hsmall u hu0) (hCs u)
    have hstep := rpow_step_algebra (hΦpos u) hΦM hq (hlam0 u)
      (by positivity : 0 ≤ C * k) (hu huI hN0) (R := C * k * M + C * k * Q * κ ^ 2 * M1 u ^ 2 / M +
        C * k * κ * A1 u * M1 u + C * NN * D u * (κ * M2 u + b u * M1 u))
      (by simp only [hlam, hgdef]; linarith)
    rw [hMq] at hstep
    have hpos' : 0 ≤ Nk u - Φ u ^ q := by linarith
    have hcl : q * (C * k + lam u) ≤ L :=
      mul_le_mul_of_nonneg_left (by linarith [hlamΛ u hu0]) hq0.le
    have e : F' u = q * Φ u ^ (q - 1) * (Φ u * lam u) := by simp only [hF', hlam]; ring
    show gk u - F' u ≤ L * (Nk u - Φ u ^ q)
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hcl hpos']

theorem barPhi_succ_le {U0 Cs C0 C r : ℝ} {N : ℕ} {g : ℝ → ℝ} {ρ : ℕ → ℝ} (hU0 : 0 < U0)
    (hρ : ∀ j, ρ (j + 1) ≤ r * ρ j) (k : ℕ) (s : ℝ) :
    barPhi U0 Cs C0 C N g ρ (k + 1) s ≤ barPhi U0 Cs C0 C N g ρ k s * (barB C0 C s * r) := by
  unfold barPhi
  have h0 : 0 ≤ barU U0 Cs N g s * barB C0 C s ^ (k + 1) :=
    (mul_pos (barU_pos hU0 _ _ _ _) (pow_pos (barB_pos _ _ _) _)).le
  calc barU U0 Cs N g s * barB C0 C s ^ (k + 1) * ρ (k + 1)
      ≤ barU U0 Cs N g s * barB C0 C s ^ (k + 1) * (r * ρ k) := mul_le_mul_of_nonneg_left (hρ k) h0
    _ = _ := by ring

/-- **Descending induction** (the corresponding source passage, "Descending induction from `N` proves the bound"): the
level steps of `level_step_integrated` for `k₀ ≤ k ≤ N`, with vanishing levels above `N`, give
`M_k = N_k^{1/q} ≤ Φ_k = U B^k ρ_k` on `[0, t]` for every `k₀ ≤ k ≤ N`. -/
theorem barrier_descending {q t T C Q κ Cs U0 C0 r : ℝ} {N k0 : ℕ} {Nf g : ℕ → ℝ → ℝ}
    {D A1 b : ℝ → ℝ} {ρ : ℕ → ℝ} (hq : 1 ≤ q) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hκ : 0 ≤ κ)
    (hCs0 : 0 ≤ Cs) (hU0 : 0 < U0) (hr : 0 ≤ r) (hρ0 : ∀ j, 0 < ρ j)
    (hρ : ∀ j, ρ (j + 1) ≤ r * ρ j) (htT : t ≤ T)
    (hD : Continuous D) (hb : Continuous b) (hD0 : ∀ s, 0 ≤ D s) (hb0 : ∀ s, 0 ≤ b s)
    (hA0 : ∀ s ∈ Icc 0 t, 0 ≤ A1 s)
    (hnn : ∀ j, ∀ s ∈ Icc 0 t, 0 ≤ Nf j s) (htop : ∀ j, N < j → ∀ s ∈ Icc 0 t, Nf j s = 0)
    (hNc : ∀ k, k0 ≤ k → k ≤ N → ContinuousOn (Nf k) (Icc 0 t))
    (hgi : ∀ k, k0 ≤ k → k ≤ N → IntervalIntegrable (g k) volume 0 t)
    (hrep : ∀ k, k0 ≤ k → k ≤ N → ∀ s ∈ Icc 0 t, Nf k s = Nf k 0 + ∫ u in (0 : ℝ)..s, g k u)
    (hbd : ∀ k, k0 ≤ k → k ≤ N → ∀ᵐ u, u ∈ Ioc 0 t → 0 < Nf k u →
      g k u ≤ q * (Nf k u ^ (1 / q)) ^ (q - 1) *
        (C * k * Nf k u ^ (1 / q) + C * k * Q * κ ^ 2 * (Nf (k + 1) u ^ (1 / q)) ^ 2 /
          Nf k u ^ (1 / q) + C * k * κ * A1 u * Nf (k + 1) u ^ (1 / q) +
          C * N * D u * (κ * Nf (k + 2) u ^ (1 / q) + b u * Nf (k + 1) u ^ (1 / q))))
    (hinit : ∀ k, k0 ≤ k → k ≤ N →
      Nf k 0 ≤ barPhi U0 Cs C0 C N (fun u => D u * (κ + b u)) ρ k 0 ^ q)
    (hsmall : ∀ s ∈ Icc 0 t,
      C * Q * κ ^ 2 * (barB C0 C T * r) ^ 2 + C * κ * A1 s * (barB C0 C T * r) ≤ 1)
    (hCs : ∀ s, C * (barB C0 C T * r + (barB C0 C T * r) ^ 2) * D s ≤ Cs * D s) :
    ∀ k, k0 ≤ k → k ≤ N → ∀ s ∈ Icc 0 t,
      Nf k s ^ (1 / q) ≤ barPhi U0 Cs C0 C N (fun u => D u * (κ + b u)) ρ k s := by
  set Φ := barPhi U0 Cs C0 C N (fun u => D u * (κ + b u)) ρ with hΦdef
  have hq0 : 0 < q := by linarith
  have hΦpos : ∀ j s, 0 < Φ j s := fun j s =>
    mul_pos (mul_pos (barU_pos hU0 _ _ _ _) (pow_pos (barB_pos _ _ _) _)) (hρ0 j)
  have hroot : ∀ j, ∀ s ∈ Icc 0 t, Nf j s ≤ Φ j s ^ q → Nf j s ^ (1 / q) ≤ Φ j s := by
    intro j s hs h
    have := Real.rpow_le_rpow (hnn j s hs) h (by positivity : 0 ≤ 1 / q)
    rwa [← Real.rpow_mul (hΦpos j s).le, mul_one_div_cancel hq0.ne', Real.rpow_one] at this
  have Q : ∀ d : ℕ, ∀ j, N + 1 ≤ j + d → k0 ≤ j → ∀ s ∈ Icc 0 t, Nf j s ^ (1 / q) ≤ Φ j s := by
    intro d
    induction d with
    | zero =>
      intro j hj _ s hs
      rw [htop j (by omega) s hs, Real.zero_rpow (by positivity)]
      exact (hΦpos j s).le
    | succ d ih =>
      intro j hj hk0 s hs
      by_cases hjd : N + 1 ≤ j + d
      · exact ih j hjd hk0 s hs
      · have hjN : j ≤ N := by omega
        have h1 := ih (j + 1) (by omega) (by omega)
        have h2 := ih (j + 2) (by omega) (by omega)
        refine hroot j s hs (level_step_integrated (k := j) (NN := N) (M1 := fun u =>
          Nf (j + 1) u ^ (1 / q)) (M2 := fun u => Nf (j + 2) u ^ (1 / q)) hq hC hQ hκ hCs0 hU0
          hr (hρ0 j) htT hD hb hD0 hb0 hA0 (hNc j hk0 hjN) (hgi j hk0 hjN) (hrep j hk0 hjN)
          (hbd j hk0 hjN) (fun u hu => ⟨Real.rpow_nonneg (hnn _ u hu) _,
            (h1 u hu).trans (barPhi_succ_le hU0 hρ j u)⟩) (fun u hu => ?_)
          (hinit j hk0 hjN) hsmall hCs s hs)
        have hB : 0 ≤ barB C0 C u * r := mul_nonneg (barB_pos _ _ _).le hr
        calc Nf (j + 2) u ^ (1 / q) ≤ Φ (j + 2) u := h2 u hu
          _ ≤ Φ (j + 1) u * (barB C0 C u * r) := barPhi_succ_le hU0 hρ (j + 1) u
          _ ≤ Φ j u * (barB C0 C u * r) * (barB C0 C u * r) :=
              mul_le_mul_of_nonneg_right (barPhi_succ_le hU0 hρ j u) hB
          _ = Φ j u * (barB C0 C u * r) ^ 2 := by ring
  exact fun k hk hkN s hs => Q (N + 1) k (by omega) hk s hs

/-- **eq:barrier, deterministic layer** (the corresponding source passage, the corresponding source passage): for levels `0 ≤ k ≤ N` with the
integrated `L^q` identities and absorbed bounds of `barrier_descending`, `M_k(0) ≤ 2C₀^k e^{16R}`
(eq:initialbound), `C(q/ν)κ²B_*² + Cκ A₁ B_* ≤ 1` and `C(B_* + B_*²) ≤ C_*`, with
`B_* = B(T) = 2 max(C₀,1) e^{(C+2)T}`:
`M_k(s) ≤ 2e^{16R} B_*^k exp(C_* N ∫₀ˢ D(κ + b))` on `[0, t]`. -/
theorem eq_barrier_of_integrated {q t T C Q κ Cs C0 R : ℝ} {N : ℕ} {Nf g : ℕ → ℝ → ℝ}
    {D A1 b : ℝ → ℝ} (hq : 1 ≤ q) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hκ : 0 ≤ κ) (hC0 : 0 ≤ C0)
    (hCs0 : 0 ≤ Cs) (ht : 0 ≤ t) (htT : t ≤ T)
    (hD : Continuous D) (hb : Continuous b) (hD0 : ∀ s, 0 ≤ D s) (hb0 : ∀ s, 0 ≤ b s)
    (hA0 : ∀ s ∈ Icc 0 t, 0 ≤ A1 s)
    (hnn : ∀ j, ∀ s ∈ Icc 0 t, 0 ≤ Nf j s) (htop : ∀ j, N < j → ∀ s ∈ Icc 0 t, Nf j s = 0)
    (hNc : ∀ k ≤ N, ContinuousOn (Nf k) (Icc 0 t))
    (hgi : ∀ k ≤ N, IntervalIntegrable (g k) volume 0 t)
    (hrep : ∀ k ≤ N, ∀ s ∈ Icc 0 t, Nf k s = Nf k 0 + ∫ u in (0 : ℝ)..s, g k u)
    (hbd : ∀ k ≤ N, ∀ᵐ u, u ∈ Ioc 0 t → 0 < Nf k u →
      g k u ≤ q * (Nf k u ^ (1 / q)) ^ (q - 1) *
        (C * k * Nf k u ^ (1 / q) + C * k * Q * κ ^ 2 * (Nf (k + 1) u ^ (1 / q)) ^ 2 /
          Nf k u ^ (1 / q) + C * k * κ * A1 u * Nf (k + 1) u ^ (1 / q) +
          C * N * D u * (κ * Nf (k + 2) u ^ (1 / q) + b u * Nf (k + 1) u ^ (1 / q))))
    (hinit : ∀ k ≤ N, Nf k 0 ^ (1 / q) ≤ 2 * C0 ^ k * Real.exp (16 * R))
    (hsmall : ∀ s ∈ Icc 0 t,
      C * Q * κ ^ 2 * barB C0 C T ^ 2 + C * κ * A1 s * barB C0 C T ≤ 1)
    (hCs : C * (barB C0 C T + barB C0 C T ^ 2) ≤ Cs) :
    ∀ k ≤ N, ∀ s ∈ Icc 0 t, Nf k s ^ (1 / q) ≤
      2 * Real.exp (16 * R) * barB C0 C T ^ k *
        Real.exp (Cs * N * ∫ u in (0 : ℝ)..s, D u * (κ + b u)) := by
  have hq0 : 0 < q := by linarith
  have hU0 : (0 : ℝ) < 2 * Real.exp (16 * R) := by positivity
  have h := barrier_descending (k0 := 0) (r := 1) (ρ := fun _ => 1) (U0 := 2 * Real.exp (16 * R))
    (Cs := Cs) (C0 := C0) (T := T) hq hC hQ hκ hCs0 hU0 zero_le_one (fun _ => one_pos)
    (fun _ => by simp) htT hD hb hD0 hb0 hA0 hnn htop (fun k _ hk => hNc k hk)
    (fun k _ hk => hgi k hk) (fun k _ hk => hrep k hk) (fun k _ hk => hbd k hk)
    (fun k _ hk => ?_) (fun s hs => by simpa using hsmall s hs)
    (fun s => by simpa using mul_le_mul_of_nonneg_right hCs (hD0 s))
  · intro k hk s hs
    refine (h k (Nat.zero_le _) hk s hs).trans ?_
    unfold barPhi barU
    have hB : barB C0 C s ^ k ≤ barB C0 C T ^ k :=
      pow_le_pow_left₀ (barB_pos _ _ _).le (barB_mono hC (hs.2.trans htT)) k
    have := mul_le_mul_of_nonneg_left hB
      (by positivity : 0 ≤ 2 * Real.exp (16 * R) *
        Real.exp (Cs * N * ∫ u in (0 : ℝ)..s, D u * (κ + b u)))
    nlinarith
  · -- the initial bound
    have h0 : 0 ≤ Nf k 0 := hnn k 0 ⟨le_rfl, ht⟩
    have hΦ0 : barPhi (2 * Real.exp (16 * R)) Cs C0 C N (fun u => D u * (κ + b u))
        (fun _ => 1) k 0 = 2 * Real.exp (16 * R) * barB C0 C 0 ^ k := by
      simp [barPhi, barU]
    rw [hΦ0]
    have hle : Nf k 0 ^ (1 / q) ≤ 2 * Real.exp (16 * R) * barB C0 C 0 ^ k := by
      refine (hinit k hk).trans ?_
      have := pow_le_pow_left₀ hC0 (le_barB_zero C0 C) k
      nlinarith [Real.exp_pos (16 * R)]
    have := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hle hq0.le
    rwa [← Real.rpow_mul h0, one_div_mul_cancel hq0.ne', Real.rpow_one] at this

/-- `ρ_k = (1 + 2R/k)^{8k}` (with `ρ_0 = 1`). -/
noncomputable def ordWeight (R : ℝ) (k : ℕ) : ℝ := (1 + 2 * R / k) ^ (8 * k)

theorem ordWeight_pos {R : ℝ} (hR : 0 ≤ R) (k : ℕ) : 0 < ordWeight R k := by
  unfold ordWeight; positivity

/-- the corresponding source passage: "The ratio of consecutive factors `(1+2R/k)^{8k}` is at most `(1+2R)^8`". -/
theorem ordWeight_succ_le {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    ordWeight R (k + 1) ≤ (1 + 2 * R) ^ 8 * ordWeight R k := by
  unfold ordWeight
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have ha1 : 1 ≤ 1 + 2 * R / ((k + 1 : ℕ) : ℝ) := by
      have : 0 ≤ 2 * R / ((k + 1 : ℕ) : ℝ) := by positivity
      linarith
    have hac : 1 + 2 * R / ((k + 1 : ℕ) : ℝ) ≤ 1 + 2 * R / k := by
      have : 2 * R / ((k + 1 : ℕ) : ℝ) ≤ 2 * R / k :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by push_cast; linarith)
      linarith
    have haR : 1 + 2 * R / ((k + 1 : ℕ) : ℝ) ≤ 1 + 2 * R := by
      have : 2 * R / ((k + 1 : ℕ) : ℝ) ≤ 2 * R :=
        div_le_self (by positivity) (by push_cast; linarith)
      linarith
    rw [show 8 * (k + 1) = 8 * k + 8 by ring, pow_add]
    have h1 := pow_le_pow_left₀ (by linarith) hac (8 * k)
    have h2 := pow_le_pow_left₀ (by linarith) haR 8
    calc (1 + 2 * R / ((k + 1 : ℕ) : ℝ)) ^ (8 * k) * (1 + 2 * R / ((k + 1 : ℕ) : ℝ)) ^ 8
        ≤ (1 + 2 * R / k) ^ (8 * k) * (1 + 2 * R) ^ 8 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring

/-- **eq:ordinary, deterministic layer** (the corresponding source passage, the corresponding source passage, `w = 1`): with only the diagonal term and
the `M_{k+1}²/M_k` term in eq:normineq, `M_k(0) ≤ 2C₀^k(1+2R/k)^{8k}` and
`C(q/ν)κ²B_*²(1+2R)^{16} ≤ 1`, `M_k(s) ≤ 2B_*^k(1+2R/k)^{8k}` for `1 ≤ k ≤ N` on `[0, t]`. -/
theorem eq_ordinary_of_integrated {q t T C Q κ C0 R : ℝ} {N : ℕ} {Nf g : ℕ → ℝ → ℝ}
    (hq : 1 ≤ q) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hκ : 0 ≤ κ) (hC0 : 0 ≤ C0) (hR : 0 ≤ R)
    (ht : 0 ≤ t) (htT : t ≤ T)
    (hnn : ∀ j, ∀ s ∈ Icc 0 t, 0 ≤ Nf j s) (htop : ∀ j, N < j → ∀ s ∈ Icc 0 t, Nf j s = 0)
    (hNc : ∀ k, 1 ≤ k → k ≤ N → ContinuousOn (Nf k) (Icc 0 t))
    (hgi : ∀ k, 1 ≤ k → k ≤ N → IntervalIntegrable (g k) volume 0 t)
    (hrep : ∀ k, 1 ≤ k → k ≤ N → ∀ s ∈ Icc 0 t, Nf k s = Nf k 0 + ∫ u in (0 : ℝ)..s, g k u)
    (hbd : ∀ k, 1 ≤ k → k ≤ N → ∀ᵐ u, u ∈ Ioc 0 t → 0 < Nf k u →
      g k u ≤ q * (Nf k u ^ (1 / q)) ^ (q - 1) *
        (C * k * Nf k u ^ (1 / q) + C * k * Q * κ ^ 2 * (Nf (k + 1) u ^ (1 / q)) ^ 2 /
          Nf k u ^ (1 / q)))
    (hinit : ∀ k, 1 ≤ k → k ≤ N → Nf k 0 ^ (1 / q) ≤ 2 * C0 ^ k * ordWeight R k)
    (hsmall : C * Q * κ ^ 2 * (barB C0 C T * (1 + 2 * R) ^ 8) ^ 2 ≤ 1) :
    ∀ k, 1 ≤ k → k ≤ N → ∀ s ∈ Icc 0 t,
      Nf k s ^ (1 / q) ≤ 2 * barB C0 C T ^ k * ordWeight R k := by
  have hq0 : 0 < q := by linarith
  have h := barrier_descending (k0 := 1) (r := (1 + 2 * R) ^ 8) (ρ := ordWeight R) (U0 := 2)
    (Cs := 0) (C0 := C0) (T := T) (D := fun _ => 0) (b := fun _ => 0) (A1 := fun _ => 0)
    (κ := κ) (Q := Q) hq hC hQ hκ le_rfl two_pos (by positivity) (ordWeight_pos hR)
    (ordWeight_succ_le hR) htT continuous_const continuous_const (fun _ => le_rfl)
    (fun _ => le_rfl) (fun _ _ => le_rfl) hnn htop hNc hgi hrep
    (fun k hk hkN => by
      filter_upwards [hbd k hk hkN] with u hu h1 h2
      simpa using hu h1 h2)
    (fun k hk hkN => ?_) (fun s _ => by simpa using hsmall) (fun s => by simp)
  · intro k hk hkN s hs
    refine (h k hk hkN s hs).trans ?_
    simp only [barPhi, barU, zero_mul, Real.exp_zero, mul_one]
    have hB : barB C0 C s ^ k ≤ barB C0 C T ^ k :=
      pow_le_pow_left₀ (barB_pos _ _ _).le (barB_mono hC (hs.2.trans htT)) k
    nlinarith [ordWeight_pos hR k]
  · have h0 : 0 ≤ Nf k 0 := hnn k 0 ⟨le_rfl, ht⟩
    have hΦ0 : barPhi 2 0 C0 C N (fun u => (fun _ => (0 : ℝ)) u * (κ + (fun _ => (0 : ℝ)) u))
        (ordWeight R) k 0 = 2 * barB C0 C 0 ^ k * ordWeight R k := by
      simp [barPhi, barU]
    rw [hΦ0]
    have hle : Nf k 0 ^ (1 / q) ≤ 2 * barB C0 C 0 ^ k * ordWeight R k := by
      refine (hinit k hk hkN).trans ?_
      have := pow_le_pow_left₀ hC0 (le_barB_zero C0 C) k
      nlinarith [ordWeight_pos hR k]
    have := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hle hq0.le
    rwa [← Real.rpow_mul h0, one_div_mul_cancel hq0.ne', Real.rpow_one] at this

/-- **The absorbed bound in multiplied form** (the corresponding source passage): the conclusion of `lq_rhs_le` with
`ℓᵢ ≤ aᵢ + 2bM`, `ν ≤ 1`, `qb² ≤ ν` gives
`R ≤ M^{q−1}·((c₀ + 8k)M + 2(q/ν)∑aᵢ²/M + σ)`, the a.e. hypothesis of `level_step_integrated`
(with `g = qR`) once the right side is bounded by eq:allflux. -/
theorem rhs_le_absorbed {k : ℕ} {M R c₀ q ν b σ : ℝ} (ℓ a : Fin k → ℝ) (hM : 0 < M)
    (hq : 2 ≤ q) (hν : 0 < ν) (hν1 : ν ≤ 1) (hqb : q * b ^ 2 ≤ ν)
    (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ : ∀ i, ℓ i ≤ a i + 2 * b * M)
    (h : R ≤ c₀ * M ^ q + ((q - 1) / (2 * ν) + 1 / 2) * M ^ (q - 2) * ∑ i, ℓ i ^ 2 +
      M ^ (q - 1) * σ) :
    R ≤ M ^ (q - 1) * ((c₀ + 8 * k) * M + 2 * (q / ν) * (∑ i, a i ^ 2) / M + σ) := by
  have := normineq_algebra ℓ a hM hq hν hν1 hqb hℓ0 hℓ h
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hM _)] at this
  linarith

end TerminalFieldCoulomb.Hierarchy
