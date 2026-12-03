import Mathlib
import TerminalFieldCoulomb.Cube.CubeAbsorbedData
import TerminalFieldCoulomb.Hierarchy.BarrierInduction

/-!
# The geometric cube comparison from the absorbed data (5c item ii3; the corresponding source passage)

Supersolution `U(s) B(s)^k` with `U(s) = A e^{s}`, `B(s) = B₀ e^{(C+1)s}` (the source takes
`B(s) = 2 C₀ e^{(C+1)s}`, here `B₀ = 2 max(C₀,1)`, and `U(s) = C e^{16R+s}`).

* `cubeBarrier A B₀ C k s = A e^{s} (B₀ e^{(C+1)s})^k`.
* `cube_absorbed_step`: the contact algebra. With `0 < Φ < M_k`, `M_{k+1} ≤ Φ B`,
  `M_{k+2} ≤ Φ B²`, nonnegative `C, ε₁, δ₁, δ₂` (`ε₂` of any sign), and the smallness conditions
  `C((q/ν)κ²B² + ε₁B + ε₂) ≤ 1`, `N(δ₁B² + δ₂B) ≤ 1`, `CubeAbsorbedData` gives
  `g − qΦ^{q−1}·Φλ ≤ q(k(C+1) + λ)(M^q − Φ^q)`, `λ = 1 + k(C+1)` (the log-derivative of the barrier).
* `cube_level_step`: one level, integrated form (`le_of_integral_sub_le`).
* `cube_barrier_of_absorbed`: descending induction from `N`: for all `k ≤ N` (including `k = 0`),
  `M_k(s) = N_k(s)^{1/q} ≤ A e^{s} (2 max(C₀,1) e^{(C+1)s})^k` on `[0,t]`, from
  `M_k(0) ≤ A C₀^k`.

The interface `CubeAbsorbedData` (A86, frozen) enters only through `cube_absorbed_step`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Filter Topology MeasureTheory
open TerminalFieldCoulomb.Hierarchy

/-- The cube barrier `U(s) B(s)^k`, `U(s) = A e^{s}`, `B(s) = B₀ e^{(C+1)s}`. -/
noncomputable def cubeBarrier (A B₀ C : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  A * Real.exp s * (B₀ * Real.exp ((C + 1) * s)) ^ k

theorem cubeBarrier_pos {A B₀ : ℝ} (hA : 0 < A) (hB₀ : 0 < B₀) (C : ℝ) (k : ℕ) (s : ℝ) :
    0 < cubeBarrier A B₀ C k s := by unfold cubeBarrier; positivity

theorem cubeBarrier_succ (A B₀ C : ℝ) (k : ℕ) (s : ℝ) :
    cubeBarrier A B₀ C (k + 1) s = cubeBarrier A B₀ C k s * (B₀ * Real.exp ((C + 1) * s)) := by
  unfold cubeBarrier; ring

theorem hasDerivAt_cubeBarrier (A B₀ C : ℝ) (k : ℕ) (s : ℝ) :
    HasDerivAt (cubeBarrier A B₀ C k) (cubeBarrier A B₀ C k s * (1 + k * (C + 1))) s := by
  have hB : HasDerivAt (fun s => B₀ * Real.exp ((C + 1) * s))
      (B₀ * Real.exp ((C + 1) * s) * (C + 1)) s := by
    have h : HasDerivAt (fun s => (C + 1) * s) (C + 1) s := by
      simpa using (hasDerivAt_id s).const_mul (C + 1)
    exact (h.exp.const_mul B₀).congr_deriv (by ring)
  have h := ((Real.hasDerivAt_exp s).const_mul A).mul (hB.pow k)
  refine h.congr_deriv ?_
  unfold cubeBarrier
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have e : (B₀ * Real.exp ((C + 1) * s)) ^ (k - 1) * (B₀ * Real.exp ((C + 1) * s)) =
        (B₀ * Real.exp ((C + 1) * s)) ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
    have e2 : (k : ℝ) * (B₀ * Real.exp ((C + 1) * s)) ^ (k - 1) *
        (B₀ * Real.exp ((C + 1) * s) * (C + 1)) = k * (C + 1) * (B₀ * Real.exp ((C + 1) * s)) ^ k := by
      rw [← e]; ring
    simp only [Pi.pow_apply]
    rw [e2]; ring

/-- **Contact algebra** (the corresponding source passage): at a time where `M_k > Φ = U B^k`, the absorbed data and the
smallness conditions give the comparison inequality with rate `q(k(C+1) + λ)`. -/
theorem cube_absorbed_step {k N : ℕ} {q ν κ C ε₁ ε₂ δ₁ δ₂ g M M1 M2 Φ B : ℝ}
    (hq : 1 ≤ q) (hν : 0 < ν) (hC : 0 ≤ C) (hε₁ : 0 ≤ ε₁) (hδ₁ : 0 ≤ δ₁)
    (hδ₂ : 0 ≤ δ₂) (hΦ : 0 < Φ) (hlt : Φ < M) (hB : 0 ≤ B) (hM1 : 0 ≤ M1) (hM1b : M1 ≤ Φ * B)
    (hM2b : M2 ≤ Φ * B ^ 2)
    (hs1 : C * (q / ν * κ ^ 2 * B ^ 2 + ε₁ * B + ε₂) ≤ 1) (hs2 : N * (δ₁ * B ^ 2 + δ₂ * B) ≤ 1)
    (habs : CubeAbsorbedData k N q ν κ C ε₁ ε₂ δ₁ δ₂ g M M1 M2) :
    g - q * Φ ^ (q - 1) * (Φ * (1 + k * (C + 1))) ≤
      q * (k * (C + 1) + (1 + k * (C + 1))) * (M ^ q - Φ ^ q) := by
  have hM : 0 < M := hΦ.trans hlt
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hA : 0 ≤ q / ν * κ ^ 2 := by have := div_nonneg (by linarith : (0 : ℝ) ≤ q) hν.le; positivity
  set A := q / ν * κ ^ 2 with hAdef
  -- the flux term
  have hfl : C * k * (q / ν) * κ ^ 2 * M1 ^ 2 / M ≤ C * k * A * (Φ * B ^ 2) := by
    have h1 : M1 ^ 2 ≤ (Φ * B) ^ 2 := pow_le_pow_left₀ hM1 hM1b 2
    have h2 : M1 ^ 2 / M ≤ M1 ^ 2 / Φ := div_le_div_of_nonneg_left (sq_nonneg _) hΦ hlt.le
    have h3 : M1 ^ 2 / Φ ≤ Φ * B ^ 2 := by
      rw [div_le_iff₀ hΦ]; nlinarith
    have h4 : 0 ≤ C * k * A := by positivity
    calc C * k * (q / ν) * κ ^ 2 * M1 ^ 2 / M = C * k * A * (M1 ^ 2 / M) := by
          rw [hAdef]; ring
      _ ≤ C * k * A * (Φ * B ^ 2) := mul_le_mul_of_nonneg_left (h2.trans h3) h4
  have hR : C * k * M + C * k * (q / ν) * κ ^ 2 * M1 ^ 2 / M + C * k * ε₁ * M1 + C * k * ε₂ * M +
      N * δ₁ * M2 + N * δ₂ * M1 - Φ * (1 + k * (C + 1)) ≤ k * (C + 1) * (M - Φ) := by
    have a1 : C * k * ε₁ * M1 ≤ C * k * ε₁ * (Φ * B) :=
      mul_le_mul_of_nonneg_left hM1b (by positivity)
    have a2 : N * δ₁ * M2 ≤ N * δ₁ * (Φ * B ^ 2) := mul_le_mul_of_nonneg_left hM2b (by positivity)
    have a3 : N * δ₂ * M1 ≤ N * δ₂ * (Φ * B) := mul_le_mul_of_nonneg_left hM1b (by positivity)
    have a4 : N * δ₁ * (Φ * B ^ 2) + N * δ₂ * (Φ * B) ≤ Φ := by
      have := mul_le_mul_of_nonneg_left hs2 hΦ.le; nlinarith
    have a5 : C * k * A * (Φ * B ^ 2) + C * k * ε₁ * (Φ * B) ≤
        C * k * A * (M * B ^ 2) + C * k * ε₁ * (M * B) := by
      have : 0 ≤ C * k * (A * B ^ 2 + ε₁ * B) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hlt.le this]
    have a6 : C * k * A * (M * B ^ 2) + C * k * ε₁ * (M * B) + C * k * ε₂ * M ≤ k * M := by
      have := mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ k * M)
      nlinarith
    nlinarith
  have hstep := rpow_step_algebra (G := g) hΦ hlt hq (by positivity : (0 : ℝ) ≤ 1 + k * (C + 1))
    (by positivity : (0 : ℝ) ≤ k * (C + 1)) habs hR
  exact hstep

/-- **One level of the cube comparison, integrated form**: `N_k = M_k^q` continuous with
`N_k(s) = N_k(0) + ∫₀ˢ g_k`, a.e. absorbed data at contact (`N_k > 0`), the next two levels below
the next two barriers, smallness on `[0,t]`, and `N_k(0) ≤ Φ_k(0)^q` give `N_k ≤ Φ_k^q` on `[0,t]`. -/
theorem cube_level_step {q ν κ C A B₀ t : ℝ} {N k : ℕ} {Nk gk M1 M2 ε₁ ε₂ δ₁ δ₂ : ℝ → ℝ}
    (hq : 1 ≤ q) (hν : 0 < ν) (hC : 0 ≤ C) (hA : 0 < A) (hB₀ : 0 < B₀)
    (hε₁ : ∀ s ∈ Icc 0 t, 0 ≤ ε₁ s)
    (hδ₁ : ∀ s ∈ Icc 0 t, 0 ≤ δ₁ s) (hδ₂ : ∀ s ∈ Icc 0 t, 0 ≤ δ₂ s)
    (hNc : ContinuousOn Nk (Icc 0 t)) (hgi : IntervalIntegrable gk volume 0 t)
    (hrep : ∀ s ∈ Icc 0 t, Nk s = Nk 0 + ∫ u in (0 : ℝ)..s, gk u)
    (hbd : ∀ᵐ u, u ∈ Ioc 0 t → 0 < Nk u →
      CubeAbsorbedData k N q ν κ C (ε₁ u) (ε₂ u) (δ₁ u) (δ₂ u) (gk u) (Nk u ^ (1 / q)) (M1 u) (M2 u))
    (hM1 : ∀ s ∈ Icc 0 t, 0 ≤ M1 s ∧ M1 s ≤ cubeBarrier A B₀ C (k + 1) s)
    (hM2 : ∀ s ∈ Icc 0 t, M2 s ≤ cubeBarrier A B₀ C (k + 2) s)
    (hsmall : ∀ s ∈ Icc 0 t,
      C * (q / ν * κ ^ 2 * (B₀ * Real.exp ((C + 1) * s)) ^ 2 + ε₁ s * (B₀ * Real.exp ((C + 1) * s)) +
        ε₂ s) ≤ 1 ∧
      N * (δ₁ s * (B₀ * Real.exp ((C + 1) * s)) ^ 2 + δ₂ s * (B₀ * Real.exp ((C + 1) * s))) ≤ 1)
    (hinit : Nk 0 ≤ cubeBarrier A B₀ C k 0 ^ q) :
    ∀ s ∈ Icc 0 t, Nk s ≤ cubeBarrier A B₀ C k s ^ q := by
  set Φ := cubeBarrier A B₀ C k with hΦdef
  have hΦpos : ∀ s, 0 < Φ s := cubeBarrier_pos hA hB₀ C k
  have hΦd := hasDerivAt_cubeBarrier A B₀ C k
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun s => (hΦd s).continuousAt
  set lam : ℝ := 1 + k * (C + 1) with hlam
  set F' : ℝ → ℝ := fun s => Φ s * lam * q * Φ s ^ (q - 1) with hF'
  have hFd : ∀ s, HasDerivAt (fun s => Φ s ^ q) (F' s) s := fun s =>
    (hΦd s).rpow_const (Or.inl (hΦpos s).ne')
  have hF'c : Continuous F' :=
    ((hΦc.mul continuous_const).mul continuous_const).mul
      (hΦc.rpow_const fun x => Or.inl (hΦpos x).ne')
  set L : ℝ := q * (k * (C + 1) + lam)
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
    have hB : 0 ≤ B₀ * Real.exp ((C + 1) * u) := by positivity
    have h1 : M1 u ≤ Φ u * (B₀ * Real.exp ((C + 1) * u)) := by
      rw [hΦdef, ← cubeBarrier_succ]; exact (hM1 u hu0).2
    have h2 : M2 u ≤ Φ u * (B₀ * Real.exp ((C + 1) * u)) ^ 2 := by
      have := hM2 u hu0
      rw [show k + 2 = k + 1 + 1 by ring, cubeBarrier_succ, cubeBarrier_succ] at this
      rw [hΦdef]; linarith [show cubeBarrier A B₀ C k u * (B₀ * Real.exp ((C + 1) * u)) *
        (B₀ * Real.exp ((C + 1) * u)) = cubeBarrier A B₀ C k u * (B₀ * Real.exp ((C + 1) * u)) ^ 2
        by ring]
    have hstep := cube_absorbed_step hq hν hC (hε₁ u hu0) (hδ₁ u hu0) (hδ₂ u hu0)
      (hΦpos u) hΦM hB (hM1 u hu0).1 h1 h2 (hsmall u hu0).1 (hsmall u hu0).2 (hu huI hN0)
    rw [hMq] at hstep
    have e : F' u = q * Φ u ^ (q - 1) * (Φ u * lam) := by simp only [hF']; ring
    show gk u - F' u ≤ L * (Nk u - Φ u ^ q)
    rw [e]
    exact hstep

/-- **ii3: the geometric cube comparison** (the corresponding source passage): descending induction from `N` over the
level steps. With `N_j ≥ 0`, `N_j = 0` above `N`, the per-level representation and continuity
(`cube_level_representation`), the absorbed data at contact (a.e., guard `N_k > 0`), the
smallness conditions with `B(s) = 2 max(C₀,1) e^{(C+1)s}`, and the initial bound
`M_k(0) ≤ A C₀^k`: for every `k ≤ N` (including `k = 0`) and `s ∈ [0,t]`,
`M_k(s) = N_k(s)^{1/q} ≤ A e^{s} (2 max(C₀,1) e^{(C+1)s})^k`. -/
theorem cube_barrier_of_absorbed {q ν κ C C₀ A t : ℝ} {N : ℕ} {Nf g : ℕ → ℝ → ℝ}
    {ε₁ ε₂ δ₁ δ₂ : ℝ → ℝ} (hq : 1 ≤ q) (hν : 0 < ν) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hA : 0 < A) (ht : 0 ≤ t)
    (hε₁ : ∀ s ∈ Icc 0 t, 0 ≤ ε₁ s)
    (hδ₁ : ∀ s ∈ Icc 0 t, 0 ≤ δ₁ s) (hδ₂ : ∀ s ∈ Icc 0 t, 0 ≤ δ₂ s)
    (hnn : ∀ j, ∀ s ∈ Icc 0 t, 0 ≤ Nf j s) (htop : ∀ j, N < j → ∀ s ∈ Icc 0 t, Nf j s = 0)
    (hNc : ∀ k ≤ N, ContinuousOn (Nf k) (Icc 0 t))
    (hgi : ∀ k ≤ N, IntervalIntegrable (g k) volume 0 t)
    (hrep : ∀ k ≤ N, ∀ s ∈ Icc 0 t, Nf k s = Nf k 0 + ∫ u in (0 : ℝ)..s, g k u)
    (hbd : ∀ k ≤ N, ∀ᵐ u, u ∈ Ioc 0 t → 0 < Nf k u →
      CubeAbsorbedData k N q ν κ C (ε₁ u) (ε₂ u) (δ₁ u) (δ₂ u) (g k u) (Nf k u ^ (1 / q))
        (Nf (k + 1) u ^ (1 / q)) (Nf (k + 2) u ^ (1 / q)))
    (hsmall : ∀ s ∈ Icc 0 t,
      C * (q / ν * κ ^ 2 * (2 * max C₀ 1 * Real.exp ((C + 1) * s)) ^ 2 +
        ε₁ s * (2 * max C₀ 1 * Real.exp ((C + 1) * s)) + ε₂ s) ≤ 1 ∧
      N * (δ₁ s * (2 * max C₀ 1 * Real.exp ((C + 1) * s)) ^ 2 +
        δ₂ s * (2 * max C₀ 1 * Real.exp ((C + 1) * s))) ≤ 1)
    (hinit : ∀ k ≤ N, Nf k 0 ^ (1 / q) ≤ A * C₀ ^ k) :
    ∀ k ≤ N, ∀ s ∈ Icc 0 t,
      Nf k s ^ (1 / q) ≤ A * Real.exp s * (2 * max C₀ 1 * Real.exp ((C + 1) * s)) ^ k := by
  have hB₀ : 0 < 2 * max C₀ 1 := by have := le_max_right C₀ 1; linarith
  set Φ := cubeBarrier A (2 * max C₀ 1) C with hΦdef
  have hq0 : 0 < q := by linarith
  have hΦpos : ∀ j s, 0 < Φ j s := cubeBarrier_pos hA hB₀ C
  have hroot : ∀ j, ∀ s ∈ Icc 0 t, Nf j s ≤ Φ j s ^ q → Nf j s ^ (1 / q) ≤ Φ j s := by
    intro j s hs h
    have := Real.rpow_le_rpow (hnn j s hs) h (by positivity : 0 ≤ 1 / q)
    rwa [← Real.rpow_mul (hΦpos j s).le, mul_one_div_cancel hq0.ne', Real.rpow_one] at this
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have hinit' : ∀ k ≤ N, Nf k 0 ≤ Φ k 0 ^ q := by
    intro k hk
    have hN0 := hnn k 0 h0
    have e : Nf k 0 = (Nf k 0 ^ (1 / q)) ^ q := by
      rw [← Real.rpow_mul hN0, one_div_mul_cancel hq0.ne', Real.rpow_one]
    have hC₀B : A * C₀ ^ k ≤ Φ k 0 := by
      simp only [hΦdef, cubeBarrier, mul_zero, Real.exp_zero, mul_one]
      have : C₀ ≤ 2 * max C₀ 1 := by
        have := le_max_left C₀ 1; have := le_max_right C₀ 1; linarith
      gcongr
    rw [e]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hN0 _) ((hinit k hk).trans hC₀B) hq0.le
  have Q : ∀ d : ℕ, ∀ j, N + 1 ≤ j + d → ∀ s ∈ Icc 0 t, Nf j s ^ (1 / q) ≤ Φ j s := by
    intro d
    induction d with
    | zero =>
      intro j hj s hs
      rw [htop j (by omega) s hs, Real.zero_rpow (by positivity)]
      exact (hΦpos j s).le
    | succ d ih =>
      intro j hj s hs
      by_cases hjd : N + 1 ≤ j + d
      · exact ih j hjd s hs
      · have hjN : j ≤ N := by omega
        have h1 := ih (j + 1) (by omega)
        have h2 := ih (j + 2) (by omega)
        exact hroot j s hs (cube_level_step (k := j) (N := N) (M1 := fun u =>
          Nf (j + 1) u ^ (1 / q)) (M2 := fun u => Nf (j + 2) u ^ (1 / q)) hq hν hC hA hB₀
          hε₁ hδ₁ hδ₂ (hNc j hjN) (hgi j hjN) (hrep j hjN) (hbd j hjN)
          (fun u hu => ⟨Real.rpow_nonneg (hnn _ u hu) _, h1 u hu⟩) h2 hsmall
          (hinit' j hjN) s hs)
  exact fun k hk s hs => Q (N + 1) k (by omega) s hs

end TerminalFieldCoulomb.Cube
