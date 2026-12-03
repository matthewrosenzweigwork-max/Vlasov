import Mathlib
import TerminalFieldCoulomb.Hierarchy.BarrierInduction

/-!
# The barrier comparison with an only integrable rate `D` (A43(a); nodes `cmp_barrier`,
`lem_comparison`)

Source (the corresponding source passage): the barrier `Φ_k = U B^k ρ_k`, `U(s) = U₀ exp(C_* N ∫₀ˢ D(κ + b))`, and
the comparison of `N_k = M_k^q` with `Φ_k^q`.  The registered `eq_barrier_of_integrated` assumes
`D` continuous; here `D = ‖∇_v w(s)‖_{L^p(σ)}` is only required to be interval integrable on
`[0, t]` (and `≥ 0`).

* `exp_primitive_eq_integral`: FTC for `exp(A + c₁∫₀ˢ g + c₂ s)` with `g` interval integrable
  (absolutely continuous FTC and the Lebesgue differentiation theorem from Mathlib).
* `rpow_barPhi_eq_exp`, `rpow_barPhi_integral`: `Φ_k^q = Φ_k(0)^q + ∫₀ˢ q(C_*N g + k(C+2)) Φ_k^q`.
* `le_of_integral_sub_le_var`: one-sided comparison, integrated form, with a nonnegative
  interval-integrable rate `L(r)` (short-interval maximum argument instead of Grönwall).
* `level_step_integrated_int`, `barrier_descending_int`, `eq_barrier_of_integrated_int`: the
  registered level step, descending induction and eq:barrier with `hD : Continuous D` replaced by
  `hDi : IntervalIntegrable D volume 0 t` (and `0 ≤ t` made explicit); same conclusions.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory

/-- **FTC for the exponential of an absolutely continuous exponent**: for `g` interval integrable
on `[0, t]` and `ψ(s) = A + c₁ ∫₀ˢ g + c₂ s`, `e^{ψ(s)} = e^{ψ(0)} + ∫₀ˢ (c₁ g + c₂) e^{ψ}`. -/
theorem exp_primitive_eq_integral {g : ℝ → ℝ} {t A c₁ c₂ : ℝ} (hg : IntervalIntegrable g volume 0 t)
    {s : ℝ} (hs : s ∈ Icc 0 t) :
    Real.exp (A + c₁ * (∫ u in (0 : ℝ)..s, g u) + c₂ * s) = Real.exp A +
      ∫ u in (0 : ℝ)..s, (c₁ * g u + c₂) * Real.exp (A + c₁ * (∫ v in (0 : ℝ)..u, g v) + c₂ * u) := by
  have hgs : IntervalIntegrable g volume 0 s :=
    hg.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le (hs.1.trans hs.2)]; exact hs))
  set G : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, g u with hG
  set ψ : ℝ → ℝ := fun x => A + c₁ * G x + c₂ * x with hψ
  have hGac : AbsolutelyContinuousOnInterval G 0 s :=
    hgs.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hlin : AbsolutelyContinuousOnInterval (fun x : ℝ => A + c₂ * x) 0 s :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hψac : AbsolutelyContinuousOnInterval ψ 0 s := by
    have := hlin.add (hGac.const_mul c₁)
    refine this.congr fun x _ => ?_
    simp only [hψ, Pi.add_apply]; ring
  obtain ⟨Rb, hRb⟩ := hψac.exists_bound
  obtain ⟨K, hK⟩ := (Real.contDiff_exp.contDiffOn (s := Icc (-Rb) Rb) (n := 1)).exists_lipschitzOnWith
    (by decide) (convex_Icc _ _) isCompact_Icc
  have hfac : AbsolutelyContinuousOnInterval (fun x => Real.exp (ψ x)) 0 s :=
    hK.comp_absolutelyContinuousOnInterval (g := ψ) (fun x hx => by
      have := hRb x hx; rw [Real.norm_eq_abs] at this
      exact ⟨by linarith [neg_abs_le (ψ x)], (le_abs_self _).trans this⟩) hψac
  have hFTC := hfac.integral_deriv_eq_sub
  have hderiv : ∀ᵐ u, u ∈ uIoc 0 s → deriv (fun x => Real.exp (ψ x)) u =
      (c₁ * g u + c₂) * Real.exp (ψ u) := by
    filter_upwards [hgs.ae_hasDerivAt_integral] with u hu huI
    have hG' := hu (uIoc_subset_uIcc huI) 0 (by simp)
    have hψ' : HasDerivAt ψ (c₁ * g u + c₂) u := by
      have h2 : HasDerivAt (fun x : ℝ => c₂ * x) c₂ u := by
        simpa using (hasDerivAt_id u).const_mul c₂
      exact ((hG'.const_mul c₁).const_add A).add h2
    rw [hψ'.exp.deriv]; ring
  have hψ0 : ψ 0 = A := by simp [hψ, hG]
  rw [intervalIntegral.integral_congr_ae hderiv] at hFTC
  show Real.exp (ψ s) = Real.exp A + ∫ u in (0 : ℝ)..s, (c₁ * g u + c₂) * Real.exp (ψ u)
  rw [hFTC, hψ0]; ring

theorem rpow_barPhi_eq_exp {U0 Cs C0 C q : ℝ} {N k : ℕ} {g : ℝ → ℝ} {ρ : ℕ → ℝ} (hU0 : 0 < U0)
    (hρ : 0 < ρ k) (s : ℝ) :
    barPhi U0 Cs C0 C N g ρ k s ^ q = Real.exp (q * (Real.log U0 + k * Real.log (2 * max C0 1) +
      Real.log (ρ k)) + q * Cs * N * (∫ u in (0 : ℝ)..s, g u) + q * k * (C + 2) * s) := by
  have hm : 0 < 2 * max C0 1 := by
    have : (0 : ℝ) < max C0 1 := lt_max_of_lt_right one_pos
    positivity
  have hpos : 0 < barPhi U0 Cs C0 C N g ρ k s :=
    mul_pos (mul_pos (barU_pos hU0 _ _ _ _) (pow_pos (barB_pos _ _ _) _)) hρ
  rw [Real.rpow_def_of_pos hpos]
  congr 1
  unfold barPhi barU barB
  rw [Real.log_mul (by positivity) hρ.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul hU0.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
    Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- **Integrated derivative of the barrier power** with an only interval-integrable rate `g`:
`Φ_k(s)^q = Φ_k(0)^q + ∫₀ˢ q (C_* N g + k(C+2)) Φ_k^q`. -/
theorem rpow_barPhi_integral {U0 Cs C0 C q t : ℝ} {N k : ℕ} {g : ℝ → ℝ} {ρ : ℕ → ℝ}
    (hU0 : 0 < U0) (hρ : 0 < ρ k) (hg : IntervalIntegrable g volume 0 t) {s : ℝ}
    (hs : s ∈ Icc 0 t) :
    barPhi U0 Cs C0 C N g ρ k s ^ q = barPhi U0 Cs C0 C N g ρ k 0 ^ q +
      ∫ u in (0 : ℝ)..s, q * (Cs * N * g u + k * (C + 2)) * barPhi U0 Cs C0 C N g ρ k u ^ q := by
  simp only [rpow_barPhi_eq_exp (q := q) hU0 hρ]
  rw [exp_primitive_eq_integral (A := q * (Real.log U0 + k * Real.log (2 * max C0 1) +
    Real.log (ρ k))) (c₁ := q * Cs * N) (c₂ := q * k * (C + 2)) hg hs]
  rw [intervalIntegral.integral_same, mul_zero, add_zero, mul_zero, add_zero]
  congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  ring

open MeasureTheory in
/-- **One-sided comparison, integrated form, integrable rate** (variant of
`le_of_integral_sub_le` with a nonnegative interval-integrable rate `L(r)` in place of a constant;
A43(a)). -/
theorem le_of_integral_sub_le_var {f F k L : ℝ → ℝ} {t : ℝ}
    (hf : ContinuousOn f (Icc 0 t)) (hF : ContinuousOn F (Icc 0 t))
    (hk : IntervalIntegrable k volume 0 t) (hL : IntervalIntegrable L volume 0 t)
    (hL0 : ∀ r, 0 ≤ L r)
    (hrep : ∀ s ∈ Icc 0 t, f s - F s = f 0 - F 0 + ∫ r in (0 : ℝ)..s, k r)
    (h0 : f 0 ≤ F 0) (hbd : ∀ᵐ r, r ∈ Ioc 0 t → F r < f r → k r ≤ L r * (f r - F r)) :
    ∀ s ∈ Icc 0 t, f s ≤ F s := by
  intro s hs
  by_contra hcon
  push Not at hcon
  have ht : 0 ≤ t := hs.1.trans hs.2
  set h : ℝ → ℝ := fun x => f x - F x with hh
  have hc : ContinuousOn h (Icc 0 t) := hf.sub hF
  have hs0 : 0 < h s := by simp only [hh]; linarith
  set S : Set ℝ := Icc 0 s ∩ h ⁻¹' Iic 0 with hS
  have hSc : IsClosed S :=
    (hc.mono (Icc_subset_Icc le_rfl hs.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hs.1⟩, by simp only [hh, mem_preimage, mem_Iic]; linarith⟩
  have hSb : BddAbove S := ⟨s, fun x hx => hx.1.2⟩
  set s1 := sSup S
  have hs1S : s1 ∈ S := hSc.csSup_mem ⟨0, h0S⟩ hSb
  have hs1s : s1 < s := by
    rcases hs1S.1.2.lt_or_eq with h1 | h1
    · exact h1
    · have := hs1S.2; rw [h1] at this; simp only [mem_preimage, mem_Iic] at this; linarith
  have hs10 : 0 ≤ s1 := hs1S.1.1
  have hpos : ∀ x ∈ Ioc s1 s, 0 < h x := by
    intro x hx
    by_contra hn; push Not at hn
    have : x ≤ s1 := le_csSup hSb ⟨⟨hs10.trans hx.1.le, hx.2⟩, hn⟩
    linarith [hx.1]
  have hst : s ≤ t := hs.2
  have hsub : ∀ a b, a ∈ Icc 0 t → b ∈ Icc 0 t → uIcc a b ⊆ uIcc 0 t := fun a b ha hb =>
    uIcc_subset_uIcc (by rwa [uIcc_of_le ht]) (by rwa [uIcc_of_le ht])
  have hkI : ∀ a b, a ∈ Icc 0 t → b ∈ Icc 0 t → IntervalIntegrable k volume a b := fun a b ha hb =>
    hk.mono_set (hsub a b ha hb)
  have hLI : ∀ a b, a ∈ Icc 0 t → b ∈ Icc 0 t → IntervalIntegrable L volume a b := fun a b ha hb =>
    hL.mono_set (hsub a b ha hb)
  have hs1t : s1 ∈ Icc 0 t := ⟨hs10, hs1s.le.trans hst⟩
  have hsT : s ∈ Icc 0 t := ⟨hs.1, hst⟩
  -- a short interval `[s1, s2]` on which `∫ L ≤ 1/2`
  have hPc : ContinuousOn (fun x => ∫ r in s1..x, L r) (uIcc s1 s) :=
    ((hLI s1 s hs1t hsT).absolutelyContinuousOnInterval_intervalIntegral (by simp)).continuousOn
  have hmemS : s1 ∈ uIcc s1 s := by simp
  obtain ⟨δ, hδ, hδP⟩ := Metric.continuousWithinAt_iff.1 (hPc s1 hmemS) (1 / 2) (by norm_num)
  set s2 := min s (s1 + δ / 2) with hs2
  have hs12 : s1 < s2 := lt_min hs1s (by linarith)
  have hs2s : s2 ≤ s := min_le_left _ _
  have hs2t : s2 ∈ Icc 0 t := ⟨hs10.trans hs12.le, hs2s.trans hst⟩
  have hLhalf : ∫ r in s1..s2, L r ≤ 1 / 2 := by
    have hm : s2 ∈ uIcc s1 s := by rw [uIcc_of_le hs1s.le]; exact ⟨hs12.le, hs2s⟩
    have hd : dist s2 s1 < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have : s2 ≤ s1 + δ / 2 := min_le_right _ _
      linarith
    have := hδP hm hd
    simp only [intervalIntegral.integral_same, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  -- the maximum of `h` on `[s1, s2]`
  have hcs : ContinuousOn h (Icc s1 s2) := hc.mono (Icc_subset_Icc hs10 (hs2s.trans hst))
  obtain ⟨x0, hx0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hs12.le) hcs
  have hx0t : x0 ∈ Icc 0 t := ⟨hs10.trans hx0.1, hx0.2.trans (hs2s.trans hst)⟩
  have hhx0 : 0 < h x0 := (hpos s2 ⟨hs12, hs2s⟩).trans_le (hmax ⟨hs12.le, le_rfl⟩)
  have e : h x0 = h s1 + ∫ r in s1..x0, k r := by
    have a1 := hrep x0 hx0t
    have a2 := hrep s1 hs1t
    have a3 := intervalIntegral.integral_interval_sub_left (hkI 0 x0 ⟨le_rfl, ht⟩ hx0t)
      (hkI 0 s1 ⟨le_rfl, ht⟩ hs1t)
    simp only [hh] at a1 a2 ⊢
    linarith
  have hmono : ∫ r in s1..x0, k r ≤ ∫ r in s1..x0, L r * h x0 := by
    rw [intervalIntegral.integral_of_le hx0.1, intervalIntegral.integral_of_le hx0.1]
    refine setIntegral_mono_ae_restrict (hkI s1 x0 hs1t hx0t).1
      ((hLI s1 x0 hs1t hx0t).1.mul_const _) ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hbd] with r hr hrI
    have hrS : r ∈ Icc s1 s2 := ⟨hrI.1.le, hrI.2.trans hx0.2⟩
    have hpr := hpos r ⟨hrI.1, hrI.2.trans (hx0.2.trans hs2s)⟩
    have h1 := hr ⟨hs10.trans_lt hrI.1, hrI.2.trans hx0t.2⟩ (by simp only [hh] at hpr; linarith)
    have h2 : h r ≤ h x0 := hmax hrS
    calc k r ≤ L r * (f r - F r) := h1
      _ ≤ L r * h x0 := mul_le_mul_of_nonneg_left h2 (hL0 r)
  have hLmono : ∫ r in s1..x0, L r ≤ ∫ r in s1..s2, L r := by
    rw [intervalIntegral.integral_of_le hx0.1, intervalIntegral.integral_of_le hs12.le]
    exact setIntegral_mono_set (hLI s1 s2 hs1t hs2t).1 (Eventually.of_forall fun r => hL0 r)
      (Ioc_subset_Ioc le_rfl hx0.2).eventuallyLE
  have hhs1 : h s1 ≤ 0 := hs1S.2
  rw [intervalIntegral.integral_mul_const] at hmono
  have : h x0 ≤ h x0 * (1 / 2) := by
    calc h x0 ≤ (∫ r in s1..x0, L r) * h x0 := by linarith
      _ ≤ (1 / 2) * h x0 := mul_le_mul_of_nonneg_right (hLmono.trans hLhalf) hhx0.le
      _ = h x0 * (1 / 2) := mul_comm _ _
  linarith

/-- **One level of the barrier comparison, integrated form, integrable `D`** (variant of
`level_step_integrated` with `D` only interval integrable on `[0, t]`; A43(a)). -/
theorem level_step_integrated_int {q t T C Q κ Cs U0 C0 r : ℝ} {NN k : ℕ} {Nk gk M1 M2 : ℝ → ℝ}
    {D A1 b : ℝ → ℝ} {ρ : ℕ → ℝ} (hq : 1 ≤ q) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hκ : 0 ≤ κ)
    (hCs0 : 0 ≤ Cs) (hU0 : 0 < U0) (hr : 0 ≤ r) (hρ : 0 < ρ k) (ht : 0 ≤ t) (htT : t ≤ T)
    (hDi : IntervalIntegrable D volume 0 t) (hb : Continuous b) (hD0 : ∀ s, 0 ≤ D s)
    (hb0 : ∀ s, 0 ≤ b s)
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
  have hgI : IntervalIntegrable g volume 0 t :=
    hDi.mul_continuousOn (continuous_const.add hb).continuousOn
  set Φ := barPhi U0 Cs C0 C NN g ρ k with hΦdef
  have hΦpos : ∀ s, 0 < Φ s := fun s =>
    mul_pos (mul_pos (barU_pos hU0 _ _ _ _) (pow_pos (barB_pos _ _ _) _)) hρ
  set lam : ℝ → ℝ := fun s => Cs * NN * g s + k * (C + 2) with hlam
  have hlam0 : ∀ s, 0 ≤ lam s := fun s => by
    have : 0 ≤ g s := mul_nonneg (hD0 s) (add_nonneg hκ (hb0 s))
    simp only [hlam]; positivity
  have hlamI : IntervalIntegrable lam volume 0 t :=
    (hgI.const_mul (Cs * NN)).add intervalIntegrable_const
  -- continuity of `Φ^q` on `[0, t]`
  have hPc : ContinuousOn (fun s => ∫ u in (0 : ℝ)..s, g u) (Icc 0 t) := by
    have := (hgI.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)).continuousOn
    rwa [uIcc_of_le ht] at this
  have hΦqc : ContinuousOn (fun s => Φ s ^ q) (Icc 0 t) := by
    have e : (fun s => Φ s ^ q) = fun s => Real.exp (q * (Real.log U0 + k * Real.log (2 * max C0 1) +
        Real.log (ρ k)) + q * Cs * NN * (∫ u in (0 : ℝ)..s, g u) + q * k * (C + 2) * s) :=
      funext fun s => rpow_barPhi_eq_exp hU0 hρ s
    rw [e]
    exact Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.add (continuousOn_const.mul hPc)).add
        (continuousOn_const.mul continuousOn_id))
  set F' : ℝ → ℝ := fun s => q * lam s * Φ s ^ q with hF'
  have hF'I : IntervalIntegrable F' volume 0 t := by
    have := (hlamI.const_mul q).mul_continuousOn (by rwa [uIcc_of_le ht])
    simpa [hF', mul_assoc] using this
  have hFint : ∀ s ∈ Icc 0 t, Φ s ^ q = Φ 0 ^ q + ∫ u in (0 : ℝ)..s, F' u := fun s hs => by
    rw [rpow_barPhi_integral hU0 hρ hgI hs]
  set L : ℝ → ℝ := fun u => q * (C * k + lam u) with hL
  have hq0 : 0 < q := by linarith
  have hLI : IntervalIntegrable L volume 0 t :=
    (intervalIntegrable_const.add hlamI).const_mul q
  have hL0 : ∀ u, 0 ≤ L u := fun u => by
    have := hlam0 u; simp only [hL]; positivity
  refine le_of_integral_sub_le_var (k := fun u => gk u - F' u) (L := L) hNc hΦqc
    (hgi.sub hF'I) hLI hL0 (fun s hs => ?_) hinit ?_
  · have hgis : IntervalIntegrable gk volume 0 s :=
      hgi.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le (hs.1.trans hs.2)]; exact ⟨hs.1, hs.2⟩))
    have hF's : IntervalIntegrable F' volume 0 s :=
      hF'I.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le (hs.1.trans hs.2)]; exact ⟨hs.1, hs.2⟩))
    rw [intervalIntegral.integral_sub hgis hF's, hrep s hs, hFint s hs]
    ring
  · filter_upwards [hbd] with u hu huI hlt
    have hu0 : u ∈ Icc 0 t := ⟨huI.1.le, huI.2⟩
    have hN0 : 0 < Nk u := (Real.rpow_pos_of_pos (hΦpos u) q).trans hlt
    set M := Nk u ^ (1 / q) with hMdef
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
    have e : F' u = q * Φ u ^ (q - 1) * (Φ u * lam u) := by
      have : Φ u ^ q = Φ u * Φ u ^ (q - 1) := by
        conv_lhs => rw [show q = 1 + (q - 1) by ring]
        rw [Real.rpow_add (hΦpos u), Real.rpow_one]
      simp only [hF']; rw [this]; ring
    show gk u - F' u ≤ L u * (Nk u - Φ u ^ q)
    rw [e]
    exact hstep

/-- **Descending induction, integrable `D`** (variant of `barrier_descending`; A43(a)). -/
theorem barrier_descending_int {q t T C Q κ Cs U0 C0 r : ℝ} {N k0 : ℕ} {Nf g : ℕ → ℝ → ℝ}
    {D A1 b : ℝ → ℝ} {ρ : ℕ → ℝ} (hq : 1 ≤ q) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hκ : 0 ≤ κ)
    (hCs0 : 0 ≤ Cs) (hU0 : 0 < U0) (hr : 0 ≤ r) (hρ0 : ∀ j, 0 < ρ j)
    (hρ : ∀ j, ρ (j + 1) ≤ r * ρ j) (ht : 0 ≤ t) (htT : t ≤ T)
    (hDi : IntervalIntegrable D volume 0 t) (hb : Continuous b) (hD0 : ∀ s, 0 ≤ D s)
    (hb0 : ∀ s, 0 ≤ b s)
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
        refine hroot j s hs (level_step_integrated_int (k := j) (NN := N) (M1 := fun u =>
          Nf (j + 1) u ^ (1 / q)) (M2 := fun u => Nf (j + 2) u ^ (1 / q)) hq hC hQ hκ hCs0 hU0
          hr (hρ0 j) ht htT hDi hb hD0 hb0 hA0 (hNc j hk0 hjN) (hgi j hk0 hjN) (hrep j hk0 hjN)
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

/-- **eq:barrier, deterministic layer, integrable `D`** (variant of `eq_barrier_of_integrated`
with `D = ‖∇_v w‖_{L^p(σ)}` only interval integrable on `[0, t]`; A43(a)). Same conclusion. -/
theorem eq_barrier_of_integrated_int {q t T C Q κ Cs C0 R : ℝ} {N : ℕ} {Nf g : ℕ → ℝ → ℝ}
    {D A1 b : ℝ → ℝ} (hq : 1 ≤ q) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hκ : 0 ≤ κ) (hC0 : 0 ≤ C0)
    (hCs0 : 0 ≤ Cs) (ht : 0 ≤ t) (htT : t ≤ T)
    (hDi : IntervalIntegrable D volume 0 t) (hb : Continuous b) (hD0 : ∀ s, 0 ≤ D s)
    (hb0 : ∀ s, 0 ≤ b s)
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
  have h := barrier_descending_int (k0 := 0) (r := 1) (ρ := fun _ => 1)
    (U0 := 2 * Real.exp (16 * R))
    (Cs := Cs) (C0 := C0) (T := T) hq hC hQ hκ hCs0 hU0 zero_le_one (fun _ => one_pos)
    (fun _ => by simp) ht htT hDi hb hD0 hb0 hA0 hnn htop (fun k _ hk => hNc k hk)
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

end TerminalFieldCoulomb.Hierarchy
