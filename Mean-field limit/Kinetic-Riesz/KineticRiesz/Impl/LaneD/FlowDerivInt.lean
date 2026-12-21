module

public import KineticRiesz.Impl.LaneD.FlowDeriv

/-!
# L4 sub-chain Q1 (FlowDerivInt), author A, reviewer D

Top-linear, integral-form flow-derivative bound, in the setting of D's staged `FlowDeriv.flowDeriv_bound`.
For `n ≥ 2` it assumes `‖D^j H_r‖ ≤ K` for `1 ≤ j < n` and `‖D^n H_r‖ ≤ h r` with `h` continuous. It concludes
`‖D^n Z_u‖ ≤ D (1 + ∫_u^t h)`. The statement is byte-identical to Q1 in `Workers/D/shared/L4_Q_interface.lean.txt` (8ea3bc66…).

Route (as in the interface): differentiate the variational identity `n - 1` times (`ParamInt`). Leibniz for
the bilinear composition gives:
- the top term `‖DH_r‖ ‖D^n Z_r‖ ≤ K φ r`;
- every other term, by Faà di Bruno with the constant `K + h r` and the lower bounds of `flowDeriv_bound`
  at order `n - 1`, contributes `≤ (K + h r) L'`.
On `[u₁, t]` this gives `φ u ≤ (1 + L' S + L' ∫_{u₁}^t h) + K ∫_u^t φ`. `gronwall_backward` then closes it.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology Real

namespace KineticRiesz.Impl.LaneD.FlowDerivInt

open KineticRiesz.Impl.LaneD.ParamInt KineticRiesz.Impl.LaneD.JointCont
  KineticRiesz.Impl.LaneD.FlowDeriv

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [ProperSpace B]

/-- The core estimate at top order `m + 1`, `m ≥ 1`. -/
theorem flowDerivInt_core (m : ℕ) (hm : 1 ≤ m) {S K : ℝ} (hS : 0 ≤ S) (hK : 0 ≤ K) :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ (H Z : ℝ → B → B) (t u0 : ℝ) (h : ℝ → ℝ), JC H → JC Z →
      (∀ u z, fderiv ℝ (Z u) z = 1 - ∫ r in u..t, (fderiv ℝ (H r) (Z r z)).comp (fderiv ℝ (Z r) z)) →
      u0 ≤ t → K * (t - u0) ≤ S →
      (∀ r ∈ Icc u0 t, ∀ y j, 1 ≤ j → j < m + 1 → ‖iteratedFDeriv ℝ j (H r) y‖ ≤ K) →
      Continuous h → (∀ r ∈ Icc u0 t, ∀ y, ‖iteratedFDeriv ℝ (m + 1) (H r) y‖ ≤ h r) →
      ∀ u ∈ Icc u0 t, ∀ z, ‖iteratedFDeriv ℝ (m + 1) (Z u) z‖ ≤ D * (1 + ∫ r in u..t, h r) := by
  obtain ⟨D₀, hD₀1, hD₀⟩ := flowDeriv_bound (B := B) hS m
  set L' : ℝ := ∑ i ∈ Finset.range m,
    (m.choose (i + 1) : ℝ) * ((i + 1).factorial : ℝ) * D₀ ^ (m + 1) with hL'
  have hL'0 : 0 ≤ L' := Finset.sum_nonneg fun i _ => by positivity
  set A : ℝ := 1 + L' * S with hA
  have hA1 : 1 ≤ A := by have := mul_nonneg hL'0 hS; linarith
  refine ⟨exp S * max A L', by positivity, ?_⟩
  intro H Z t u0 h hH hZ hvar hut0 hKS hHb hhc hHn u1 hu1 z
  have hh0 : ∀ r ∈ Icc u0 t, 0 ≤ h r := fun r hr => (norm_nonneg _).trans (hHn r hr 0)
  have hHb' : ∀ r ∈ Icc u0 t, ∀ y, ∀ j, 1 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j (H r) y‖ ≤ K :=
    fun r hr y j h1 h2 => hHb r hr y j h1 (by omega)
  have hlow := hD₀ H Z t u0 K hH hZ hvar hK hKS hHb'
  set φ : ℝ → ℝ := fun r => ‖iteratedFDeriv ℝ (m + 1) (Z r) z‖ with hφ
  have hφc : Continuous φ :=
    continuous_norm.comp ((hZ.2 (m + 1)).comp (continuous_id.prodMk continuous_const))
  set Gi : ℝ → B → (B →L[ℝ] B) :=
    fun r z => (fderiv ℝ (H r) (Z r z)).comp (fderiv ℝ (Z r) z) with hGi
  have hG : JC Gi := jc_varIntegrand hH hZ
  have hGn : Continuous (fun r => ‖iteratedFDeriv ℝ m (Gi r) z‖) :=
    continuous_norm.comp ((hG.2 m).comp (continuous_id.prodMk continuous_const))
  -- pointwise bound on the differentiated integrand
  have hpt : ∀ r ∈ Icc u0 t, ‖iteratedFDeriv ℝ m (Gi r) z‖ ≤ K * φ r + (K + h r) * L' := by
    intro r hr
    have hKh : 0 ≤ K + h r := add_nonneg hK (hh0 r hr)
    have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => fderiv ℝ (H r) (Z r y)) :=
      ((hH.1 r).fderiv_right le_rfl).comp (hZ.1 r)
    have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (Z r)) :=
      (hZ.1 r).fderiv_right le_rfl
    have hLb := (ContinuousLinearMap.compL ℝ B B B).norm_iteratedFDeriv_le_of_bilinear hf hg z
      (le_top_nat m)
    have hGr : Gi r = fun y => ContinuousLinearMap.compL ℝ B B B (fderiv ℝ (H r) (Z r y))
        (fderiv ℝ (Z r) y) := rfl
    rw [hGr]
    refine hLb.trans ?_
    have hsum : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun y => fderiv ℝ (H r) (Z r y)) z‖ *
        ‖iteratedFDeriv ℝ (m - i) (fderiv ℝ (Z r)) z‖ ≤ K * φ r + (K + h r) * L' := by
      rw [Finset.sum_range_succ']
      have h0 : (m.choose 0 : ℝ) * ‖iteratedFDeriv ℝ 0 (fun y => fderiv ℝ (H r) (Z r y)) z‖ *
          ‖iteratedFDeriv ℝ (m - 0) (fderiv ℝ (Z r)) z‖ ≤ K * φ r := by
        rw [Nat.choose_zero_right, Nat.cast_one, one_mul, norm_iteratedFDeriv_zero,
          Nat.sub_zero, norm_iteratedFDeriv_fderiv]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [← norm_iteratedFDeriv_one]
        exact hHb r hr _ 1 le_rfl (by omega)
      have hi : ∀ i ∈ Finset.range m, (m.choose (i + 1) : ℝ) *
          ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ (H r) (Z r y)) z‖ *
          ‖iteratedFDeriv ℝ (m - (i + 1)) (fderiv ℝ (Z r)) z‖ ≤
            (K + h r) * ((m.choose (i + 1) : ℝ) * ((i + 1).factorial : ℝ) * D₀ ^ (m + 1)) := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hFdB : ‖iteratedFDeriv ℝ (i + 1) ((fderiv ℝ (H r)) ∘ (Z r)) z‖ ≤
            (i + 1).factorial * (K + h r) * D₀ ^ (i + 1) :=
          norm_iteratedFDeriv_comp_le ((hH.1 r).fderiv_right le_rfl) (hZ.1 r) (le_top_nat _) z
            (fun k hk => by
              rw [norm_iteratedFDeriv_fderiv]
              rcases Nat.lt_or_ge (k + 1) (m + 1) with hk' | hk'
              · exact (hHb r hr _ (k + 1) (by omega) hk').trans (by linarith [hh0 r hr])
              · have hkm : k + 1 = m + 1 := by omega
                rw [hkm]
                exact (hHn r hr _).trans (by linarith))
            (fun k hk1 hk2 => hlow r hr z k hk1 (by omega))
        have hZn : ‖iteratedFDeriv ℝ (m - (i + 1)) (fderiv ℝ (Z r)) z‖ ≤ D₀ ^ (m - i) := by
          rw [norm_iteratedFDeriv_fderiv, show m - (i + 1) + 1 = m - i by omega]
          exact hlow r hr z (m - i) (by omega) (by omega)
        have hpow : D₀ ^ (i + 1) * D₀ ^ (m - i) = D₀ ^ (m + 1) := by
          rw [← pow_add, show i + 1 + (m - i) = m + 1 by omega]
        have hc : (0 : ℝ) ≤ m.choose (i + 1) := Nat.cast_nonneg _
        calc (m.choose (i + 1) : ℝ) *
              ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ (H r) (Z r y)) z‖ *
              ‖iteratedFDeriv ℝ (m - (i + 1)) (fderiv ℝ (Z r)) z‖
            ≤ (m.choose (i + 1) : ℝ) * ((i + 1).factorial * (K + h r) * D₀ ^ (i + 1)) *
                D₀ ^ (m - i) := by
              gcongr
              · exact hFdB
          _ = (K + h r) * ((m.choose (i + 1) : ℝ) * ((i + 1).factorial : ℝ) *
                (D₀ ^ (i + 1) * D₀ ^ (m - i))) := by ring
          _ = (K + h r) * ((m.choose (i + 1) : ℝ) * ((i + 1).factorial : ℝ) * D₀ ^ (m + 1)) := by
              rw [hpow]
      have hs := Finset.sum_le_sum hi
      rw [← Finset.mul_sum] at hs
      linarith
    calc ‖ContinuousLinearMap.compL ℝ B B B‖ * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun y => fderiv ℝ (H r) (Z r y)) z‖ *
          ‖iteratedFDeriv ℝ (m - i) (fderiv ℝ (Z r)) z‖
        ≤ 1 * (K * φ r + (K + h r) * L') := by
          refine mul_le_mul (ContinuousLinearMap.norm_compL_le ℝ B B B) hsum
            (Finset.sum_nonneg fun i _ => by positivity) zero_le_one
      _ = K * φ r + (K + h r) * L' := one_mul _
  -- the integral inequality on `[u1, t]`, with the constant frozen at `u1`
  set A' : ℝ := A + L' * ∫ r in u1..t, h r with hA'
  have hstep : ∀ u ∈ Icc u1 t, φ u ≤ A' + K * ∫ r in u..t, φ r := by
    intro u hu
    have hu0 : u ∈ Icc u0 t := ⟨hu1.1.trans hu.1, hu.2⟩
    have hI : (fun z => ∫ r in u..t, Gi r z) = fun z => 1 - fderiv ℝ (Z u) z := by
      funext y; rw [hvar u y]; abel
    have hIc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => ∫ r in u..t, Gi r z) := by
      rw [hI]; exact contDiff_const.sub ((hZ.1 u).fderiv_right le_rfl)
    have hfd : fderiv ℝ (Z u) = (fun _ => (1 : B →L[ℝ] B)) - fun z => ∫ r in u..t, Gi r z := by
      funext y; simp only [Pi.sub_apply]; exact hvar u y
    have h1 : φ u ≤ 1 + ‖iteratedFDeriv ℝ m (fun z => ∫ r in u..t, Gi r z) z‖ := by
      simp only [hφ]
      rw [← norm_iteratedFDeriv_fderiv, hfd,
        iteratedFDeriv_sub_apply contDiffAt_const (hIc.contDiffAt.of_le (le_top_nat m))]
      have hc : ‖iteratedFDeriv ℝ m (fun _ : B => (1 : B →L[ℝ] B)) z‖ ≤ 1 := by
        rw [iteratedFDeriv_const_of_ne (by omega : m ≠ 0)]
        simp
      linarith [norm_sub_le (iteratedFDeriv ℝ m (fun _ : B => (1 : B →L[ℝ] B)) z)
        (iteratedFDeriv ℝ m (fun z => ∫ r in u..t, Gi r z) z)]
    rw [iteratedFDeriv_integral_param u t m hG.1 hG.2] at h1
    beta_reduce at h1
    have hut : u ≤ t := hu.2
    have hsub : Icc u t ⊆ Icc u0 t := Icc_subset_Icc_left hu0.1
    have h2 : ‖∫ r in u..t, iteratedFDeriv ℝ m (Gi r) z‖ ≤
        ∫ r in u..t, (K * φ r + (K + h r) * L') := by
      refine (intervalIntegral.norm_integral_le_integral_norm hut).trans ?_
      exact intervalIntegral.integral_mono_on hut (hGn.intervalIntegrable _ _)
        (((continuous_const.mul hφc).add ((continuous_const.add hhc).mul
          continuous_const)).intervalIntegrable _ _)
        (fun r hr => hpt r (hsub hr))
    have h3 : ∫ r in u..t, (K * φ r + (K + h r) * L') =
        (K * ∫ r in u..t, φ r) + K * L' * (t - u) + L' * ∫ r in u..t, h r := by
      have e : (fun r => K * φ r + (K + h r) * L') =
          fun r => (K * φ r + K * L') + L' * h r := by funext r; ring
      rw [e, intervalIntegral.integral_add (f := fun r => K * φ r + K * L') (g := fun r => L' * h r)
          ((continuous_const.mul hφc).add
          continuous_const |>.intervalIntegrable _ _)
          ((continuous_const.mul hhc).intervalIntegrable _ _),
        intervalIntegral.integral_add (f := fun r => K * φ r) (g := fun _ => K * L')
          ((continuous_const.mul hφc).intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul L' h]
      ring
    have h4 : K * L' * (t - u) ≤ L' * S := by
      have : K * (t - u) ≤ S := le_trans (mul_le_mul_of_nonneg_left (by linarith [hu0.1]) hK) hKS
      nlinarith
    have h5 : ∫ r in u..t, h r ≤ ∫ r in u1..t, h r := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals (a := u1) (b := u) (c := t)
        (μ := volume) (hhc.intervalIntegrable _ _) (hhc.intervalIntegrable _ _)
      have : 0 ≤ ∫ r in u1..u, h r :=
        intervalIntegral.integral_nonneg hu.1 fun r hr => hh0 r ⟨hu1.1.trans hr.1, hr.2.trans hu.2⟩
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hL'0
    simp only [hA', hA]
    linarith
  have hgr := gronwall_backward hφc hK hstep u1 ⟨le_rfl, hu1.2⟩
  have hKu : K * (t - u1) ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith [hu1.1]) hK) hKS
  have hIh : 0 ≤ ∫ r in u1..t, h r :=
    intervalIntegral.integral_nonneg hu1.2 fun r hr => hh0 r ⟨hu1.1.trans hr.1, hr.2⟩
  have hA'0 : 0 ≤ A' := by positivity
  have hA'le : A' ≤ max A L' * (1 + ∫ r in u1..t, h r) := by
    simp only [hA']
    nlinarith [le_max_left A L', le_max_right A L']
  calc ‖iteratedFDeriv ℝ (m + 1) (Z u1) z‖ = φ u1 := rfl
    _ ≤ A' * exp (K * (t - u1)) := hgr
    _ ≤ A' * exp S := mul_le_mul_of_nonneg_left (exp_le_exp.2 hKu) hA'0
    _ ≤ (max A L' * (1 + ∫ r in u1..t, h r)) * exp S :=
        mul_le_mul_of_nonneg_right hA'le (exp_pos _).le
    _ = exp S * max A L' * (1 + ∫ r in u1..t, h r) := by ring

/-- **Q1 (FlowDerivInt).** -/
theorem flowDerivInt {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [ProperSpace B] :
  ∀ n : ℕ, 2 ≤ n → ∀ S K T : ℝ, 0 ≤ S → 0 ≤ K → 0 ≤ T → ∃ D : ℝ, 0 ≤ D ∧
    ∀ (H Z : ℝ → B → B) (t u0 : ℝ) (h : ℝ → ℝ), JC H → JC Z →
      (∀ u z, fderiv ℝ (Z u) z = 1 - ∫ r in u..t, (fderiv ℝ (H r) (Z r z)).comp (fderiv ℝ (Z r) z)) →
      u0 ≤ t → t - u0 ≤ T → K * (t - u0) ≤ S →
      (∀ r ∈ Icc u0 t, ∀ y j, 1 ≤ j → j < n → ‖iteratedFDeriv ℝ j (H r) y‖ ≤ K) →
      Continuous h → (∀ r ∈ Icc u0 t, ∀ y, ‖iteratedFDeriv ℝ n (H r) y‖ ≤ h r) →
      ∀ u ∈ Icc u0 t, ∀ z, ‖iteratedFDeriv ℝ n (Z u) z‖ ≤ D * (1 + ∫ r in u..t, h r) := by
  intro n hn S K T hS hK _hT
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨D, hD0, hD⟩ := flowDerivInt_core (B := B) m (by omega) hS hK
  exact ⟨D, hD0, fun H Z t u0 h hH hZ hvar hut _ hKS hHb hhc hHn =>
    hD H Z t u0 h hH hZ hvar hut hKS hHb hhc hHn⟩

end KineticRiesz.Impl.LaneD.FlowDerivInt
