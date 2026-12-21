module

public import KineticRiesz.Impl.LaneD.ParamInt
public import KineticRiesz.Impl.LaneD.JointCont
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# lem:local, node L2d (part V): quantitative state derivatives of backward flows (lane D)

Source: proof of lem:local, l.9732-9737 and l.9745-9748: homogeneous bounds "from the first-order
variation system at each derivative order", depending only on the order and on the product of the interval
length with the bounds of the field derivatives ("Under `T(1+|λ|CM) ≤ 1` ... bounded independently of `M`").
This replaces the propagator `U(t,u)` of l.9660-9672 (route RD-L2, PRD-28).

* `gronwall_backward`: `φ u ≤ A + K ∫_u^t φ` on `[u₀, t]` gives `φ u ≤ A e^{K (t-u)}`;
* `flowDeriv_bound`: for every order `n` and every `S ≥ 0` there is `D ≥ 1`, depending only on `n` and `S`,
  such that for every field `H` and backward flow `Z` (both `JC`) with the integrated first variation identity
  `D Z_u = 1 - ∫_u^t DH_r(Z_r) ∘ DZ_r dr` (KinFlowQ.rebase applied to L1a's A1 identity),
  `‖D^j H_r‖ ≤ K` for `1 ≤ j ≤ n` on `[u₀, t]` and `K (t - u₀) ≤ S`:
  `‖D^l Z_u z‖ ≤ D^l` for `1 ≤ l ≤ n`, `u ∈ [u₀, t]`.

Hypotheses on arbitrary functions (discharged later by L1a); no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology Real

namespace KineticRiesz.Impl.LaneD.FlowDeriv

open KineticRiesz.Impl.LaneD.ParamInt KineticRiesz.Impl.LaneD.JointCont

/-- Backward Gronwall inequality in integral form. -/
theorem gronwall_backward {φ : ℝ → ℝ} (hφ : Continuous φ) {u0 t A K : ℝ} (hK : 0 ≤ K)
    (h : ∀ u ∈ Icc u0 t, φ u ≤ A + K * ∫ r in u..t, φ r) :
    ∀ u ∈ Icc u0 t, φ u ≤ A * exp (K * (t - u)) := by
  set Φ : ℝ → ℝ := fun u => A + K * ∫ r in u..t, φ r with hΦ
  have hΦd : ∀ u, HasDerivAt Φ (K * -φ u) u := fun u =>
    ((intervalIntegral.integral_hasDerivAt_left (hφ.intervalIntegrable _ _)
      hφ.aestronglyMeasurable.stronglyMeasurableAtFilter hφ.continuousAt).const_mul K).const_add A
  set ψ : ℝ → ℝ := fun u => Φ u * exp (K * u) with hψ
  have hψd : ∀ u, HasDerivAt ψ (K * -φ u * exp (K * u) + Φ u * (exp (K * u) * K)) u := by
    intro u
    have he : HasDerivAt (fun u => exp (K * u)) (exp (K * u) * K) u := by
      have h0 : HasDerivAt (fun u => K * u) K u := by
        simpa using (hasDerivAt_id u).const_mul K
      exact h0.exp
    exact (hΦd u).mul he
  have hmono : MonotoneOn ψ (Icc u0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc u0 t)
      (fun u _ => (hψd u).continuousAt.continuousWithinAt)
      (fun u _ => (hψd u).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [interior_Icc] at hu
    rw [(hψd u).deriv]
    have h1 : φ u ≤ Φ u := h u (Ioo_subset_Icc_self hu)
    have e : K * -φ u * exp (K * u) + Φ u * (exp (K * u) * K) =
        K * exp (K * u) * (Φ u - φ u) := by ring
    rw [e]
    exact mul_nonneg (mul_nonneg hK (exp_pos _).le) (by linarith)
  intro u hu
  have ht : t ∈ Icc u0 t := ⟨hu.1.trans hu.2, le_rfl⟩
  have h1 : ψ u ≤ ψ t := hmono hu ht hu.2
  have hΦt : Φ t = A := by simp [hΦ]
  have h1' : Φ u * exp (K * u) ≤ A * exp (K * t) := by
    have := h1
    simp only [hψ, hΦt] at this
    exact this
  calc φ u ≤ Φ u := h u hu
    _ = Φ u * exp (K * u) * exp (-(K * u)) := by rw [mul_assoc, ← exp_add]; simp
    _ ≤ A * exp (K * t) * exp (-(K * u)) := mul_le_mul_of_nonneg_right h1' (exp_pos _).le
    _ = A * exp (K * (t - u)) := by rw [mul_assoc, ← exp_add]; congr 2; ring

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [ProperSpace B]

omit [ProperSpace B] in
theorem contDiff_compPair : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : (B →L[ℝ] B) × (B →L[ℝ] B) => p.1.comp p.2) :=
  isBoundedBilinearMap_comp.contDiff

omit [ProperSpace B] in
/-- The variational integrand is `JC`. -/
theorem jc_varIntegrand {H Z : ℝ → B → B} (hH : JC H) (hZ : JC Z) :
    JC (fun r z => (fderiv ℝ (H r) (Z r z)).comp (fderiv ℝ (Z r) z)) :=
  JC.comp (JC.const (X := ℝ) contDiff_compPair) (JC.prodMk (JC.comp hH.fderiv hZ) hZ.fderiv)

/-- **Quantitative state derivatives of a backward flow** (homogeneous bounds, l.9732-9748). -/
theorem flowDeriv_bound {S : ℝ} (hS : 0 ≤ S) (n : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (H Z : ℝ → B → B) (t u0 K : ℝ), JC H → JC Z →
      (∀ u z, fderiv ℝ (Z u) z =
        1 - ∫ r in u..t, (fderiv ℝ (H r) (Z r z)).comp (fderiv ℝ (Z r) z)) →
      0 ≤ K → K * (t - u0) ≤ S →
      (∀ r ∈ Icc u0 t, ∀ y, ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j (H r) y‖ ≤ K) →
      ∀ u ∈ Icc u0 t, ∀ z, ∀ l, 1 ≤ l → l ≤ n → ‖iteratedFDeriv ℝ l (Z u) z‖ ≤ D ^ l := by
  induction n with
  | zero =>
    exact ⟨1, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ l h1 h2 => absurd (h1.trans h2) (by omega)⟩
  | succ n ih =>
    obtain ⟨D, hD1, hD⟩ := ih
    set L' : ℝ := ∑ i ∈ Finset.range n,
      (n.choose (i + 1) : ℝ) * ((i + 1).factorial : ℝ) * D ^ (n + 1) with hL'
    have hL'0 : 0 ≤ L' := Finset.sum_nonneg fun i _ => by positivity
    set A : ℝ := 1 + L' * S with hA
    have hA1 : 1 ≤ A := by have := mul_nonneg hL'0 hS; linarith
    refine ⟨max D (A * exp S), le_max_of_le_left hD1, ?_⟩
    intro H Z t u0 K hH hZ hvar hK hKS hHb u hu z l hl1 hl2
    have hDD : 1 ≤ max D (A * exp S) := le_max_of_le_left hD1
    have hHb' : ∀ r ∈ Icc u0 t, ∀ y, ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j (H r) y‖ ≤ K :=
      fun r hr y j h1 h2 => hHb r hr y j h1 (h2.trans (Nat.le_succ n))
    have hlow := hD H Z t u0 K hH hZ hvar hK hKS hHb'
    rcases Nat.lt_or_ge l (n + 1) with hl | hl
    · exact (hlow u hu z l hl1 (by omega)).trans
        (pow_le_pow_left₀ (by linarith) (le_max_left _ _) l)
    have hln : l = n + 1 := le_antisymm hl2 hl
    subst hln
    -- the top-order quantity
    set φ : ℝ → ℝ := fun r => ‖iteratedFDeriv ℝ (n + 1) (Z r) z‖ with hφ
    have hφc : Continuous φ :=
      continuous_norm.comp ((hZ.2 (n + 1)).comp (continuous_id.prodMk continuous_const))
    set Gi : ℝ → B → (B →L[ℝ] B) :=
      fun r z => (fderiv ℝ (H r) (Z r z)).comp (fderiv ℝ (Z r) z) with hGi
    have hG : JC Gi := jc_varIntegrand hH hZ
    have hGn : Continuous (fun r => ‖iteratedFDeriv ℝ n (Gi r) z‖) :=
      continuous_norm.comp ((hG.2 n).comp (continuous_id.prodMk continuous_const))
    -- pointwise bound on the differentiated integrand
    have hpt : ∀ r ∈ Icc u0 t, ‖iteratedFDeriv ℝ n (Gi r) z‖ ≤ K * φ r + K * L' := by
      intro r hr
      have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => fderiv ℝ (H r) (Z r y)) :=
        ((hH.1 r).fderiv_right le_rfl).comp (hZ.1 r)
      have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (Z r)) :=
        (hZ.1 r).fderiv_right le_rfl
      have hLb := (ContinuousLinearMap.compL ℝ B B B).norm_iteratedFDeriv_le_of_bilinear hf hg z
        (le_top_nat n)
      have hGr : Gi r = fun y => ContinuousLinearMap.compL ℝ B B B (fderiv ℝ (H r) (Z r y))
          (fderiv ℝ (Z r) y) := rfl
      rw [hGr]
      refine hLb.trans ?_
      have hsum : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun y => fderiv ℝ (H r) (Z r y)) z‖ *
          ‖iteratedFDeriv ℝ (n - i) (fderiv ℝ (Z r)) z‖ ≤ K * φ r + K * L' := by
        rw [Finset.sum_range_succ']
        have h0 : (n.choose 0 : ℝ) * ‖iteratedFDeriv ℝ 0 (fun y => fderiv ℝ (H r) (Z r y)) z‖ *
            ‖iteratedFDeriv ℝ (n - 0) (fderiv ℝ (Z r)) z‖ ≤ K * φ r := by
          rw [Nat.choose_zero_right, Nat.cast_one, one_mul, norm_iteratedFDeriv_zero,
            Nat.sub_zero, norm_iteratedFDeriv_fderiv]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [← norm_iteratedFDeriv_one]
          exact hHb r hr _ 1 le_rfl (by omega)
        have hi : ∀ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) *
            ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ (H r) (Z r y)) z‖ *
            ‖iteratedFDeriv ℝ (n - (i + 1)) (fderiv ℝ (Z r)) z‖ ≤
              K * ((n.choose (i + 1) : ℝ) * ((i + 1).factorial : ℝ) * D ^ (n + 1)) := by
          intro i hi
          rw [Finset.mem_range] at hi
          have hFdB : ‖iteratedFDeriv ℝ (i + 1) ((fderiv ℝ (H r)) ∘ (Z r)) z‖ ≤
              (i + 1).factorial * K * D ^ (i + 1) :=
            norm_iteratedFDeriv_comp_le ((hH.1 r).fderiv_right le_rfl) (hZ.1 r) (le_top_nat _) z
              (fun k hk => by
                rw [norm_iteratedFDeriv_fderiv]
                exact hHb r hr _ (k + 1) (by omega) (by omega))
              (fun k hk1 hk2 => hlow r hr z k hk1 (by omega))
          have hZn : ‖iteratedFDeriv ℝ (n - (i + 1)) (fderiv ℝ (Z r)) z‖ ≤ D ^ (n - i) := by
            rw [norm_iteratedFDeriv_fderiv, show n - (i + 1) + 1 = n - i by omega]
            exact hlow r hr z (n - i) (by omega) (by omega)
          have hpow : D ^ (i + 1) * D ^ (n - i) = D ^ (n + 1) := by
            rw [← pow_add, show i + 1 + (n - i) = n + 1 by omega]
          have hc : (0 : ℝ) ≤ n.choose (i + 1) := Nat.cast_nonneg _
          calc (n.choose (i + 1) : ℝ) *
                ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ (H r) (Z r y)) z‖ *
                ‖iteratedFDeriv ℝ (n - (i + 1)) (fderiv ℝ (Z r)) z‖
              ≤ (n.choose (i + 1) : ℝ) * ((i + 1).factorial * K * D ^ (i + 1)) * D ^ (n - i) := by
                gcongr
                · exact hFdB
            _ = K * ((n.choose (i + 1) : ℝ) * ((i + 1).factorial : ℝ) *
                  (D ^ (i + 1) * D ^ (n - i))) := by ring
            _ = K * ((n.choose (i + 1) : ℝ) * ((i + 1).factorial : ℝ) * D ^ (n + 1)) := by
                rw [hpow]
        have hs := Finset.sum_le_sum hi
        rw [← Finset.mul_sum] at hs
        linarith
      calc ‖ContinuousLinearMap.compL ℝ B B B‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun y => fderiv ℝ (H r) (Z r y)) z‖ *
            ‖iteratedFDeriv ℝ (n - i) (fderiv ℝ (Z r)) z‖
          ≤ 1 * (K * φ r + K * L') := by
            refine mul_le_mul (ContinuousLinearMap.norm_compL_le ℝ B B B) hsum
              (Finset.sum_nonneg fun i _ => by positivity) zero_le_one
        _ = K * φ r + K * L' := one_mul _
    -- the integral inequality
    have hstep : ∀ u ∈ Icc u0 t, φ u ≤ A + K * ∫ r in u..t, φ r := by
      intro u hu
      have hI : (fun z => ∫ r in u..t, Gi r z) = fun z => 1 - fderiv ℝ (Z u) z := by
        funext y; rw [hvar u y]; abel
      have hIc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => ∫ r in u..t, Gi r z) := by
        rw [hI]; exact contDiff_const.sub ((hZ.1 u).fderiv_right le_rfl)
      have hfd : fderiv ℝ (Z u) = (fun _ => (1 : B →L[ℝ] B)) - fun z => ∫ r in u..t, Gi r z := by
        funext y; simp only [Pi.sub_apply]; exact hvar u y
      have h1 : φ u ≤ 1 + ‖iteratedFDeriv ℝ n (fun z => ∫ r in u..t, Gi r z) z‖ := by
        simp only [hφ]
        rw [← norm_iteratedFDeriv_fderiv, hfd,
          iteratedFDeriv_sub_apply contDiffAt_const (hIc.contDiffAt.of_le (le_top_nat n))]
        have hc : ‖iteratedFDeriv ℝ n (fun _ : B => (1 : B →L[ℝ] B)) z‖ ≤ 1 := by
          rcases Nat.eq_zero_or_pos n with h0 | h0
          · subst h0
            rw [norm_iteratedFDeriv_zero]
            exact ContinuousLinearMap.norm_id_le
          · rw [iteratedFDeriv_const_of_ne h0.ne']
            simp
        linarith [norm_sub_le (iteratedFDeriv ℝ n (fun _ : B => (1 : B →L[ℝ] B)) z)
          (iteratedFDeriv ℝ n (fun z => ∫ r in u..t, Gi r z) z)]
      rw [iteratedFDeriv_integral_param u t n hG.1 hG.2] at h1
      beta_reduce at h1
      have hut : u ≤ t := hu.2
      have hsub : Icc u t ⊆ Icc u0 t := Icc_subset_Icc_left hu.1
      have h2 : ‖∫ r in u..t, iteratedFDeriv ℝ n (Gi r) z‖ ≤
          ∫ r in u..t, (K * φ r + K * L') := by
        refine (intervalIntegral.norm_integral_le_integral_norm hut).trans ?_
        exact intervalIntegral.integral_mono_on hut (hGn.intervalIntegrable _ _)
          (((continuous_const.mul hφc).add continuous_const).intervalIntegrable _ _)
          (fun r hr => hpt r (hsub hr))
      have h3 : ∫ r in u..t, (K * φ r + K * L') =
          (K * ∫ r in u..t, φ r) + K * L' * (t - u) := by
        rw [intervalIntegral.integral_add (f := fun r => K * φ r) (g := fun _ => K * L')
          ((continuous_const.mul hφc).intervalIntegrable _ _)
          intervalIntegrable_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul]
        ring
      have h4 : K * L' * (t - u) ≤ L' * S := by
        have : K * (t - u) ≤ S := le_trans (mul_le_mul_of_nonneg_left (by linarith [hu.1]) hK) hKS
        nlinarith
      simp only [hA]
      linarith
    have hgr := gronwall_backward hφc hK hstep u hu
    have hKu : K * (t - u) ≤ S :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith [hu.1]) hK) hKS
    calc ‖iteratedFDeriv ℝ (n + 1) (Z u) z‖ = φ u := rfl
      _ ≤ A * exp (K * (t - u)) := hgr
      _ ≤ A * exp S := mul_le_mul_of_nonneg_left (exp_le_exp.2 hKu) (by linarith)
      _ ≤ max D (A * exp S) := le_max_right _ _
      _ ≤ max D (A * exp S) ^ (n + 1) := le_self_pow₀ hDD (by omega)

end KineticRiesz.Impl.LaneD.FlowDeriv
