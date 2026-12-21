module

public import KineticRiesz.Impl.LaneD.FlowDerivInt
public import KineticRiesz.Impl.LaneD.FdBTop
public import KineticRiesz.Impl.Holtsmark.FlowGronwall

/-!
# B2 / N6-top, the order-`n` Gronwall closure (route L, PRD-37), `n ≥ 2`

Generic, on arbitrary functions (no frozen statement). Setting: a field `H` (`JC`) on `[0,b]`,
`b ≤ T`; for every terminal time `t` the backward characteristics `Z t` (`JC`, with D's variational
identity, as produced by `L4Flow.l4_flow`); smooth data `f₀` with `‖D^j f₀‖ ≤ C0` for `j ≤ n`.
Assume the lower field orders are bounded (`‖D^j H_r‖ ≤ K`, `1 ≤ j < n`), the top order by a function
`h` continuous on `[0,b]`, and the *feedback* hypothesis
`‖D^n (f₀ ∘ Z t 0)‖ ≤ A → h t ≤ cF * A + c0` (the field side, `N6TopField`).
Then `h ≤ M` on `[0,b]`, with `M` depending only on `(n, T, K, C0, cF, c0)` — not on `b`, `H`, `Z`.

Route: A's `FlowDerivInt.flowDerivInt` (top flow order in integral form), D's
`FlowDeriv.flowDeriv_bound` (lower flow orders), D's `FdBTop.norm_iteratedFDeriv_comp_le_top`
(Faà di Bruno affine in the top order), then Holtsmark's `gronwall_integral`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.N6Top

open Set MeasureTheory
open KineticRiesz.Impl.LaneD.JointCont

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [ProperSpace B]

/-- The order-`n` closure (`n ≥ 2`): a uniform bound for the top field order. -/
theorem n6_closure (n : ℕ) (hn : 2 ≤ n) {T K C0 cF c0 : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hC0 : 0 ≤ C0) (hcF : 0 ≤ cF) (hc0 : 0 ≤ c0) :
    ∃ M : ℝ, ∀ (H : ℝ → B → B) (Z : ℝ → ℝ → B → B) (f₀ : B → ℝ) (h : ℝ → ℝ) (b : ℝ),
      0 ≤ b → b ≤ T → JC H → (∀ t, JC (Z t)) →
      (∀ t u z, fderiv ℝ (Z t u) z =
        1 - ∫ r in u..t, (fderiv ℝ (H r) (Z t r z)).comp (fderiv ℝ (Z t r) z)) →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → (∀ j ≤ n, ∀ z, ‖iteratedFDeriv ℝ j f₀ z‖ ≤ C0) →
      (∀ r ∈ Icc 0 b, ∀ y j, 1 ≤ j → j < n → ‖iteratedFDeriv ℝ j (H r) y‖ ≤ K) →
      ContinuousOn h (Icc 0 b) → (∀ r ∈ Icc 0 b, ∀ y, ‖iteratedFDeriv ℝ n (H r) y‖ ≤ h r) →
      (∀ t ∈ Icc 0 b, ∀ A : ℝ, (∀ z, ‖iteratedFDeriv ℝ n (f₀ ∘ Z t 0) z‖ ≤ A) →
        h t ≤ cF * A + c0) →
      ∀ t ∈ Icc 0 b, h t ≤ M := by
  have hKT : 0 ≤ K * T := mul_nonneg hK hT
  obtain ⟨D₀, hD₀1, hD₀⟩ := LaneD.FlowDeriv.flowDeriv_bound (B := B) hKT (n - 1)
  obtain ⟨Dn, hDn0, hDn⟩ := LaneD.FlowDerivInt.flowDerivInt (B := B) n hn (K * T) K T hKT hK hT
  set N : ℝ := (Fintype.card (OrderedFinpartition n) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set L : ℝ := cF * N * C0 * Dn with hL
  set A : ℝ := cF * N * C0 * (D₀ ^ n + Dn) + c0 with hA
  have hL0 : 0 ≤ L := by positivity
  have hD₀0 : 0 ≤ D₀ := zero_le_one.trans hD₀1
  refine ⟨A * Real.exp (L * T), ?_⟩
  intro H Z f₀ h b hb0 hbT hH hZ hvar hf₀ hf₀b hHl hhc hHn hfeed
  have hh0 : ∀ r ∈ Icc 0 b, 0 ≤ h r := fun r hr => (norm_nonneg _).trans (hHn r hr 0)
  -- the clamped top bound, continuous on all of `ℝ`
  set h' : ℝ → ℝ := fun r => h (projIcc 0 b hb0 r) with hh'
  have hh'c : Continuous h' :=
    hhc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun r => (projIcc 0 b hb0 r).2)
  have hh'eq : ∀ r ∈ Icc 0 b, h' r = h r := fun r hr => by
    simp only [hh', projIcc_of_mem hb0 hr]
  -- the integral inequality on `[0,b]`
  have hstep : ∀ t ∈ Icc (0 : ℝ) b, h t ≤ A + L * ∫ r in (0 : ℝ)..t, h r := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc le_rfl ht.2
    have hKS : K * (t - 0) ≤ K * T := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK
    have hHl' : ∀ r ∈ Icc 0 t, ∀ y, ∀ j, 1 ≤ j → j ≤ n - 1 → ‖iteratedFDeriv ℝ j (H r) y‖ ≤ K :=
      fun r hr y j h1 h2 => hHl r (hsub hr) y j h1 (by omega)
    have hlow := hD₀ H (Z t) t 0 K hH (hZ t) (hvar t) hK hKS hHl'
    have htop := hDn H (Z t) t 0 h' hH (hZ t) (hvar t) ht.1 (by linarith [ht.2]) hKS
      (fun r hr y j h1 h2 => hHl r (hsub hr) y j h1 h2) hh'c
      (fun r hr y => (hHn r (hsub hr) y).trans_eq (hh'eq r (hsub hr)).symm)
    have hint : ∫ r in (0 : ℝ)..t, h' r = ∫ r in (0 : ℝ)..t, h r :=
      intervalIntegral.integral_congr fun r hr => by
        rw [uIcc_of_le ht.1] at hr; exact hh'eq r (hsub hr)
    have hI0 : 0 ≤ ∫ r in (0 : ℝ)..t, h r :=
      intervalIntegral.integral_nonneg ht.1 fun r hr => hh0 r (hsub hr)
    set I : ℝ := ∫ r in (0 : ℝ)..t, h r with hI
    have hZs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Z t 0) := (hZ t).1 0
    have hfd : ∀ z, ‖iteratedFDeriv ℝ n (f₀ ∘ Z t 0) z‖ ≤
        N * (C0 * D₀ ^ n + D₀ ^ n * 0 + C0 * (Dn * (1 + I))) := fun z => by
      refine LaneD.FdBTop.norm_iteratedFDeriv_comp_le_top hf₀ hZs hn z hC0 hD₀0 le_rfl
        (by positivity) (fun j hj => hf₀b j hj.le _) ?_ (fun l h1 h2 => ?_) ?_
      · rw [add_zero]; exact hf₀b n le_rfl _
      · exact hlow 0 ⟨le_rfl, ht.1⟩ z l h1 (by omega)
      · have h2 := htop 0 ⟨le_rfl, ht.1⟩ z
        rw [hint] at h2
        exact h2.trans (le_add_of_nonneg_left (pow_nonneg hD₀0 n))
    have h3 := hfeed t ht _ hfd
    have h4 : cF * (N * (C0 * D₀ ^ n + D₀ ^ n * 0 + C0 * (Dn * (1 + I)))) + c0 = A + L * I := by
      simp only [hA, hL]; ring
    linarith
  have hA0 : 0 ≤ A := by positivity
  have hg := Impl.Holtsmark.gronwall_integral hL0 hhc hstep
  intro t ht
  exact (hg t ht).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ht.2.trans hbT) hL0)) hA0)

end KineticRiesz.Impl.LaneE.N6Top
