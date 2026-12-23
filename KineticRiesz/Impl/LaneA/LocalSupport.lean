module

public import KineticRiesz.Impl.LaneA.LocalFlowFlow
public import KineticRiesz.Impl.LaneD.TimeCont
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# A, L9 (lem:local clause (2)): compact support, locally uniformly in time

For a solution `f` on `[a, b]`:
- extend its force to all times by `projIcc` (D's `TimeCont`, `FieldPackage`); the kinetic field
  `(x, v) ↦ (v, κ F)` is then `IsSmoothBddField`, so L1a gives characteristics `Y, Yi`;
- `f` is constant along characteristics (equation + chain rule + uniqueness of one-sided derivatives);
- a point of `supp f_t` comes from `supp f₀` along a characteristic with bounded acceleration.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA.LocalUniq

open Set MeasureTheory Filter Topology
open scoped ContDiff
open KineticRiesz KineticRiesz.LaneA.LocalFlow

section Kin

variable {d : ℕ}

/-- A kinetic field `(x, v) ↦ (v, κ G t x)` with `G` jointly `C^∞` and all derivatives bounded. -/
theorem kin_isSmoothBddField {G : ℝ → Pos d → Pos d} (hG : IsJC G)
    (hGb : ∀ j : ℕ, ∃ C : ℝ, ∀ t x, ‖iteratedFDeriv ℝ j (G t) x‖ ≤ C) (κ : ℝ) :
    IsSmoothBddField (fun t (p : Phase d) => (p.2, κ • G t p.1)) := by
  let L₁ : Phase d →L[ℝ] Phase d :=
    (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)).comp (ContinuousLinearMap.snd ℝ (Pos d) (Pos d))
  let L₂ : Pos d →L[ℝ] Phase d := κ • ContinuousLinearMap.inr ℝ (Pos d) (Pos d)
  let π : Phase d →L[ℝ] Pos d := ContinuousLinearMap.fst ℝ (Pos d) (Pos d)
  have e : (fun t (p : Phase d) => (p.2, κ • G t p.1)) = fun t p => L₁ p + L₂ (G t (π p)) := by
    funext t p
    refine Prod.ext ?_ ?_ <;> simp [L₁, L₂, π]
  have hA : IsJC (fun (_ : ℝ) (p : Phase d) => L₁ p) := isJC_const L₁.contDiff
  have hB : IsJC (fun t (p : Phase d) => L₂ (G t (π p))) := isJC_clm_comp L₂ (isJC_comp_clm π hG)
  have hJ := isJC_add hA hB
  rw [e]
  refine ⟨hJ.1, hJ.2, fun j hj => ?_⟩
  obtain ⟨Cj, hCj⟩ := hGb j
  refine ⟨‖L₁‖ + ‖L₂‖ * Cj, fun t p => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  show ‖iteratedFDeriv ℝ j ((fun p => L₁ p) + fun p => L₂ (G t (π p))) p‖ ≤ _
  rw [iteratedFDeriv_add_apply (f := fun p => L₁ p) (g := fun p => L₂ (G t (π p)))
    (L₁.contDiff.contDiffAt.of_le hj') ((hB.1 t).contDiffAt.of_le hj')]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- linear part
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [← norm_iteratedFDeriv_fderiv]
    have hf : fderiv ℝ (fun p => L₁ p) = fun _ => L₁ := funext fun _ => L₁.fderiv
    rw [hf]
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; rw [norm_iteratedFDeriv_zero]
    · rw [iteratedFDeriv_const_of_ne (by omega)]
      simp
  refine (L₂.norm_iteratedFDeriv_comp_left (f := fun p => G t (π p))
    ((hG.1 t).comp π.contDiff).contDiffAt hj').trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [show (fun p => G t (π p)) = G t ∘ π from rfl, π.iteratedFDeriv_comp_right (hG.1 t) p hj']
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _i : Fin j, ‖π‖ ≤ 1 := by
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg π) (ContinuousLinearMap.norm_fst_le ℝ _ _)
  calc ‖iteratedFDeriv ℝ j (G t) (π p)‖ * ∏ _i : Fin j, ‖π‖
      ≤ ‖iteratedFDeriv ℝ j (G t) (π p)‖ * 1 := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ ≤ Cj := by rw [mul_one]; exact hCj t (π p)

end Kin

section Const

variable {d : ℕ}

/-- A function that is `C^∞` on `[a, b] × Phase` and transported by a field `E`, evaluated along an
integral curve of `(1, E)`, is constant on `[a, b]`. -/
theorem const_along {a b : ℝ} (hab : a < b) {f : ℝ → Phase d → ℝ}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f) (Icc a b ×ˢ univ))
    {E : ℝ → Phase d → Phase d}
    (heq : ∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u => f u z) (-(fderiv ℝ (f t) z (E t z)))
      (Icc a b) t)
    {γ : ℝ → Phase d} (hγ : ∀ u, HasDerivAt γ (E u (γ u)) u) :
    ∀ u ∈ Icc a b, f u (γ u) = f a (γ a) := by
  have hS : ∀ u ∈ Icc a b, HasDerivWithinAt (fun u => f u (γ u)) 0 (Icc a b) u := by
    intro u hu
    have hdiff : DifferentiableWithinAt ℝ (Function.uncurry f) (Icc a b ×ˢ univ) (u, γ u) :=
      (hf.differentiableOn (by simp)) _ ⟨hu, mem_univ _⟩
    set D := fderivWithin ℝ (Function.uncurry f) (Icc a b ×ˢ univ) (u, γ u)
    have hD : HasFDerivWithinAt (Function.uncurry f) D (Icc a b ×ˢ univ) (u, γ u) :=
      hdiff.hasFDerivWithinAt
    -- time partial
    have ht : HasDerivWithinAt (fun u' => f u' (γ u)) (D (1, 0)) (Icc a b) u := by
      have hc : HasDerivWithinAt (fun u' : ℝ => (u', γ u)) ((1 : ℝ), (0 : Phase d)) (Icc a b) u :=
        ((hasDerivAt_id u).prodMk (hasDerivAt_const u (γ u))).hasDerivWithinAt
      exact hD.comp_hasDerivWithinAt u hc (fun u' hu' => (show (u', γ u) ∈ Icc a b ×ˢ (univ : Set (Phase d)) from ⟨hu', mem_univ _⟩))
    have ht' : D (1, 0) = -(fderiv ℝ (f u) (γ u) (E u (γ u))) :=
      (uniqueDiffOn_Icc hab u hu).eq_deriv _ ht (heq u hu (γ u))
    -- space partial
    have hx : HasFDerivAt (f u) (D.comp ((0 : Phase d →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)))
        (γ u) := by
      have hc : HasFDerivAt (fun z' : Phase d => (u, z'))
          ((0 : Phase d →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)) (γ u) :=
        (hasFDerivAt_const u (γ u)).prodMk (hasFDerivAt_id (γ u))
      have := hD.comp (γ u) (hc.hasFDerivWithinAt (s := univ))
        (fun z' _ => (show (u, z') ∈ Icc a b ×ˢ (univ : Set (Phase d)) from ⟨hu, mem_univ z'⟩))
      exact hasFDerivWithinAt_univ.1 this
    have hx' : fderiv ℝ (f u) (γ u) = D.comp ((0 : Phase d →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)) :=
      hx.fderiv
    -- the curve
    have hcurve : HasDerivAt (fun u' => (u', γ u')) ((1 : ℝ), E u (γ u)) u :=
      (hasDerivAt_id u).prodMk (hγ u)
    have hall := hD.comp_hasDerivWithinAt u hcurve.hasDerivWithinAt
      (fun u' hu' => (show (u', γ u') ∈ Icc a b ×ˢ (univ : Set (Phase d)) from ⟨hu', mem_univ _⟩))
    have hval : D ((1 : ℝ), E u (γ u)) = 0 := by
      have e : ((1 : ℝ), E u (γ u)) = ((1 : ℝ), (0 : Phase d)) + ((0 : ℝ), E u (γ u)) := by simp
      have e2 : D ((0 : ℝ), E u (γ u)) = fderiv ℝ (f u) (γ u) (E u (γ u)) := by
        rw [hx']; simp
      rw [e, map_add, ht', e2, neg_add_cancel]
    rw [← hval]
    exact hall
  have hcont : ContinuousOn (fun u => f u (γ u)) (Icc a b) := fun u hu =>
    (hS u hu).continuousWithinAt
  exact constant_of_has_deriv_right_zero hcont fun u hu =>
    (hS u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu)

end Const

section Support

variable {d : ℕ}

theorem abs_le_of_mem_uIoc' {u t : ℝ} (hu : u ∈ uIoc 0 t) : |u| ≤ |t| := by
  rcases le_total 0 t with h | h
  · rw [uIoc_of_le h] at hu
    rw [abs_of_nonneg hu.1.le, abs_of_nonneg h]; exact hu.2
  · rw [uIoc_of_ge h] at hu
    rw [abs_of_nonpos hu.2, abs_of_nonpos h]; linarith [hu.1]

/-- L9: compact support locally uniformly in time (`lem_local` clause (2), verbatim). -/
theorem lemLocal_support {d : ℕ} (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (f₀ : Phase d → ℝ) :
    HasCompactSupport f₀ → ∀ (κ a b : ℝ), a ≤ 0 → 0 ≤ b →
      ∀ (f : ℝ → Phase d → ℝ), IsSmoothRieszSol s κ f₀ a b f →
        ∃ R : ℝ, ∀ t ∈ Icc a b, tsupport (f t) ⊆ Metric.closedBall 0 R := by
  intro hc κ a b ha hb f hf
  have hf' : IsSmoothRieszSolExt s κ (fun _ _ => 0) f₀ a b f := hf
  obtain ⟨R0, hR0⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Phase d)
  rcases eq_or_lt_of_le (ha.trans hb) with hab | hab
  · refine ⟨R0, fun t ht => ?_⟩
    have h0 : t = 0 := by have := ht.1; have := ht.2; linarith
    subst h0
    rw [hf'.initial]
    exact hR0
  have hsl : ∀ i : Icc a b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i) := fun i => by
    have := hf'.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (s := univ)
      (fun z _ => (show ((i : ℝ), z) ∈ Icc a b ×ˢ (univ : Set (Phase d)) from ⟨i.2, mem_univ z⟩))
    exact contDiffOn_univ.1 this
  have hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ (i : Icc a b) z,
      ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (f i) z‖ ≤ C := fun k L => by
    obtain ⟨C, hC⟩ := hf'.decay k L
    exact ⟨C, fun i z => hC i i.2 z k le_rfl⟩
  set F : ℝ → Pos d → Pos d := fun t => rieszFieldSmooth s (f (projIcc a b hab.le t)) with hFdef
  have hFs : ∀ t, ContDiff ℝ ∞ (F t) := fun t =>
    KineticRiesz.Impl.LaneD.FieldPackage.contDiff_rieszFieldSmooth hs hsl hdec (projIcc a b hab.le t)
  have hFb : ∀ j : ℕ, ∃ C : ℝ, ∀ t x, ‖iteratedFDeriv ℝ j (F t) x‖ ≤ C := fun j => by
    obtain ⟨B, hB⟩ := KineticRiesz.Impl.LaneD.FieldPackage.bdd_iteratedFDeriv_rieszFieldSmooth
      hs hsl hdec j
    exact ⟨B, fun t x => hB _ x⟩
  have hFJ : IsJC F := ⟨hFs, fun j =>
    KineticRiesz.Impl.LaneD.TimeCont.continuous_iteratedFDeriv_rieszFieldSmooth_projIcc hs hab
      hf'.smooth hf'.decay j⟩
  set H : ℝ → Phase d → Phase d := fun t p => (p.2, κ • F t p.1) with hHdef
  have hH : IsSmoothBddField H := kin_isSmoothBddField hFJ hFb κ
  obtain ⟨Y, Yi, hYeq, -, hinv, hYs, hYc, -, -, -, -⟩ := flow_smooth hH
  have hYJ : IsJC Y := ⟨fun t => (hYs t).1, hYc⟩
  obtain ⟨B, hB⟩ := hFb 0
  have hB' : ∀ t x, ‖F t x‖ ≤ B := fun t x => by simpa [norm_iteratedFDeriv_zero] using hB t x
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB' 0 0)
  have hHc : Continuous (fun p : ℝ × Phase d => H p.1 p.2) := hH.isJC.continuous
  have hcurv : ∀ w, Continuous (fun u => H u (Y u w)) := fun w =>
    hHc.comp (continuous_id.prodMk (hYJ.continuous.comp (continuous_id.prodMk continuous_const)))
  have hint : ∀ w s', IntervalIntegrable (fun u => H u (Y u w)) volume 0 s' := fun w s' =>
    (hcurv w).intervalIntegrable 0 s'
  have hv : ∀ w u, (Y u w).2 = w.2 + ∫ r in (0 : ℝ)..u, κ • F r (Y r w).1 := fun w u => by
    have h := congrArg (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)) (hYeq u w)
    rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hint w u)] at h
    simpa [H] using h
  have hvb : ∀ w u, ‖(Y u w).2‖ ≤ ‖w‖ + |κ| * B * |u| := fun w u => by
    rw [hv w u]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u) (C := |κ| * B)
      (f := fun r => κ • F r (Y r w).1) (fun r _ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB' _ _) (abs_nonneg _))
    rw [sub_zero] at h1
    exact (norm_add_le _ _).trans (add_le_add (norm_snd_le w) h1)
  set T := b - a
  refine ⟨R0 + (R0 + |κ| * B * T + |κ| * B) * T, fun t ht => ?_⟩
  have htT : |t| ≤ T := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
  have hz' : f t z ≠ 0 := hz
  set w := Yi t z
  have hzw : Y t w = z := (hinv t).2 z
  have hY0 : Y 0 w = w := by rw [hYeq 0 w, intervalIntegral.integral_same, add_zero]
  have hderiv : ∀ u, HasDerivAt (fun u => Y u w) (H u (Y u w)) u := fun u => by
    have h := ((hcurv w).integral_hasStrictDerivAt 0 u).hasDerivAt.const_add w
    have e : (fun u => Y u w) = fun u => w + ∫ r in (0 : ℝ)..u, H r (Y r w) :=
      funext fun u => hYeq u w
    rw [e]
    exact h
  have hEq : ∀ u ∈ Icc a b, ∀ z', HasDerivWithinAt (fun u' => f u' z')
      (-(fderiv ℝ (f u) z' (H u z'))) (Icc a b) u := fun u hu z' => by
    have h := hf'.equation u hu z'
    have hP : ((projIcc a b hab.le u : Icc a b) : ℝ) = u := by
      rw [projIcc_of_mem hab.le hu]
    simpa [H, hFdef, hP] using h
  have hconst := const_along hab hf'.smooth hEq hderiv
  have h0mem : (0 : ℝ) ∈ Icc a b := ⟨ha, hb⟩
  have hval : f t z = f₀ w := by
    have h1 := hconst t ht
    have h2 := hconst 0 h0mem
    rw [← hzw, h1, ← h2, hY0, hf'.initial]
  have hw : ‖w‖ ≤ R0 := by
    have : w ∈ tsupport f₀ := subset_tsupport _ (by rw [Function.mem_support, ← hval]; exact hz')
    simpa using hR0 this
  have hpos : ‖z - w‖ ≤ (R0 + |κ| * B * T + |κ| * B) * |t| := by
    rw [← hzw, hYeq t w, add_sub_cancel_left]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := R0 + |κ| * B * T + |κ| * B) (f := fun u => H u (Y u w)) (fun u hu => by
        have hu' : |u| ≤ T := (abs_le_of_mem_uIoc' hu).trans htT
        refine norm_prod_le_iff.2 ⟨?_, ?_⟩
        · show ‖(Y u w).2‖ ≤ _
          have h1 := hvb w u
          have h2 : |κ| * B * |u| ≤ |κ| * B * T :=
            mul_le_mul_of_nonneg_left hu' (mul_nonneg (abs_nonneg _) hB0)
          have h3 : 0 ≤ |κ| * B := mul_nonneg (abs_nonneg _) hB0
          linarith
        · show ‖κ • F u (Y u w).1‖ ≤ _
          rw [norm_smul, Real.norm_eq_abs]
          have h1 := mul_le_mul_of_nonneg_left (hB' u (Y u w).1) (abs_nonneg κ)
          have h2 : 0 ≤ R0 := (norm_nonneg _).trans hw
          have h3 : 0 ≤ |κ| * B * T :=
            mul_nonneg (mul_nonneg (abs_nonneg _) hB0) ((abs_nonneg t).trans htT)
          linarith)
    rwa [sub_zero] at this
  rw [Metric.mem_closedBall, dist_zero_right]
  have hV : 0 ≤ R0 + |κ| * B * T + |κ| * B := by
    have h2 : 0 ≤ R0 := (norm_nonneg _).trans hw
    have h3 : 0 ≤ |κ| * B * T :=
      mul_nonneg (mul_nonneg (abs_nonneg _) hB0) ((abs_nonneg t).trans htT)
    have h4 : 0 ≤ |κ| * B := mul_nonneg (abs_nonneg _) hB0
    linarith
  calc ‖z‖ = ‖w + (z - w)‖ := by congr 1; abel
    _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le _ _
    _ ≤ R0 + (R0 + |κ| * B * T + |κ| * B) * T := add_le_add hw
        (hpos.trans (mul_le_mul_of_nonneg_left htT hV))

end Support

end KineticRiesz.LaneA.LocalUniq
