module

public import KineticRiesz.Impl.LaneA.LocalSupport
public import KineticRiesz.Impl.LaneD.FlowDeriv
public import KineticRiesz.Impl.LaneD.FieldPackage

/-!
# lem:local hDer (F's L7 binder, cc01561f…), author A, reviewer D

On `[a, b] ∋ 0` of length `≤ T`, force derivatives through order six bounded by `B` give a bound `M` on the
phase derivatives of the solution through order six. `M` depends only on `(g, κ, B, T)`.

Route (D's LEM_LOCAL_PLAN §11(d)/§16):
- `f t = g ∘ Yi t` along the characteristics of `(v, κ F_t(x))`. The force is extended to all times by `projIcc`.
  This uses A's staged `LocalUniq.const_along` and `kin_isSmoothBddField` and L1a's `flow_smooth`, the same set-up as `lemLocal_support`.
- `Z_u = Y_u ∘ Yi_t` satisfies the backward variational identity `DZ_u = 1 - ∫_u^t DH_r(Z_r) DZ_r` (from A1).
  For `t < 0`, use its time reflection.
- D's staged `FlowDeriv.flowDeriv_bound` at `S = (1 + |κ||B|) max T 0`, with `n = 6`, gives
  `‖D^l Yi_t‖ ≤ D^l`.
- Faà di Bruno (`norm_iteratedFDeriv_comp_le`) then gives `‖D^j (g ∘ Yi_t)‖ ≤ j! C_g D^j`.
Nothing from L4 is used.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneA

open Set MeasureTheory Filter Topology
open scoped ContDiff
open KineticRiesz KineticRiesz.LaneA.LocalFlow KineticRiesz.LaneA.LocalUniq
  KineticRiesz.Impl.LaneD.JointCont KineticRiesz.Impl.LaneD.FlowDeriv

variable {d : ℕ}

/-- Pointwise derivative bound for a kinetic field. -/
theorem kin_iteratedFDeriv_le {G : Pos d → Pos d} (hG : ContDiff ℝ ∞ G) (κ : ℝ) {j : ℕ}
    (hj : 1 ≤ j) (p : Phase d) :
    ‖iteratedFDeriv ℝ j (fun p : Phase d => (p.2, κ • G p.1)) p‖ ≤
      1 + |κ| * ‖iteratedFDeriv ℝ j G p.1‖ := by
  let L₁ : Phase d →L[ℝ] Phase d :=
    (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)).comp (ContinuousLinearMap.snd ℝ (Pos d) (Pos d))
  let L₂ : Pos d →L[ℝ] Phase d := κ • ContinuousLinearMap.inr ℝ (Pos d) (Pos d)
  let π : Phase d →L[ℝ] Pos d := ContinuousLinearMap.fst ℝ (Pos d) (Pos d)
  have e : (fun (p : Phase d) => (p.2, κ • G p.1)) = fun p => L₁ p + L₂ (G (π p)) := by
    funext p
    refine Prod.ext ?_ ?_ <;> simp [L₁, L₂, π]
  have hj' : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  rw [e]
  show ‖iteratedFDeriv ℝ j ((fun p => L₁ p) + fun p => L₂ (G (π p))) p‖ ≤ _
  rw [iteratedFDeriv_add_apply (f := fun p => L₁ p) (g := fun p => L₂ (G (π p)))
    (L₁.contDiff.contDiffAt.of_le hj') ((L₂.contDiff.comp (hG.comp π.contDiff)).contDiffAt.of_le hj')]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [← norm_iteratedFDeriv_fderiv]
    have hf : fderiv ℝ (fun p => L₁ p) = fun _ => L₁ := funext fun _ => L₁.fderiv
    rw [hf]
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      rw [norm_iteratedFDeriv_zero]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc ‖ContinuousLinearMap.inl ℝ (Pos d) (Pos d)‖ * ‖ContinuousLinearMap.snd ℝ (Pos d) (Pos d)‖
          ≤ 1 * 1 := mul_le_mul (ContinuousLinearMap.norm_inl_le_one ℝ _ _)
            (ContinuousLinearMap.norm_snd_le ℝ _ _) (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [iteratedFDeriv_const_of_ne (by omega)]
      simp
  refine (L₂.norm_iteratedFDeriv_comp_left (f := fun p => G (π p))
    (hG.comp π.contDiff).contDiffAt hj').trans ?_
  have hL₂ : ‖L₂‖ ≤ |κ| := by
    refine (norm_smul_le κ (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg κ) (ContinuousLinearMap.norm_inr_le_one ℝ _ _)
  rw [show (fun p => G (π p)) = G ∘ π from rfl, π.iteratedFDeriv_comp_right hG p hj']
  have hprod : ∏ _i : Fin j, ‖π‖ ≤ 1 := by
    rw [Finset.prod_const]
    exact pow_le_one₀ (ContinuousLinearMap.opNorm_nonneg π) (ContinuousLinearMap.norm_fst_le ℝ _ _)
  have h1 : ‖(iteratedFDeriv ℝ j G (π p)).compContinuousLinearMap fun _ => π‖ ≤
      ‖iteratedFDeriv ℝ j G p.1‖ :=
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      (by simpa [π] using mul_le_of_le_one_right (norm_nonneg _) hprod)
  exact mul_le_mul hL₂ h1 (norm_nonneg _) (abs_nonneg κ)

/-- The backward variational identity for `Z_u = Y_u ∘ Yi_t`, from the forward identity (A1). -/
theorem var_backward {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H Y Yi : ℝ → E → E} (hHJ : JC H) (hYJ : JC Y)
    (hYi : ∀ t, ContDiff ℝ ∞ (Yi t)) (hinv : ∀ t z, Y t (Yi t z) = z)
    (hA1 : ∀ t z, fderiv ℝ (Y t) z = ContinuousLinearMap.id ℝ (E) +
      ∫ u in (0 : ℝ)..t, (fderiv ℝ (H u) (Y u z)).comp (fderiv ℝ (Y u) z)) (t : ℝ) :
    ∀ u z, fderiv ℝ (Y u ∘ Yi t) z =
      1 - ∫ r in u..t, (fderiv ℝ (H r) ((Y r ∘ Yi t) z)).comp (fderiv ℝ (Y r ∘ Yi t) z) := by
  intro u z
  set w := Yi t z
  set P := fderiv ℝ (Yi t) z
  have hdY : ∀ r, DifferentiableAt ℝ (Y r) w := fun r => (hYJ.1 r).differentiable (by simp) w
  have hdYi : DifferentiableAt ℝ (Yi t) z := (hYi t).differentiable (by simp) z
  have hchain : ∀ r, fderiv ℝ (Y r ∘ Yi t) z = (fderiv ℝ (Y r) w).comp P := fun r =>
    fderiv_comp z (hdY r) hdYi
  set Gr : ℝ → E →L[ℝ] E := fun r => (fderiv ℝ (H r) (Y r w)).comp (fderiv ℝ (Y r) w)
  have hGc : Continuous Gr := by
    have h1 : Continuous fun r => fderiv ℝ (H r) (Y r w) :=
      (hHJ.fderiv.continuous).comp (continuous_id.prodMk
        (hYJ.continuous.comp (continuous_id.prodMk continuous_const)))
    have h2 : Continuous fun r => fderiv ℝ (Y r) w :=
      (hYJ.fderiv.continuous).comp (continuous_id.prodMk continuous_const)
    exact (isBoundedBilinearMap_comp.continuous).comp (h1.prodMk h2)
  have hint : ∀ a b, IntervalIntegrable Gr volume a b := fun a b => hGc.intervalIntegrable a b
  -- `D(Y_t)(w) ∘ P = 1`
  have hone : (fderiv ℝ (Y t) w).comp P = 1 := by
    have h := hchain t
    have hid : (Y t ∘ Yi t) = id := funext fun z => hinv t z
    rw [hid, fderiv_id] at h
    exact h.symm
  -- precomposition with `P` is a CLM
  set Lp : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ (E) (E) (E)).flip P
  have hLp : ∀ A, Lp A = A.comp P := fun A => rfl
  have hu : (fderiv ℝ (Y u) w).comp P = P + Lp (∫ r in (0 : ℝ)..u, Gr r) := by
    rw [hA1 u w, hLp, ContinuousLinearMap.add_comp, ContinuousLinearMap.id_comp]
  have ht : (1 : E →L[ℝ] E) = P + Lp (∫ r in (0 : ℝ)..t, Gr r) := by
    rw [← hone, hA1 t w, hLp, ContinuousLinearMap.add_comp, ContinuousLinearMap.id_comp]
  have hsplit : (∫ r in (0 : ℝ)..t, Gr r) = (∫ r in (0 : ℝ)..u, Gr r) + ∫ r in u..t, Gr r :=
    (intervalIntegral.integral_add_adjacent_intervals (hint 0 u) (hint u t)).symm
  have hrhs : (∫ r in u..t, (fderiv ℝ (H r) ((Y r ∘ Yi t) z)).comp (fderiv ℝ (Y r ∘ Yi t) z)) =
      Lp (∫ r in u..t, Gr r) := by
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm Lp (hint u t)]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [Function.comp_apply, hchain r, hLp, Gr, w, P]
    rfl
  rw [hchain u, hrhs, hu, ht, hsplit, map_add]
  abel

/-- Time reflection of a backward variational identity. -/
theorem var_reflect {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H Z : ℝ → E → E} {t : ℝ} (hHJ : JC H)
    (hvar : ∀ u z, fderiv ℝ (Z u) z =
      1 - ∫ r in u..t, (fderiv ℝ (H r) (Z r z)).comp (fderiv ℝ (Z r) z)) :
    ∀ u z, fderiv ℝ (Z (-u)) z =
      1 - ∫ r in u..(-t), (fderiv ℝ (fun p => -H (-r) p) (Z (-r) z)).comp (fderiv ℝ (Z (-r)) z) := by
  intro u z
  set G : ℝ → E →L[ℝ] E := fun r => (fderiv ℝ (H r) (Z r z)).comp (fderiv ℝ (Z r) z) with hGdef
  have hneg : ∀ r, (fderiv ℝ (fun p => -H (-r) p) (Z (-r) z)).comp (fderiv ℝ (Z (-r)) z) = -G (-r) := by
    intro r
    have hd : DifferentiableAt ℝ (H (-r)) (Z (-r) z) := (hHJ.1 (-r)).differentiable (by simp) _
    rw [show (fun p => -H (-r) p) = -H (-r) from rfl, fderiv_neg, hGdef]
    simp [ContinuousLinearMap.neg_comp]
  simp_rw [hneg]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg (fun r => G r), neg_neg,
    hvar (-u) z, ← intervalIntegral.integral_symm]

theorem jc_reflect {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Z : ℝ → E → E}
    (hZ : JC Z) : JC (fun u => Z (-u)) :=
  ⟨fun u => hZ.1 (-u), fun j => (hZ.2 j).comp (continuous_neg.prodMap continuous_id)⟩

theorem jc_neg_reflect {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : ℝ → E → E}
    (hH : JC H) : JC (fun r => fun p => -H (-r) p) := by
  have h := JC.comp (JC.const (X := ℝ) (contDiff_neg (𝕜 := ℝ) (F := E))) (jc_reflect hH)
  exact h

/-- **lem:local hDer** (the type is byte-identical to the `hDer` binder of F's L7 interface, cc01561f…). -/
theorem lemLocal_der {d : ℕ} (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∀ (κ : ℝ) (g : Phase d → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g →
      HasCompactSupport g → ∀ R B T : ℝ, ∃ M : ℝ, ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → b - a ≤ T →
      ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ g a b f →
      (∀ t ∈ Icc a b, tsupport (f t) ⊆ Metric.closedBall 0 R ∧
        ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B) →
      ∀ t ∈ Icc a b, ∀ j ≤ 6, ∀ z, ‖iteratedFDeriv ℝ j (f t) z‖ ≤ M := by
  intro κ g hg hgc R B T
  -- bounds on `g`
  have hgi : ∀ i : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ i g z‖ ≤ C := fun i =>
    (hg.continuous_iteratedFDeriv (le_top_nat i)).bounded_above_of_compact_support
      (hgc.iteratedFDeriv i)
  choose Ci hCi using hgi
  set Cg : ℝ := ∑ i ∈ Finset.range 7, max (Ci i) 0 with hCg
  have hCg0 : 0 ≤ Cg := Finset.sum_nonneg fun i _ => le_max_right _ _
  have hgb : ∀ i ≤ 6, ∀ z, ‖iteratedFDeriv ℝ i g z‖ ≤ Cg := fun i hi z =>
    (hCi i z).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (f := fun i => max (Ci i) 0) (fun i _ => le_max_right _ _)
        (Finset.mem_range.2 (by omega))))
  set K : ℝ := 1 + |κ| * |B| with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨D, hD1, hD⟩ := flowDeriv_bound (B := Phase d) (S := K * max T 0) (by positivity) 6
  have hD0 : 0 ≤ D := by linarith
  refine ⟨720 * Cg * D ^ 6, ?_⟩
  intro a b ha hb hT f hf hbd t ht j hj z
  have hf' : IsSmoothRieszSolExt s κ (fun _ _ => 0) g a b f := hf
  have hM : Cg ≤ 720 * Cg * D ^ 6 := by
    have : 1 ≤ D ^ 6 := one_le_pow₀ hD1
    nlinarith
  -- the final Faà di Bruno step, given a smooth `W` with `f t = g ∘ W` and flow bounds
  have hfinal : ∀ W : Phase d → Phase d, ContDiff ℝ ∞ W → (∀ z, f t z = g (W z)) →
      (∀ l, 1 ≤ l → l ≤ 6 → ∀ z, ‖iteratedFDeriv ℝ l W z‖ ≤ D ^ l) →
      ‖iteratedFDeriv ℝ j (f t) z‖ ≤ 720 * Cg * D ^ 6 := by
    intro W hW hfw hWb
    have he : f t = g ∘ W := funext hfw
    rw [he]
    refine (norm_iteratedFDeriv_comp_le hg hW (le_top_nat j) z (C := Cg) (D := D)
      (fun i hi => hgb i (by omega) _) (fun i hi1 hi2 => hWb i hi1 (by omega) z)).trans ?_
    have hfac : (j.factorial : ℝ) ≤ 720 := by
      have : j.factorial ≤ (6 : ℕ).factorial := Nat.factorial_le hj
      exact_mod_cast this.trans (by decide)
    have hpow : D ^ j ≤ D ^ 6 := pow_le_pow_right₀ hD1 hj
    gcongr
  rcases eq_or_lt_of_le (ha.trans hb) with hab | hab
  · -- degenerate interval: `t = 0`, `f 0 = g`
    have h0 : t = 0 := by have := ht.1; have := ht.2; linarith
    subst h0
    rw [hf'.initial]
    exact (hgb j hj z).trans hM
  -- the extended force and the kinetic field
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
  obtain ⟨Y, Yi, hYeq, -, hinv, hYs, hYc, -, hA1, -, -⟩ := flow_smooth hH
  have hYJ : JC Y := ⟨fun t => (hYs t).1, hYc⟩
  have hHJ : JC H := ⟨hH.1, hH.2.1⟩
  -- field bound on `[a, b]`
  have hHb : ∀ r ∈ Icc a b, ∀ y, ∀ j, 1 ≤ j → j ≤ 6 → ‖iteratedFDeriv ℝ j (H r) y‖ ≤ K := by
    intro r hr y j hj1 hj6
    refine (kin_iteratedFDeriv_le (hFs r) κ hj1 y).trans ?_
    have hP : ((projIcc a b hab.le r : Icc a b) : ℝ) = r := by rw [projIcc_of_mem hab.le hr]
    have hb' : ‖iteratedFDeriv ℝ j (F r) y.1‖ ≤ B := by
      have := (hbd r hr).2 j hj6 y.1
      simpa [hFdef, hP] using this
    have : |κ| * ‖iteratedFDeriv ℝ j (F r) y.1‖ ≤ |κ| * |B| :=
      mul_le_mul_of_nonneg_left (hb'.trans (le_abs_self B)) (abs_nonneg κ)
    linarith
  -- `f` is constant along characteristics
  have hderiv : ∀ w u, HasDerivAt (fun u => Y u w) (H u (Y u w)) u := fun w u => by
    have hc : Continuous (fun u => H u (Y u w)) :=
      hHJ.continuous.comp (continuous_id.prodMk (hYJ.continuous.comp
        (continuous_id.prodMk continuous_const)))
    have h := (hc.integral_hasStrictDerivAt 0 u).hasDerivAt.const_add w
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
  have hY0 : ∀ w, Y 0 w = w := fun w => by
    rw [hYeq 0 w, intervalIntegral.integral_same, add_zero]
  have hval : ∀ z, f t z = g (Yi t z) := by
    intro z
    have hconst := const_along hab hf'.smooth hEq (hderiv (Yi t z))
    have h0mem : (0 : ℝ) ∈ Icc a b := ⟨ha, hb⟩
    have h1 := hconst t ht
    have h2 := hconst 0 h0mem
    rw [(hinv t).2 z] at h1
    rw [h1, ← h2, hY0, hf'.initial]
  -- flow bounds
  set Z : ℝ → Phase d → Phase d := fun u => Y u ∘ Yi t with hZdef
  have hZJ : JC Z := JC.comp hYJ (JC.const (hYs t).2)
  have hvar := var_backward hHJ hYJ (fun t => (hYs t).2) (fun t z => (hinv t).2 z) hA1 t
  have hZ0 : Z 0 = Yi t := funext fun w => by simp [hZdef, hY0]
  refine hfinal (Yi t) (hYs t).2 (hval) ?_
  intro l hl1 hl6 z
  rcases le_total 0 t with ht0 | ht0
  · have hKS : K * (t - 0) ≤ K * max T 0 := by
      gcongr
      have : t ≤ T := by linarith [ht.2]
      exact (sub_zero t ▸ this).trans (le_max_left _ _)
    have h := hD H Z t 0 K hHJ hZJ hvar hK0 hKS
      (fun r hr y j h1 h2 => hHb r ⟨ha.trans hr.1, hr.2.trans ht.2⟩ y j h1 h2)
      0 ⟨le_rfl, ht0⟩ z l hl1 hl6
    rwa [hZ0] at h
  · have hvar' := var_reflect hHJ hvar
    have hKS : K * (-t - 0) ≤ K * max T 0 := by
      gcongr
      have : -t ≤ T := by linarith [ht.1]
      exact (sub_zero (-t) ▸ this).trans (le_max_left _ _)
    have h := hD (fun r => fun p => -H (-r) p) (fun u => Z (-u)) (-t) 0 K
      (jc_neg_reflect hHJ) (jc_reflect hZJ) hvar' hK0 hKS
      (fun r hr y j h1 h2 => by
        have hr' : -r ∈ Icc a b := ⟨by linarith [hr.2, ht.1], by linarith [hr.1]⟩
        have e : iteratedFDeriv ℝ j (fun p => -H (-r) p) y = -iteratedFDeriv ℝ j (H (-r)) y :=
          iteratedFDeriv_neg_apply
        rw [e, norm_neg]
        exact hHb (-r) hr' y j h1 h2)
      0 ⟨le_rfl, by linarith⟩ z l hl1 hl6
    simp only [neg_zero] at h
    rwa [hZ0] at h

end KineticRiesz.Impl.LaneA
