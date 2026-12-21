module

public import KineticRiesz.Impl.LaneH.RemStab.StepExt
public import KineticRiesz.Impl.LaneD.L4Ind
public import KineticRiesz.Impl.LaneD.L4Quant

/-! # Lane H checked helper: rem:stability node RS4, part d (`l4_ind` with an external field)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: D (fork of D's files), C (rem:stability).
Source: rem:stability l.9844-9855 ("up to exit, the higher-order convolution argument gives bounds at every fixed
order"), on top of the proof of lem:local l.9812-9816.
* `field_le_ext`: lane D's `L4Field.field_le` without the mollifier (from D's `FieldQuant`).
* `ind_step_ext`: lane D's `L4Ind.ind_step` (staged) for the PERTURBED field `κ • F[fe r] + X r`, through RS4-c1
  `l4_step_ext`. Differences: the set-up is A's `flow_smooth` plus uniqueness (as in `l4_step_ext`); the data bound `A₀`
  is a premise (D takes it from `weighted_of_decay`, which depends on the solution; windows after the first restart
  from data that vary along the perturbed family, so the constant must be quantitative); the `X` constant `CX`
  (orders `≤ k + 2`) enters `K`, the weight and the extra term of `l4_step_ext`.
* `gronwall_closure_win`: D's `L4Gron.gronwall_closure`, uniform over the sub-windows `[0, T']`, `T' ≤ T`.
* `l4_ind_ext`: lane D's `L4Ind.l4_ind`, the induction on the order, with the low orders `1..3` given. Both
  `ind_step_ext` and `l4_ind_ext` hold on every window `[0, T']`, `T' ≤ T`, with constants fixed by `T` (RS4-e uses
  windows whose length depends on the member).
All constants depend only on `(s, d, T, Kκ, K₁, CX, A₀)`, the order and the low bound: uniform over a perturbed family.
PROVENANCE: proof structure copied from LaneD/L4Ind.lean (staged); set-up from H's RemStab/StepExt.lean.
Hypotheses on arbitrary functions; no frozen statement. -/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz Real

namespace KineticRiesz.Impl.LaneH.RemStab

open KineticRiesz.Impl.LaneD.JointCont KineticRiesz.Impl.LaneD.L4PtM
  KineticRiesz.Impl.LaneD.L4Member KineticRiesz.Impl.LaneD.L4Mol KineticRiesz.Impl.LaneD.L4Dens
  KineticRiesz.Impl.LaneD.L4Step KineticRiesz.Impl.LaneD.CoordExp KineticRiesz.Impl.LaneD.FieldConv
  KineticRiesz.Impl.LaneD.FieldPackage KineticRiesz.LaneA.LocalFlow KineticRiesz.LaneA.LocalUniq
  KineticRiesz.Impl.LaneD.L4Field KineticRiesz.Impl.LaneD.L4Wt KineticRiesz.Impl.LaneD.L4Flow
  KineticRiesz.Impl.LaneD.FlowDeriv KineticRiesz.Impl.LaneD.FlowDerivInt KineticRiesz.Impl.LaneD.L4Gron
  KineticRiesz.Impl.LaneD.L4JC KineticRiesz.Impl.LaneD.L4Ind KineticRiesz.Impl.LaneD.L4Quant

variable {d : ℕ}

/-- Unmollified field bound: order `k` of `F[f]` from the coordinate weighted bound of order `k + 1` of `ρ_f`. -/
theorem field_le_ext {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∃ KF : ℝ, 0 ≤ KF ∧ ∀ {f : Phase d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f z‖ ≤ C) →
      ∀ (k : ℕ) (A : ℝ), 0 ≤ A →
      (∀ (I : Fin (k + 1) → Fin d) x, |iteratedFDeriv ℝ (k + 1) (spatialDensity f) x (fun j => eb d (I j))| ≤
        A * (1 + ‖x‖) ^ (-(((d + 2 : ℕ) : ℝ)))) →
      ∀ x, ‖iteratedFDeriv ℝ k (rieszFieldSmooth s f) x‖ ≤ KF * ((d : ℝ) ^ (k + 1) * A) := by
  obtain ⟨KF, hKF, h⟩ := KineticRiesz.Impl.LaneD.FieldQuant.norm_iteratedFDeriv_rieszFieldSmooth_le (d := d) hs
  refine ⟨KF, hKF, fun {f} hf hdec k A hA0 hA x => ?_⟩
  refine h f hf hdec k _ (fun y => ?_) x
  rw [← cast_N]
  refine (norm_le_sum_coord _).trans ?_
  refine (Finset.sum_le_sum fun I _ => hA I y).trans (le_of_eq ?_)
  rw [sum_const_coord]; ring

/-- Set-up for the perturbed field (A's `flow_smooth` plus uniqueness, as in `l4_step_ext`): `Φ 0 = id`, the joint
continuity and smoothness data of the field and the flow, the variational equation, and continuity and the pointwise
weighted bound of every `wq` on `[0, T]` (D's `wq_transport`, with the qualitative weight of `weight_any`). -/
theorem ext_setup {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {T : ℝ} (hT : 0 ≤ T) {f₀ : Phase d → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀)
    (hgd : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C)
    {κ : ℝ} {fe : ℝ → Phase d → ℝ} {X : ℝ → Pos d → Pos d}
    (hfes : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fe r))
    (hfed : ∀ k L : ℕ, ∃ C : ℝ, ∀ r z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe r) z‖ ≤ C)
    (hFJ : JC (fun r => rieszFieldSmooth s (fe r))) (hXJ : JC X)
    (hXb : ∀ j : ℕ, ∃ C : ℝ, ∀ r x, ‖iteratedFDeriv ℝ j (X r) x‖ ≤ C)
    {Φ : ℝ → Phase d → Phase d} (hΦc : Continuous (fun p : ℝ × Phase d => Φ p.1 p.2))
    (hΦ : ∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ u z).2, κ • rieszFieldSmooth s (fe u) (Φ u z).1 + X u (Φ u z).1))
    {Yi : ℝ → Phase d → Phase d} (hinv : ∀ t, LeftInverse (Yi t) (Φ t) ∧ RightInverse (Yi t) (Φ t))
    (hfe : ∀ r ∈ Icc 0 T, ∀ z, fe r (Φ r z) = f₀ z) :
    Φ 0 = id ∧
    JC (fun r (p : Phase d) => (p.2, κ • rieszFieldSmooth s (fe r) p.1 + X r p.1)) ∧ JC Φ ∧
    (∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Φ t) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Yi t)) ∧
    (∀ t z, fderiv ℝ (Φ t) z = ContinuousLinearMap.id ℝ (Phase d) +
      ∫ u in (0 : ℝ)..t, (fderiv ℝ (fun p : Phase d => (p.2, κ • rieszFieldSmooth s (fe u) p.1 + X u p.1))
        (Φ u z)).comp (fderiv ℝ (Φ u) z)) ∧
    ∀ m : ℕ, ContinuousOn (fun r => wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (fe r))) (Icc 0 T) ∧
      ∀ r ∈ Icc 0 T, ∀ (I : Fin m → Fin d) x,
        |iteratedFDeriv ℝ m (spatialDensity (fe r)) x (fun j => eb d (I j))| ≤
          wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (fe r)) * (1 + ‖x‖) ^ (-(((d + 2 : ℕ) : ℝ))) := by
  set F : ℝ → Pos d → Pos d := fun r => rieszFieldSmooth s (fe r) with hFdef
  set G : ℝ → Pos d → Pos d := fun r y => κ • F r y + X r y with hGdef
  have hfed' : ∀ r, ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe r) z‖ ≤ C :=
    fun r k L => (hfed k L).imp fun C hC z => hC r z
  have hFs : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F r) := fun r => contDiff_rieszFieldSmooth hs hfes hfed r
  have hFbq : ∀ j : ℕ, ∃ C : ℝ, ∀ r x, ‖iteratedFDeriv ℝ j (F r) x‖ ≤ C := fun j =>
    bdd_iteratedFDeriv_rieszFieldSmooth hs hfes hfed j
  have hXs : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X r) := hXJ.1
  have hGJ : IsJC G := isJC_add (isJC_smul_fun continuous_const ⟨hFJ.1, hFJ.2⟩) ⟨hXJ.1, hXJ.2⟩
  have hGb : ∀ j : ℕ, ∃ C : ℝ, ∀ r x, ‖iteratedFDeriv ℝ j (G r) x‖ ≤ C := fun j => by
    obtain ⟨CF, hCF⟩ := hFbq j
    obtain ⟨CX', hCX'⟩ := hXb j
    exact ⟨|κ| * CF + CX', fun r x => (norm_iteratedFDeriv_smul_add_le (hFs r) (hXs r) κ j x).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hCF r x) (abs_nonneg κ)) (hCX' r x))⟩
  set H : ℝ → Phase d → Phase d := fun r (p : Phase d) => (p.2, G r p.1) with hHdef
  have hHB : IsSmoothBddField H := by
    have h := kin_isSmoothBddField hGJ hGb 1
    simpa only [one_smul] using h
  obtain ⟨Y, Yi', hYeq, hYuniq, hinv', hsm, hYj, hYic, hDY, -, hYb⟩ := flow_smooth hHB
  have hΦY : ∀ t z, Φ t z = Y t z := fun t z =>
    hYuniq z (fun t => Φ t z) (hΦc.comp (continuous_id.prodMk continuous_const)) (fun t => hΦ t z) t
  have hYe : Y = Φ := funext fun t => funext fun z => (hΦY t z).symm
  subst hYe
  have hYY : Yi = Yi' := funext fun r => funext fun z => by
    rw [← (hinv' r).2 z, (hinv r).1, (hinv' r).1]
  subst hYY
  have h0 : Y 0 = id := flow_zero hYeq
  have hJH : JC H := ⟨hHB.1, hHB.2.1⟩
  have hJY : JC Y := ⟨fun r => (hsm r).1, hYj⟩
  have hHc : Continuous (fun p : ℝ × Phase d => H p.1 p.2) := JC.continuous hJH
  have hfeq : ∀ r ∈ Icc 0 T, fe r = f₀ ∘ Yi r := fun r hr => funext fun w => by
    rw [Function.comp_apply, ← hfe r hr (Yi r w), (hinv r).2 w]
  -- qualitative weight, used only for the continuity of `wq` (D's `wq_transport`)
  obtain ⟨Bd, hBd⟩ := hGb 0
  have hBd' : ∀ r x, ‖G r x‖ ≤ Bd := fun r x => by
    have := hBd r x; rwa [norm_iteratedFDeriv_zero] at this
  have hBd0 : 0 ≤ Bd := (norm_nonneg _).trans (hBd' 0 0)
  have hwa : ∀ r z, 1 + ‖z‖ ≤ (1 + |r| + Bd * (r ^ 2 + |r|)) * (1 + ‖Yi r z‖) :=
    weight_any hHc (fun _ _ => rfl) (fun r p => hBd' r p.1) hΦc hYeq (fun r => (hinv r).2)
  set WT : ℝ := 1 + T + Bd * (T ^ 2 + T) with hWT
  have hWT0 : 0 < WT := by positivity
  have hwtT : ∀ r ∈ Icc 0 T, ∀ z, 1 + ‖z‖ ≤ WT * (1 + ‖Yi r z‖) := by
    intro r hr z
    refine (hwa r z).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [abs_of_nonneg hr.1]
    have := hr.2
    have h2 : r ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hr.1 this 2
    nlinarith
  have hYib : ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, ∀ r ∈ Icc 0 T, ∀ z, ‖iteratedFDeriv ℝ j (Yi r) z‖ ≤ C :=
    fun j hj => by
      obtain ⟨C', hC'⟩ := hYb T j hj
      exact ⟨C', fun r hr z => (hC' r ⟨by linarith [hr.1], hr.2⟩ z).2⟩
  have hwq : ∀ m : ℕ, ContinuousOn (fun r => wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (fe r))) (Icc 0 T) ∧
      ∀ r ∈ Icc 0 T, ∀ (I : Fin m → Fin d) x,
        |iteratedFDeriv ℝ m (spatialDensity (fe r)) x (fun j => eb d (I j))| ≤
          wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (fe r)) * (1 + ‖x‖) ^ (-(((d + 2 : ℕ) : ℝ))) := by
    intro m
    obtain ⟨hc, hp⟩ := wq_transport hg hgd (H := H) (G := G) hT hWT0 hYeq hΦc hHc hYic hinv
      (fun r => (hsm r).2) hYib hwtT (fun _ _ => rfl) (fun r _ x => hBd' r x) (d + 2) m
    refine ⟨hc.congr fun r hr => ?_, fun r hr I x => ?_⟩
    · show wq ((d + 2 : ℕ) : ℝ) m (spatialDensity (fe r)) = _
      rw [hfeq r hr]
    · rw [hfeq r hr]; exact hp r hr I x
  exact ⟨h0, hJH, hJY, hsm, hDY, hwq⟩

/-- `L4Gron.gronwall_closure`, uniform over the sub-windows `[0, T']`, `T' ≤ T`: the bound depends only on
`(σ, c, C₀, C₁, C₂, D, K, T)`. Same proof (D's `step_bound` at `T`, `singular_gronwall` on `[0, T']`). -/
theorem gronwall_closure_win {σ : ℝ} (hσ1 : σ < 1) {c C0 C1 C2 D K T : ℝ} (hc : 0 ≤ c) (hC0 : 0 ≤ C0)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hD : 0 ≤ D) (hK : 0 ≤ K) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T' : ℝ, 0 ≤ T' → T' ≤ T → ∀ (B bH : ℝ → ℝ) (bZ : ℝ → ℝ → ℝ),
      ContinuousOn B (Icc 0 T') → (∀ r ∈ Icc 0 T', 0 ≤ B r) →
      ContinuousOn bH (Icc 0 T') → (∀ r ∈ Icc 0 T', 0 ≤ bH r) → (∀ r ∈ Icc 0 T', bH r ≤ c * B r) →
      (∀ t ∈ Icc 0 T', ContinuousOn (bZ t) (Icc 0 t)) →
      (∀ t ∈ Icc 0 T', ∀ r ∈ Icc 0 t, bZ t r ≤ D * (1 + ∫ u in r..t, (K + bH u))) →
      (∀ t ∈ Icc 0 T', B t ≤ C0 + C1 * (bZ t 0 + ∫ r in (0 : ℝ)..t, (bH r + bZ t r)) +
        C2 * ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * B r) →
      ∀ t ∈ Icc 0 T', B t ≤ M := by
  set C0' : ℝ := C0 + C1 * (D * (1 + K * T) * (1 + T)) with hC0'
  set C1' : ℝ := C1 * (1 + D * (1 + T)) * c + C2 with hC1'
  have hC0'0 : 0 ≤ C0' := by positivity
  obtain ⟨γ, hγ, hG⟩ := KineticRiesz.Impl.LaneD.SingularGronwall.singular_gronwall hσ1 (show 0 ≤ C1' by positivity)
  refine ⟨2 * C0' * exp (γ * T), by positivity, ?_⟩
  intro T' hT'0 hT'T B bH bZ hBc hB0 hbHc hbH0 hbHB hbZc hbZ hBt t ht
  have hbdd : ∃ M : ℝ, ∀ t ∈ Icc 0 T', B t ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hBc
    exact ⟨M, fun t ht => (le_abs_self _).trans (hM t ht)⟩
  have hstep : ∀ t ∈ Icc 0 T', B t ≤ C0' + C1' * ∫ u in (0 : ℝ)..t, (1 + (t - u) ^ (-σ)) * B u := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T' := Icc_subset_Icc le_rfl ht.2
    exact KineticRiesz.Impl.LaneD.L4Gron.step_bound hσ1 hc hC1 hD hK hT ⟨ht.1, ht.2.trans hT'T⟩
      (hBc.mono hsub) (fun r hr => hB0 r (hsub hr))
      (hbHc.mono hsub) (fun r hr => hbH0 r (hsub hr)) (fun r hr => hbHB r (hsub hr)) (hbZc t ht)
      (hbZ t ht) (hBt t ht)
  have h := hG 0 T' C0' B hB0 hbdd hstep t ht
  rw [sub_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity))
  exact mul_le_mul_of_nonneg_left (ht.2.trans hT'T) hγ.le

/-- **RS4-d step.** Orders `≤ k + 1` bounded (`k ≥ 2`) ⇒ order `k + 2` bounded on every window `[0, T']`, `T' ≤ T`,
for the perturbed field; the constant depends on `T`, not on `T'`. -/
theorem ind_step_ext {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {T Kκ K₁ CX A₀ : ℝ} (hT : 0 ≤ T)
    (hKκ : 0 ≤ Kκ) (hK₁ : 0 ≤ K₁) (hsm : K₁ * T ^ 2 ≤ 1 / 2) (hCX : 0 ≤ CX) (hA₀ : 0 ≤ A₀)
    (k : ℕ) (hk : 2 ≤ k) (Cl : ℝ) :
    ∃ Cn : ℝ, ∀ {T' : ℝ}, 0 ≤ T' → T' ≤ T →
    ∀ {f₀ : Phase d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C) →
      (∀ i, i ≤ k + 2 → ∀ y, ‖iteratedFDeriv ℝ i f₀ y‖ ≤
        A₀ * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
    ∀ {κ : ℝ} {fe : ℝ → Phase d → ℝ} {X : ℝ → Pos d → Pos d},
      (∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fe r)) →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ r z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe r) z‖ ≤ C) →
      JC (fun r => rieszFieldSmooth s (fe r)) → JC X →
      (∀ j : ℕ, ∃ C : ℝ, ∀ r x, ‖iteratedFDeriv ℝ j (X r) x‖ ≤ C) →
    ∀ {Φ : ℝ → Phase d → Phase d}, Continuous (fun p : ℝ × Phase d => Φ p.1 p.2) →
      (∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ u z).2, κ • rieszFieldSmooth s (fe u) (Φ u z).1 + X u (Φ u z).1)) →
    ∀ {Yi : ℝ → Phase d → Phase d}, (∀ t, LeftInverse (Yi t) (Φ t) ∧ RightInverse (Yi t) (Φ t)) →
      (∀ r ∈ Icc 0 T', ∀ z, fe r (Φ r z) = f₀ z) → |κ| ≤ Kκ →
      (∀ r ∈ Icc 0 T', ∀ x,
        ‖iteratedFDeriv ℝ 1 (fun y => κ • rieszFieldSmooth s (fe r) y + X r y) x‖ ≤ K₁) →
      (∀ r ∈ Icc 0 T', ∀ j, j ≤ k + 2 → ∀ y, ‖iteratedFDeriv ℝ j (X r) y‖ ≤ CX) →
      (∀ r ∈ Icc 0 T', ∀ j, 1 ≤ j → j ≤ k + 1 → wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (fe r)) ≤ Cl) →
      ∀ t ∈ Icc 0 T', wq ((d + 2 : ℕ) : ℝ) (k + 2) (spatialDensity (fe t)) ≤ Cn := by
  obtain ⟨σ, hσ0, hσ1, hstep⟩ := l4_step_ext (d := d) hs
  obtain ⟨c₁, c₂, cm, hc₁, hc₂, hcm, hT1⟩ := hstep k (by omega)
  obtain ⟨KF, hKF, hfield⟩ := field_le_ext (d := d) hs
  set Cl' : ℝ := max Cl 0 with hCl'
  have hCl0 : 0 ≤ Cl' := le_max_right _ _
  set Fb : ℝ := KF * (((d : ℝ) + 1) ^ (k + 1) * Cl') with hFb
  have hFb0 : 0 ≤ Fb := by positivity
  set cT : ℝ := KF * (d : ℝ) ^ (k + 2) with hcT
  have hcT0 : 0 ≤ cT := by positivity
  set a : ℝ := Kκ * Fb + CX with ha
  have ha0 : 0 ≤ a := by positivity
  set K : ℝ := 1 + a with hK
  have hK1 : 1 ≤ K := by linarith
  obtain ⟨D, hD1, hDb⟩ := flowDeriv_bound (B := Phase d) (S := K * T) (by positivity) k
  obtain ⟨D', hD'0, hDi⟩ := flowDerivInt (B := Phase d) (k + 1) (by omega) (K * T) K T (by positivity)
    (by positivity) hT
  obtain ⟨C, hC0, hCm⟩ := hT1 T K a D (D ^ 2) hT hK1 ha0 hD1 (by positivity)
  set Wb : ℝ := (1 + T) * (1 + a * T) with hWb
  have hWb0 : 0 < Wb := mul_pos (by linarith) (by have := mul_nonneg ha0 hT; linarith)
  set Iw : ℝ := ∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1)) with hIw
  have hIw0 : 0 ≤ Iw := integral_nonneg fun v => by positivity
  set P : ℝ := A₀ * Wb ^ (((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)) with hP
  have hP0 : 0 ≤ P := mul_nonneg hA₀ (Real.rpow_nonneg hWb0.le _)
  have hdk : 0 ≤ (d : ℝ) ^ (k + 2) := pow_nonneg (Nat.cast_nonneg d) _
  have hD0 : 0 ≤ D := by linarith
  set A : ℝ := (d : ℝ) ^ (k + 2) * (P * (D ^ (k + 2) * Iw)) with hA
  have hA0 : 0 ≤ A := mul_nonneg hdk (mul_nonneg hP0 (mul_nonneg (pow_nonneg hD0 _) hIw0))
  set e : ℝ := c₂ * (exp (K * T) * (1 + K)) with he
  have he0 : 0 ≤ e := mul_nonneg hc₂ (mul_nonneg (exp_pos _).le (by linarith))
  set Xc : ℝ := C * (exp (K * T) + D ^ 2 * D + D * exp (K * T)) with hXc
  have hXc0 : 0 ≤ Xc := mul_nonneg hC0 (add_nonneg (add_nonneg (exp_pos _).le (mul_nonneg (pow_nonneg hD0 2) hD0))
    (mul_nonneg hD0 (exp_pos _).le))
  obtain ⟨nT, hnT⟩ : ∃ nT : ℝ,
      nT = ((Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1)).card : ℝ) := ⟨_, rfl⟩
  have hnT0 : 0 ≤ nT := by rw [hnT]; exact Nat.cast_nonneg _
  set E : ℝ := P * (exp (K * T) * (nT * (CX * D ^ (k + 2)))) with hE
  have hE0 : 0 ≤ E := mul_nonneg hP0 (mul_nonneg (exp_pos _).le (mul_nonneg hnT0 (mul_nonneg hCX (pow_nonneg hD0 _))))
  set C0 : ℝ := A * (c₁ + e * T) + (d : ℝ) ^ (k + 2) * (A₀ * Iw) + (d : ℝ) ^ (k + 2) * (E * T * Iw) with hC0d
  set C1 : ℝ := A * (c₁ + e) with hC1d
  set C2 : ℝ := (d : ℝ) ^ (k + 2) * (P * (Kκ * Xc)) * cm with hC2d
  obtain ⟨Mg, -, hG⟩ := gronwall_closure_win hσ1 (c := Kκ * cT) (C0 := C0) (C1 := C1) (C2 := C2) (D := D')
    (K := K) (T := T) (mul_nonneg hKκ hcT0)
    (add_nonneg (add_nonneg (mul_nonneg hA0 (add_nonneg hc₁ (mul_nonneg he0 hT))) (mul_nonneg hdk (mul_nonneg hA₀ hIw0)))
      (mul_nonneg hdk (mul_nonneg (mul_nonneg hE0 hT) hIw0)))
    (mul_nonneg hA0 (add_nonneg hc₁ he0)) (mul_nonneg (mul_nonneg hdk (mul_nonneg hP0 (mul_nonneg hKκ hXc0))) hcm)
    hD'0 (by linarith) hT
  refine ⟨Mg, fun {T'} hT'0 hT'T {f₀} hg hgd hgb {κ fe X} hfes hfed hFJ hXJ hXb {Φ} hΦc hΦ {Yi} hinv hfe hκ
    hK1t hXk hlow t ht => ?_⟩
  obtain ⟨h0, hJH, hJY, hsmY, hDY, hwq⟩ := ext_setup hs hT'0 hg hgd hfes hfed hFJ hXJ hXb hΦc hΦ hinv hfe
  set F : ℝ → Pos d → Pos d := fun r => rieszFieldSmooth s (fe r) with hFdef
  set G : ℝ → Pos d → Pos d := fun r y => κ • F r y + X r y with hGdef
  have hfed' : ∀ r, ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe r) z‖ ≤ C :=
    fun r k L => (hfed k L).imp fun C hC z => hC r z
  have hFs : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F r) := fun r => contDiff_rieszFieldSmooth hs hfes hfed r
  have hXs : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X r) := hXJ.1
  have hGJ : IsJC G := isJC_add (isJC_smul_fun continuous_const ⟨hFJ.1, hFJ.2⟩) ⟨hXJ.1, hXJ.2⟩
  set H : ℝ → Phase d → Phase d := fun r (p : Phase d) => (p.2, G r p.1) with hHdef
  have hHk : ∀ r j p, 1 ≤ j → ‖iteratedFDeriv ℝ j (H r) p‖ ≤ 1 + ‖iteratedFDeriv ℝ j (G r) p.1‖ :=
    fun r j p hj => by
      have h := KineticRiesz.Impl.LaneA.kin_iteratedFDeriv_le (hGJ.1 r) 1 hj p
      simpa only [one_smul, abs_one, one_mul] using h
  set Q : ℝ → ℝ := fun r => wq ((d + 2 : ℕ) : ℝ) (k + 2) (spatialDensity (fe r)) with hQdef
  have hQc : ContinuousOn Q (Icc 0 T') := (hwq (k + 2)).1
  have hQ0 : ∀ r ∈ Icc 0 T', 0 ≤ Q r := fun r hr => wq_nonneg ((hwq (k + 2)).2 r hr)
  -- fields
  have hFl : ∀ r ∈ Icc 0 T', ∀ j, j ≤ k → ∀ x, ‖iteratedFDeriv ℝ j (F r) x‖ ≤ Fb := by
    intro r hr j hj x
    refine (hfield (hfes r) (hfed' r) j Cl' hCl0 (fun I y => ?_) x).trans ?_
    · refine ((hwq (j + 1)).2 r hr I y).trans ?_
      exact mul_le_mul_of_nonneg_right ((hlow r hr (j + 1) (by omega) (by omega)).trans (le_max_left _ _))
        (by positivity)
    · have := pow_le_pow_succ (d := d) hj
      calc KF * ((d : ℝ) ^ (j + 1) * Cl') = KF * Cl' * (d : ℝ) ^ (j + 1) := by ring
        _ ≤ KF * Cl' * ((d : ℝ) + 1) ^ (k + 1) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = Fb := by rw [hFb]; ring
  have hFt : ∀ r ∈ Icc 0 T', ∀ x, ‖iteratedFDeriv ℝ (k + 1) (F r) x‖ ≤ cT * Q r := by
    intro r hr x
    refine (hfield (hfes r) (hfed' r) (k + 1) (Q r) (hQ0 r hr) (fun I y => (hwq (k + 2)).2 r hr I y) x).trans
      (le_of_eq (by rw [hcT]; ring))
  have hGl : ∀ r ∈ Icc 0 T', ∀ j, j ≤ k → ∀ x, ‖iteratedFDeriv ℝ j (G r) x‖ ≤ a := fun r hr j hj x =>
    (norm_iteratedFDeriv_smul_add_le (hFs r) (hXs r) κ j x).trans
      (add_le_add (mul_le_mul hκ (hFl r hr j hj x) (norm_nonneg _) hKκ) (hXk r hr j (by omega) x))
  -- the clamped excess
  set bH : ℝ → ℝ := fun r => Kκ * cT * Q (projIcc 0 T' hT'0 r) with hbH
  have hbHc : Continuous bH := (continuous_clamp hT'0 hQc).const_smul (Kκ * cT)
  have hbH0 : ∀ r, 0 ≤ bH r := fun r => mul_nonneg (by positivity) (hQ0 _ (Subtype.mem _))
  have hbHe : ∀ r ∈ Icc 0 T', bH r = Kκ * cT * Q r := fun r hr => by
    simp only [hbH, projIcc_of_mem hT'0 hr]
  have hGt : ∀ r ∈ Icc 0 T', ∀ x, ‖iteratedFDeriv ℝ (k + 1) (G r) x‖ ≤ a + bH r := fun r hr x => by
    rw [hbHe r hr]
    have h1 : ‖iteratedFDeriv ℝ (k + 1) (G r) x‖ ≤
        |κ| * ‖iteratedFDeriv ℝ (k + 1) (F r) x‖ + ‖iteratedFDeriv ℝ (k + 1) (X r) x‖ :=
      norm_iteratedFDeriv_smul_add_le (hFs r) (hXs r) κ (k + 1) x
    have h2 : |κ| * ‖iteratedFDeriv ℝ (k + 1) (F r) x‖ ≤ Kκ * (cT * Q r) :=
      mul_le_mul hκ (hFt r hr x) (norm_nonneg _) hKκ
    have h3 := hXk r hr (k + 1) (by omega) x
    have h4 : 0 ≤ Kκ * Fb := by positivity
    rw [ha]
    linarith
  have hJG : JC G := ⟨hGJ.1, hGJ.2⟩
  set bZ : ℝ → ℝ → ℝ := fun t r => D' * (1 + |∫ u in r..t, (K + bH u)|) with hbZ
  have hhc : Continuous (fun u => K + bH u) := continuous_const.add hbHc
  have hbZc : ∀ t, Continuous (bZ t) := fun t =>
    continuous_const.mul (continuous_const.add (continuous_tail hhc t).abs)
  have hbZ0 : ∀ t r, 0 ≤ bZ t r := fun t r => mul_nonneg hD'0 (by positivity)
  have hint0 : ∀ t r, r ≤ t → 0 ≤ ∫ u in r..t, (K + bH u) := fun t r hrt =>
    intervalIntegral.integral_nonneg hrt fun u _ => by linarith [hbH0 u]
  refine hG T' hT'0 hT'T Q bH bZ hQc hQ0 hbHc.continuousOn (fun r _ => hbH0 r) (fun r hr => (hbHe r hr).le)
    (fun t _ => (hbZc t).continuousOn)
    (fun t _ r hr => by simp only [hbZ, abs_of_nonneg (hint0 t r hr.2)]; exact le_rfl) (fun t ht => ?_) t ht
  have htT : t ≤ T := ht.2.trans hT'T
  rcases eq_or_lt_of_le ht.1 with h | htpos
  · -- t = 0: data bound
    rw [← h]
    have hfe0 : fe 0 = f₀ := funext fun z => by
      have := hfe 0 ⟨le_rfl, hT'0⟩ z
      rwa [h0, id] at this
    have hQd : Q 0 ≤ (d : ℝ) ^ (k + 2) * (A₀ * Iw) := by
      simp only [hQdef, hfe0]; exact wq_le_of_phase hg hgd hA₀ (hgb (k + 2) le_rfl)
    simp only [intervalIntegral.integral_same, add_zero, mul_zero]
    have : 0 ≤ C1 * bZ 0 0 := mul_nonneg (mul_nonneg hA0 (add_nonneg hc₁ he0)) (hbZ0 0 0)
    have : 0 ≤ A * (c₁ + e * T) := mul_nonneg hA0 (add_nonneg hc₁ (mul_nonneg he0 hT))
    have : 0 ≤ (d : ℝ) ^ (k + 2) * (E * T * Iw) := mul_nonneg hdk (mul_nonneg (mul_nonneg hE0 hT) hIw0)
    linarith
  -- t > 0: `l4_step_ext` at k
  have hwt : ∀ z, 1 + ‖z‖ ≤ Wb * (1 + ‖Yi t z‖) := by
    intro z
    have h := one_add_norm_le_backward (G := G) (JC.continuous hJG) hΦc hΦ
      (fun r => (hinv r).2) ht.1 (a := a)
      (fun σ' hσ' x => by
        have := hGl σ' ⟨hσ'.1, hσ'.2.trans ht.2⟩ 0 (by omega) x
        rwa [norm_iteratedFDeriv_zero] at this) z
    rw [h0, id] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact weight_mono ht.1 htT ha0
  obtain ⟨hJZ, hvar, -⟩ := l4_flow hJH hJY hinv hsmY hDY t
  have hHb : ∀ r ∈ Icc 0 t, ∀ y j, 1 ≤ j → j ≤ k →
      ‖iteratedFDeriv ℝ j (H r) y‖ ≤ K := fun r hr y j hj1 hjk =>
    (hHk r j y hj1).trans (by linarith [hGl r ⟨hr.1, hr.2.trans ht.2⟩ j hjk y.1, hK])
  have hKt : ∀ t' ∈ Icc 0 t, K * (t' - 0) ≤ K * T := fun t' ht' => by
    rw [sub_zero]; exact mul_le_mul_of_nonneg_left (ht'.2.trans htT) (by linarith)
  have h3 := hCm hg hgd hfes hfed hFJ hXJ hXb hΦc hΦ hinv (t := t) (A₀ := A₀) (W := Wb)
    (K₁ := K₁) (CX := CX) (bH := bH) (bZ := bZ t) htpos htT hA₀ hWb0 hK₁
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 htT 2) hK₁).trans hsm)
    (fun r hr z => hfe r ⟨hr.1, hr.2.trans ht.2⟩ z) hgb hwt hbHc (hbZc t) hbH0 (hbZ0 t)
    (fun r hr x j hj1 hjk => by linarith [hGl r ⟨hr.1, hr.2.trans ht.2⟩ j hjk x, hK])
    (fun r hr x => by linarith [hGt r ⟨hr.1, hr.2.trans ht.2⟩ x, hK])
    (fun r hr x => hGl r ⟨hr.1, hr.2.trans ht.2⟩ 2 hk x)
    (fun r hr x => hK1t r ⟨hr.1, hr.2.trans ht.2⟩ x)
    (fun r hr z l hl1 hlk => hDb _ _ t 0 K hJH hJZ hvar (by linarith) (hKt t ⟨ht.1, le_rfl⟩) hHb r hr z l hl1 hlk)
    (fun r hr z => (hDi _ _ t 0 (fun u => K + bH u) hJH hJZ hvar ht.1 (by linarith [htT])
      (hKt t ⟨ht.1, le_rfl⟩) (fun r' hr' y j hj1 hjk => hHb r' hr' y j hj1 (by omega)) hhc
      (fun r' hr' y => (hHk r' (k + 1) y (by omega)).trans
        (by linarith [hGt r' ⟨hr'.1, hr'.2.trans ht.2⟩ y.1, hK])) r hr z).trans
      ((mul_le_mul_of_nonneg_left (by linarith [le_abs_self (∫ u in r..t, (K + bH u))]) hD'0).trans
        (le_add_of_nonneg_left (by positivity))))
    (fun r hr p => by
      obtain ⟨hJZr, hvarr, -⟩ := l4_flow hJH hJY hinv hsmY hDY r
      exact hDb _ _ r 0 K hJH hJZr hvarr (by linarith) (hKt r hr)
        (fun r' hr' y j hj1 hjk => hHb r' ⟨hr'.1, hr'.2.trans hr.2⟩ y j hj1 hjk) 0 ⟨le_rfl, hr.1⟩ p 2
        (by norm_num) hk)
    (fun r hr y => hXk r ⟨hr.1, hr.2.trans ht.2⟩ (k + 2) le_rfl y)
  -- rearrangement into gronwall_closure's form
  have hem : ∫ r in (0 : ℝ)..t, emark k (bH r) (bZ t r) = t + ∫ r in (0 : ℝ)..t, (bH r + bZ t r) := by
    have e1 : (fun r => emark k (bH r) (bZ t r)) = fun r => 1 + (bH r + bZ t r) :=
      funext fun r => by simp only [emark, show k ≠ 1 by omega, ite_false, add_zero]; ring
    rw [e1, intervalIntegral.integral_add (f := fun _ => (1 : ℝ)) (g := fun r => bH r + bZ t r)
      intervalIntegrable_const ((hbHc.add (hbZc t)).intervalIntegrable _ _), intervalIntegral.integral_const,
      smul_eq_mul, mul_one, sub_zero]
  have hcmI : ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * (cm * Q r) =
      cm * ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * Q r := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext r; ring
  have hI0 : 0 ≤ ∫ r in (0 : ℝ)..t, (bH r + bZ t r) :=
    intervalIntegral.integral_nonneg ht.1 fun r _ => add_nonneg (hbH0 r) (hbZ0 t r)
  have hG0 : 0 ≤ ∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * Q r :=
    intervalIntegral.integral_nonneg ht.1 fun r hr =>
      mul_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (sub_nonneg.2 hr.2) _))
        (hQ0 r ⟨hr.1, hr.2.trans ht.2⟩)
  rw [hem, hcmI] at h3
  have hb0 : 0 ≤ bZ t 0 := hbZ0 t 0
  generalize bZ t 0 = b at h3 hb0 ⊢
  generalize (∫ r in (0 : ℝ)..t, (bH r + bZ t r)) = I at h3 hI0 ⊢
  generalize (∫ r in (0 : ℝ)..t, (1 + (t - r) ^ (-σ)) * Q r) = Gi at h3 hG0 ⊢
  rw [← hnT] at h3
  clear_value C0 C1 C2 A E Xc e P Iw
  have hstep1 : wq ((d + 2 : ℕ) : ℝ) (k + 2) (spatialDensity (fe t)) ≤
      A * (c₁ + c₁ * b + e * t + e * I) + (d : ℝ) ^ (k + 2) * P * (|κ| * Xc) * cm * Gi +
        (d : ℝ) ^ (k + 2) * (E * t * Iw) := by
    refine h3.trans (le_of_eq ?_)
    rw [hA, hE, hXc, hP]; ring
  have h1 : A * (e * t) ≤ A * (e * T) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htT he0) hA0
  have h2 : (d : ℝ) ^ (k + 2) * P * (|κ| * Xc) * cm * Gi ≤ (d : ℝ) ^ (k + 2) * P * (Kκ * Xc) * cm * Gi :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hκ hXc0) (mul_nonneg hdk hP0)) hcm) hG0
  have h5 : (d : ℝ) ^ (k + 2) * (E * t * Iw) ≤ (d : ℝ) ^ (k + 2) * (E * T * Iw) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htT hE0) hIw0) hdk
  have h6 : 0 ≤ A * e * b + A * c₁ * I + (d : ℝ) ^ (k + 2) * (A₀ * Iw) :=
    add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hA0 he0) hb0) (mul_nonneg (mul_nonneg hA0 hc₁) hI0))
      (mul_nonneg hdk (mul_nonneg hA₀ hIw0))
  show wq ((d + 2 : ℕ) : ℝ) (k + 2) (spatialDensity (fe t)) ≤ C0 + C1 * (b + I) + C2 * Gi
  rw [hC0d, hC1d, hC2d]
  linarith

/-- **RS4-d.** Every order is bounded on every window `[0, T']`, `T' ≤ T`, for the perturbed field, given the low orders `1..3`,
the smallness of `D¹(κF + X)`, a quantitative data bound and a bound on `X`, with constants chosen after the order. -/
theorem l4_ind_ext {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {T Kκ M K₁ : ℝ} (hT : 0 ≤ T)
    (hKκ : 0 ≤ Kκ) (hK₁ : 0 ≤ K₁) (hsm : K₁ * T ^ 2 ≤ 1 / 2) {CX A₀ : ℝ} (hCX : 0 ≤ CX) (hA₀ : 0 ≤ A₀) :
    ∀ m : ℕ, ∃ C : ℝ, ∀ {T' : ℝ}, 0 ≤ T' → T' ≤ T →
    ∀ {f₀ : Phase d → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k f₀ z‖ ≤ C) →
      (∀ i, i ≤ m → ∀ y, ‖iteratedFDeriv ℝ i f₀ y‖ ≤
        A₀ * (1 + ‖y‖) ^ (-(((d + 2 : ℕ) : ℝ) + ((d : ℝ) + 1)))) →
    ∀ {κ : ℝ} {fe : ℝ → Phase d → ℝ} {X : ℝ → Pos d → Pos d},
      (∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fe r)) →
      (∀ k L : ℕ, ∃ C : ℝ, ∀ r z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k (fe r) z‖ ≤ C) →
      JC (fun r => rieszFieldSmooth s (fe r)) → JC X →
      (∀ j : ℕ, ∃ C : ℝ, ∀ r x, ‖iteratedFDeriv ℝ j (X r) x‖ ≤ C) →
    ∀ {Φ : ℝ → Phase d → Phase d}, Continuous (fun p : ℝ × Phase d => Φ p.1 p.2) →
      (∀ t z, Φ t z = z + ∫ u in (0 : ℝ)..t,
        ((Φ u z).2, κ • rieszFieldSmooth s (fe u) (Φ u z).1 + X u (Φ u z).1)) →
    ∀ {Yi : ℝ → Phase d → Phase d}, (∀ t, LeftInverse (Yi t) (Φ t) ∧ RightInverse (Yi t) (Φ t)) →
      (∀ r ∈ Icc 0 T', ∀ z, fe r (Φ r z) = f₀ z) → |κ| ≤ Kκ →
      (∀ r ∈ Icc 0 T', ∀ x,
        ‖iteratedFDeriv ℝ 1 (fun y => κ • rieszFieldSmooth s (fe r) y + X r y) x‖ ≤ K₁) →
      (∀ r ∈ Icc 0 T', ∀ j, j ≤ m → ∀ y, ‖iteratedFDeriv ℝ j (X r) y‖ ≤ CX) →
      (∀ r ∈ Icc 0 T', ∀ j, 1 ≤ j → j ≤ 3 → wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (fe r)) ≤ M) →
      ∀ t ∈ Icc 0 T', ∀ j, 1 ≤ j → j ≤ m → wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (fe t)) ≤ C := by
  intro m
  induction m with
  | zero =>
    exact ⟨0, fun {T'} _ _ {f₀} _ _ _ {κ fe X} _ _ _ _ _ {Φ} _ _ {Yi} _ _ _ _ _ _ t _ j hj1 hj0 =>
      absurd hj0 (by omega)⟩
  | succ m ih =>
    obtain ⟨Cl, hCl⟩ := ih
    by_cases hm : m + 1 ≤ 3
    · exact ⟨M, fun {T'} _ _ {f₀} _ _ _ {κ fe X} _ _ _ _ _ {Φ} _ _ {Yi} _ _ _ _ _ hb t ht j hj1 hj =>
        hb t ht j hj1 (by omega)⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      obtain ⟨Cn, hCn⟩ := ind_step_ext hs hT hKκ hK₁ hsm hCX hA₀ k (by omega) Cl
      refine ⟨max Cl Cn, fun {T'} hT'0 hT'T {f₀} hg hgd hgb {κ fe X} hfes hfed hFJ hXJ hXb {Φ} hΦc hΦ {Yi} hinv hfe hκ hK1t
        hXk hb t ht j hj1 hj => ?_⟩
      have hl : ∀ t ∈ Icc 0 T', ∀ j, 1 ≤ j → j ≤ k + 1 →
          wq ((d + 2 : ℕ) : ℝ) j (spatialDensity (fe t)) ≤ Cl :=
        hCl hT'0 hT'T hg hgd (fun i hi y => hgb i (by omega) y) hfes hfed hFJ hXJ hXb hΦc hΦ hinv hfe hκ hK1t
          (fun r hr j' hj' y => hXk r hr j' (by omega) y) hb
      rcases Nat.lt_or_ge j (k + 2) with hjk | hjk
      · exact (hl t ht j hj1 (by omega)).trans (le_max_left _ _)
      · obtain rfl : j = k + 2 := by omega
        exact (hCn hT'0 hT'T hg hgd (fun i hi y => hgb i (by omega) y) hfes hfed hFJ hXJ hXb hΦc hΦ hinv hfe hκ hK1t
          (fun r hr j' hj' y => hXk r hr j' (by omega) y) hl t ht).trans (le_max_right _ _)

end KineticRiesz.Impl.LaneH.RemStab
