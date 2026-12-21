module

public import KineticRiesz.Impl.LaneA.LocalFlowLift
public import KineticRiesz.Impl.Holtsmark.FlowTwoSidedC2

/-!
# A, L1 (lem:local): `C^k` dependence of flows on the initial point, uniform constants

`flow_contDiff_nat k`: for an `IsJC` field with derivative bounds `Cs`, every solution family
of `y' = H(t, y)` on `[0, T]` from time `0` has the following properties:
- `z ↦ u z t` is `C^k`;
- `(t, z) ↦ D^j (u · t) z` is continuous on `[0,T] × B` for `j ≤ k`;
- `‖D^j (u · t)‖ ≤ C j` for `1 ≤ j ≤ k`, where `C` depends only on `(B, T, Cs)`.

The proof is by induction on `k` through the lifted field `liftF H R` on `B × (B →L B)`, with
`R = e^{|Cs 1| T} + 1`. The linearised flow `Φ` of Holtsmark `flow_c1` stays in `‖Φ‖ ≤ e^{|Cs 1| T}`,
where the cut-off is the identity. So `(u z t, Φ z t)` is the lifted solution from `(z, id)`
(uniqueness: Holtsmark `volterra_unique`).

Provenance: Holtsmark port (commit 64101df0, ported by D): `IsC1FieldM.flow_c1` (FlowDiffM),
`IsC1FieldM.exists_flow` (FlowTwoSidedC2/FlowTwoSided) and `volterra_unique` (Volterra).
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA.LocalFlow

open Set MeasureTheory
open scoped ContDiff NNReal

section Fam

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A solution family of `y' = H(t, y)` on `[0, T]` from time `0`, indexed by the initial point. -/
@[expose] def IsSolFam (H : ℝ → B → B) (T : ℝ) (u : B → ℝ → B) : Prop :=
  ∀ z, ContinuousOn (u z) (Icc 0 T) ∧
    ∀ t ∈ Icc (0 : ℝ) T, u z t = z + ∫ s in (0 : ℝ)..t, H s (u z s)

theorem iteratedFDeriv_zero_flow (u : B → ℝ → B) (p : ℝ × B) :
    iteratedFDeriv ℝ 0 (fun z => u z p.1) p.2 =
      (continuousMultilinearCurryFin0 ℝ B B).symm (u p.2 p.1) := rfl

end Fam

section Basic

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [FiniteDimensional ℝ B]

/-- First-order package from Holtsmark `flow_c1`. -/
theorem flow_first {Cs : ℕ → ℝ} {H : ℝ → B → B} (hH : IsJC H) (hb : HasDerivBounds Cs H) {T : ℝ}
    (hT : 0 ≤ T) {u : B → ℝ → B} (hu : IsSolFam H T u) :
    ∃ Φ : B → ℝ → (B →L[ℝ] B),
      (∀ z, Continuous (Φ z) ∧ ∀ t ∈ Icc (0 : ℝ) T,
        Φ z t = ContinuousLinearMap.id ℝ B +
          ∫ s in (0 : ℝ)..t, (fderiv ℝ (H s) (u z s)).comp (Φ z s)) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        (∀ z, HasFDerivAt (fun z => u z t) (Φ z t) z) ∧ ContDiff ℝ 1 (fun z => u z t) ∧
        ∀ z, ‖Φ z t‖ ≤ Real.exp (|Cs 1| * T) := by
  obtain ⟨Φ, h1, h2⟩ := (isC1FieldM_of_isJC hH hb).flow_c1 hT hu
  refine ⟨Φ, h1, fun t ht => ⟨(h2 t ht).1, (h2 t ht).2.2.1, fun z => ?_⟩⟩
  refine ((h2 t ht).2.2.2 z).trans (Real.exp_le_exp.2 ?_)
  calc Cs 1 * t ≤ |Cs 1| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht.1
    _ ≤ |Cs 1| * T := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)

/-- Joint continuity of the flow on `[0, T] × B`. -/
theorem flow_jointCont {Cs : ℕ → ℝ} {H : ℝ → B → B} (hH : IsJC H) (hb : HasDerivBounds Cs H)
    {T : ℝ} (hT : 0 ≤ T) {u : B → ℝ → B} (hu : IsSolFam H T u) :
    ContinuousOn (fun p : ℝ × B => u p.2 p.1) (Icc 0 T ×ˢ univ) := by
  obtain ⟨Φ, -, h2⟩ := flow_first hH hb hT hu
  set K : ℝ≥0 := ⟨Real.exp (|Cs 1| * T), (Real.exp_pos _).le⟩
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith' (fun p : ℝ × B => u p.2 p.1) K
    (fun t ht => ?_) (fun z _ => (hu z).1)
  refine LipschitzOnWith.of_dist_le_mul fun z _ z' _ => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hfd : ∀ x, fderiv ℝ (fun z => u z t) x = Φ x t := fun x => ((h2 t ht).1 x).fderiv
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => ((h2 t ht).1 x).differentiableAt) (fun x _ => by rw [hfd]; exact (h2 t ht).2.2 x)
    convex_univ (mem_univ z') (mem_univ z)

theorem flow_jointCont_zero {Cs : ℕ → ℝ} {H : ℝ → B → B} (hH : IsJC H)
    (hb : HasDerivBounds Cs H) {T : ℝ} (hT : 0 ≤ T) {u : B → ℝ → B} (hu : IsSolFam H T u) :
    ContinuousOn (fun p : ℝ × B => iteratedFDeriv ℝ 0 (fun z => u z p.1) p.2)
      (Icc 0 T ×ˢ univ) := by
  simp_rw [iteratedFDeriv_zero_flow]
  exact (LinearIsometryEquiv.continuous _).comp_continuousOn (flow_jointCont hH hb hT hu)

end Basic

section Iota

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The derivative read-off map `M ↦ snd ∘ M ∘ (inl, …, inl)`. -/
@[expose] noncomputable def readOff (j : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin j => B × (B →L[ℝ] B)) (B × (B →L[ℝ] B)) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j => B) (B →L[ℝ] B) :=
  (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j => B) (B × (B →L[ℝ] B))
      (B →L[ℝ] B) (ContinuousLinearMap.snd ℝ B (B →L[ℝ] B))).comp
    (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin j => ContinuousLinearMap.inl ℝ B (B →L[ℝ] B)))

theorem norm_readOff_apply_le (j : ℕ)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => B × (B →L[ℝ] B)) (B × (B →L[ℝ] B))) :
    ‖readOff j M‖ ≤ ‖M‖ := by
  simp only [readOff, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousMultilinearMap.compContinuousLinearMapL_apply,
    ContinuousLinearMap.compContinuousMultilinearMapL_apply]
  have hs : ‖ContinuousLinearMap.snd ℝ B (B →L[ℝ] B)‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ _ _
  have hi : ‖ContinuousLinearMap.inl ℝ B (B →L[ℝ] B)‖ ≤ 1 :=
    ContinuousLinearMap.norm_inl_le_one ℝ _ _
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  refine le_trans (mul_le_of_le_one_left (norm_nonneg
    (M.compContinuousLinearMap fun _ => ContinuousLinearMap.inl ℝ B (B →L[ℝ] B))) hs) ?_
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _i : Fin j, ‖ContinuousLinearMap.inl ℝ B (B →L[ℝ] B)‖ ≤ 1 := by
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg (ContinuousLinearMap.inl ℝ B (B →L[ℝ] B))) hi
  calc ‖M‖ * ∏ _i : Fin j, ‖ContinuousLinearMap.inl ℝ B (B →L[ℝ] B)‖ ≤ ‖M‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg M)
    _ = ‖M‖ := mul_one _

theorem iteratedFDeriv_snd_iota {g : B × (B →L[ℝ] B) → B × (B →L[ℝ] B)} {k : ℕ}
    (hg : ContDiff ℝ k g) {j : ℕ} (hj : j ≤ k) (z : B) :
    iteratedFDeriv ℝ j (fun z => (g (z, ContinuousLinearMap.id ℝ B)).2) z =
      readOff j (iteratedFDeriv ℝ j g (z, ContinuousLinearMap.id ℝ B)) := by
  set c : B × (B →L[ℝ] B) := (0, ContinuousLinearMap.id ℝ B)
  have e : (fun z => (g (z, ContinuousLinearMap.id ℝ B)).2) =
      ContinuousLinearMap.snd ℝ B (B →L[ℝ] B) ∘
        ((fun q => g (q + c)) ∘ ContinuousLinearMap.inl ℝ B (B →L[ℝ] B)) := by
    funext z; simp [c]
  have hgc : ContDiff ℝ k (fun q => g (q + c)) := hg.comp (contDiff_id.add contDiff_const)
  have hj' : (j : WithTop ℕ∞) ≤ k := by exact_mod_cast hj
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_left _
    ((hgc.comp (ContinuousLinearMap.inl ℝ B (B →L[ℝ] B)).contDiff).contDiffAt) hj',
    ContinuousLinearMap.iteratedFDeriv_comp_right _ hgc z hj', iteratedFDeriv_comp_add_right]
  simp [readOff, c]

end Iota

/-- **L1, `C^k` step.** Uniform-constant `C^k` dependence on `[0, T]` (induction on `k`). -/
theorem flow_contDiff_nat (k : ℕ) :
    ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      (T : ℝ) (Cs : ℕ → ℝ), 0 ≤ T → ∃ C : ℕ → ℝ, ∀ (H : ℝ → B → B) (u : B → ℝ → B),
        IsJC H → HasDerivBounds Cs H → IsSolFam H T u →
        (∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ k (fun z => u z t)) ∧
        (∀ j ≤ k, ContinuousOn (fun p : ℝ × B => iteratedFDeriv ℝ j (fun z => u z p.1) p.2)
          (Icc 0 T ×ˢ univ)) ∧
        (∀ j, 1 ≤ j → j ≤ k → ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
          ‖iteratedFDeriv ℝ j (fun z => u z t) z‖ ≤ C j) := by
  induction k with
  | zero =>
    intro B _ _ _ T Cs hT
    letI : MeasurableSpace B := borel B
    haveI : BorelSpace B := ⟨rfl⟩
    refine ⟨fun _ => 0, fun H u hH hb hu => ⟨fun t ht => ?_, fun j hj => ?_, fun j h1 h2 => ?_⟩⟩
    · obtain ⟨Φ, -, h2⟩ := flow_first hH hb hT hu
      exact contDiff_zero.2 ((h2 t ht).2.1.continuous)
    · obtain rfl : j = 0 := by omega
      exact flow_jointCont_zero hH hb hT hu
    · omega
  | succ k ih =>
    intro B _ _ _ T Cs hT
    letI : MeasurableSpace B := borel B
    haveI : BorelSpace B := ⟨rfl⟩
    set E : ℝ := Real.exp (|Cs 1| * T) with hE
    set R : ℝ := E + 1 with hRdef
    have hR : 0 < R := by positivity
    obtain ⟨Cc, hCc⟩ := exists_cut_bounds (B := B) hR
    obtain ⟨Ct, hCt⟩ := ih (B := B × (B →L[ℝ] B)) T (liftBounds Cs Cc) hT
    refine ⟨fun n => if n ≤ 1 then E else Ct (n - 1), fun H u hH hb hu => ?_⟩
    obtain ⟨Φ, hΦ1, hΦ2⟩ := flow_first hH hb hT hu
    -- lifted field and lifted solutions
    set G := liftF H R with hGdef
    have hGJ : IsJC G := isJC_liftF hH hR
    have hGb : HasDerivBounds (liftBounds Cs Cc) G := hasDerivBounds_liftF hH hb hR hCc
    obtain ⟨Y, hY⟩ := (isC1FieldM_of_isJC hGJ hGb).exists_flow hT
    set ut : B × (B →L[ℝ] B) → ℝ → B × (B →L[ℝ] B) := fun p t => Y 0 t p with hutdef
    have hut : IsSolFam G T ut := fun p => hY 0 ⟨le_rfl, hT⟩ p
    obtain ⟨hIc, hIj, hIb⟩ := hCt G ut hGJ hGb hut
    -- identification of the lifted solution from `(z, id)`
    have hGc : Continuous (fun p : ℝ × (B × (B →L[ℝ] B)) => G p.1 p.2) := hGJ.continuous
    have hGl : ∀ s y y', ‖G s y - G s y'‖ ≤ liftBounds Cs Cc 1 * ‖y - y'‖ :=
      hGb.lipschitz (fun s => (hGJ.1 s).differentiable (by simp))
    have hident : ∀ z, ∀ t ∈ Icc (0 : ℝ) T,
        (u z t, Φ z t) = ut (z, ContinuousLinearMap.id ℝ B) t := by
      intro z
      have hwc : ContinuousOn (fun t => (u z t, Φ z t)) (Icc 0 T) :=
        (hu z).1.prodMk (hΦ1 z).1.continuousOn
      refine Impl.Holtsmark.volterra_unique (G := G) (a := fun _ => (z, ContinuousLinearMap.id ℝ B))
        (hGb.nonneg le_rfl) hGc hGl hwc (hut _).1 (fun t ht => ?_) (fun t ht => (hut _).2 t ht)
      have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
        rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
      have hint : IntervalIntegrable (fun s => G s (u z s, Φ z s)) volume 0 t :=
        (hGc.comp_continuousOn ((continuousOn_id.prodMk hwc).mono hsub)).intervalIntegrable
      have hcut : ∀ s ∈ uIcc (0 : ℝ) t, G s (u z s, Φ z s) =
          (H s (u z s), (fderiv ℝ (H s) (u z s)).comp (Φ z s)) := by
        intro s hs
        have hs' := hsub hs
        simp only [hGdef, liftF]
        rw [cut_eq_self hR (((hΦ2 s hs').2.2 z).trans (by linarith))]
      have hint1 := hint.1
      ext1
      · simp only [Prod.fst_add]
        rw [intervalIntegral.integral_of_le ht.1, fst_integral hint1,
          ← intervalIntegral.integral_of_le ht.1,
          intervalIntegral.integral_congr (g := fun s => H s (u z s)) (fun s hs => by
            simp only; rw [hcut s hs])]
        exact (hu z).2 t ht
      · simp only [Prod.snd_add]
        rw [intervalIntegral.integral_of_le ht.1, snd_integral hint1,
          ← intervalIntegral.integral_of_le ht.1,
          intervalIntegral.integral_congr (g := fun s => (fderiv ℝ (H s) (u z s)).comp (Φ z s))
            (fun s hs => by simp only; rw [hcut s hs])]
        exact (hΦ1 z).2 t ht
    have hfd : ∀ t ∈ Icc (0 : ℝ) T, fderiv ℝ (fun z => u z t) =
        fun z => (ut (z, ContinuousLinearMap.id ℝ B) t).2 := by
      intro t ht; funext z
      rw [((hΦ2 t ht).1 z).fderiv, ← hident z t ht]
    -- derivatives of order `j + 1` through the read-off map
    have hD : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ≤ k, ∀ z,
        iteratedFDeriv ℝ (j + 1) (fun z => u z t) z =
          (continuousMultilinearCurryRightEquiv' ℝ j B B).symm
            (readOff j (iteratedFDeriv ℝ j (fun p => ut p t) (z, ContinuousLinearMap.id ℝ B))) := by
      intro t ht j hj z
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
      congr 1
      rw [show (fun y => fderiv ℝ (fun z => u z t) y) = fderiv ℝ (fun z => u z t) from rfl,
        hfd t ht]
      exact iteratedFDeriv_snd_iota (hIc t ht) hj z
    refine ⟨fun t ht => ?_, fun j hj => ?_, fun j h1 h2 t ht z => ?_⟩
    · -- `C^{k+1}`
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by push_cast; rfl,
        contDiff_succ_iff_fderiv]
      refine ⟨(hΦ2 t ht).2.1.differentiable (by norm_num), by simp, ?_⟩
      rw [hfd t ht]
      exact ContinuousLinearMap.contDiff (ContinuousLinearMap.snd ℝ B (B →L[ℝ] B)) |>.comp
        ((hIc t ht).comp (contDiff_id.prodMk contDiff_const))
    · -- joint continuity
      rcases j with _ | j
      · exact flow_jointCont_zero hH hb hT hu
      · have hj' : j ≤ k := by omega
        have hcont := hIj j hj'
        refine ContinuousOn.congr (f := fun p : ℝ × B =>
            (continuousMultilinearCurryRightEquiv' ℝ j B B).symm
              (readOff j (iteratedFDeriv ℝ j (fun q => ut q p.1)
                (p.2, ContinuousLinearMap.id ℝ B)))) ?_ (fun p hp => hD p.1 (mem_prod.1 hp).1 j hj' p.2)
        refine (LinearIsometryEquiv.continuous _).comp_continuousOn
          ((ContinuousLinearMap.continuous _).comp_continuousOn ?_)
        refine hcont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
          (fun p hp => ⟨(mem_prod.1 hp).1, mem_univ _⟩)
    · -- bounds
      rcases j with _ | j
      · omega
      · rcases j with _ | j
        · -- order one: the linearised flow
          simp only [zero_add, le_refl, ite_true]
          rw [← norm_fderiv_eq_norm_iteratedFDeriv_one', ((hΦ2 t ht).1 z).fderiv]
          exact (hΦ2 t ht).2.2 z
        · have hj' : j + 1 ≤ k := by omega
          rw [hD t ht (j + 1) hj' z, LinearIsometryEquiv.norm_map]
          refine (norm_readOff_apply_le (j + 1) _).trans ?_
          have : ¬ (j + 1 + 1 ≤ 1) := by omega
          simp only [this, ite_false, Nat.add_sub_cancel]
          exact hIb (j + 1) (by omega) hj' t ht _

end KineticRiesz.LaneA.LocalFlow
