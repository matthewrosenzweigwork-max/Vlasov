module

public import KineticRiesz.Impl.LaneE.FlowFin
public import KineticRiesz.Impl.Holtsmark.FlowGronwall

/-!
# B2 / O1 (top order): Lipschitz dependence of the top derivative of the flow

`flow_topLip k`: if, in addition to the hypotheses of `flow_contDiff_fin k`, the top derivative
`D^{k+1} (H t)` is `L`-Lipschitz (`TopLip (k+1) L H`), then `z ↦ D^{k+1} (u · t) z` is Lipschitz on `[0,T]`
with a constant that depends only on `(B, T, Cs, L)`.

Route:
- Order one: a Gronwall argument on the linearised flow (Holtsmark `gronwall_integral`).
- Higher orders: the same lift as in `flow_contDiff_fin`. `topLip_liftF` shows that the lifted field
  inherits a Lipschitz top derivative (translation and Leibniz bounds); no order beyond `k + 1` is used.

Provenance: adapts lane A's `LocalFlowSmooth`/`LocalFlowLift` (see `FlowFin`), Holtsmark port
`gronwall_integral` (FlowGronwall).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.FlowFin

open Set MeasureTheory KineticRiesz.LaneA.LocalFlow
open scoped ContDiff NNReal

section Aux

variable {E E' X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- The state derivative of order `n` is `L`-Lipschitz, uniformly in time. -/
def TopLip (n : ℕ) (L : ℝ) (G : ℝ → E → X) : Prop :=
  ∀ t y y', ‖iteratedFDeriv ℝ n (G t) y - iteratedFDeriv ℝ n (G t) y'‖ ≤ L * ‖y - y'‖

theorem norm_sub_iteratedFDeriv_mv {f : E → X} {m : ℕ} (hf : ContDiff ℝ (m + 1 : ℕ) f) {M : ℝ}
    (hb : ∀ x, ‖iteratedFDeriv ℝ (m + 1) f x‖ ≤ M) (x y : E) :
    ‖iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m f y‖ ≤ M * ‖x - y‖ := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ m f) :=
    hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m)
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd z)
    (fun z _ => by rw [norm_fderiv_iteratedFDeriv]; exact hb z) convex_univ (mem_univ y) (mem_univ x)

theorem norm_sub_iteratedFDeriv_succ (f : E → X) (n : ℕ) (x y : E) :
    ‖iteratedFDeriv ℝ (n + 1) f x - iteratedFDeriv ℝ (n + 1) f y‖ =
      ‖iteratedFDeriv ℝ n (fderiv ℝ f) x - iteratedFDeriv ℝ n (fderiv ℝ f) y‖ := by
  rw [← dist_eq_norm, ← dist_eq_norm, iteratedFDeriv_succ_eq_comp_right,
    iteratedFDeriv_succ_eq_comp_right]
  simp only [Function.comp_apply]
  exact LinearIsometryEquiv.dist_map _ _ _

theorem norm_sub_iteratedFDeriv_zero (f : E → X) (x y : E) :
    ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 f y‖ = ‖f x - f y‖ := by
  rw [← dist_eq_norm, ← dist_eq_norm, iteratedFDeriv_zero_eq_comp]
  simp only [Function.comp_apply]
  exact LinearIsometryEquiv.dist_map _ _ _

theorem norm_sub_iteratedFDeriv_one (f : E → X) (x y : E) :
    ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 f y‖ = ‖fderiv ℝ f x - fderiv ℝ f y‖ := by
  rw [norm_sub_iteratedFDeriv_succ, norm_sub_iteratedFDeriv_zero]

theorem iteratedFDeriv_shift_sub {f : E → X} {n : ℕ} (hf : ContDiff ℝ n f) (a x : E) :
    iteratedFDeriv ℝ n (fun y => f (y + a) - f y) x =
      iteratedFDeriv ℝ n f (x + a) - iteratedFDeriv ℝ n f x := by
  have h1 : ContDiff ℝ n (fun y => f (y + a)) := hf.comp (contDiff_id.add contDiff_const)
  rw [show (fun y => f (y + a) - f y) = (fun y => f (y + a)) - f from rfl,
    iteratedFDeriv_sub_apply h1.contDiffAt hf.contDiffAt, iteratedFDeriv_comp_add_right]

theorem norm_iteratedFDeriv_comp_clm_le {g : E → X} (π : E' →L[ℝ] E) (hπ : ‖π‖ ≤ 1) {j N : ℕ}
    (hg : ContDiff ℝ N g) (hj : j ≤ N) (x : E') :
    ‖iteratedFDeriv ℝ j (fun y => g (π y)) x‖ ≤ ‖iteratedFDeriv ℝ j g (π x)‖ := by
  rw [show (fun y => g (π y)) = g ∘ π from rfl, π.iteratedFDeriv_comp_right hg x (by exact_mod_cast hj)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _i : Fin j, ‖π‖ ≤ 1 := by
    rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg π) hπ
  calc ‖iteratedFDeriv ℝ j g (π x)‖ * ∏ _i : Fin j, ‖π‖
      ≤ ‖iteratedFDeriv ℝ j g (π x)‖ * 1 := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = _ := mul_one _

theorem norm_iteratedFDeriv_clm_comp_le {g : E → X} (L : X →L[ℝ] Y) (hL : ‖L‖ ≤ 1) {j N : ℕ}
    (hg : ContDiff ℝ N g) (hj : j ≤ N) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y => L (g y)) x‖ ≤ ‖iteratedFDeriv ℝ j g x‖ := by
  refine (L.norm_iteratedFDeriv_comp_left hg.contDiffAt (by exact_mod_cast hj)).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) hL

end Aux

section LiftLip

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- The Lipschitz constant of the top derivative of the lifted field. -/
def liftLip (n : ℕ) (Cs Cc : ℕ → ℝ) (L : ℝ) : ℝ :=
  Cs (n + 1) + ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
    ((|Cs (i + 2)| + |L|) * Cc (n - i) + Cs (i + 1) * Cc (n - i + 1))

theorem topLip_liftF {n : ℕ} {H : ℝ → B → B} (hH : IsJCn (n + 1) H) {Cs : ℕ → ℝ}
    (hb : HasDBn (n + 1) Cs H) {L : ℝ} (hL : TopLip (n + 1) L H) {R : ℝ} (hR : 0 < R)
    {Cc : ℕ → ℝ} (hCc : ∀ j ξ, ‖iteratedFDeriv ℝ j (cut (B := B) R) ξ‖ ≤ Cc j) :
    TopLip n (liftLip n Cs Cc L) (liftF H R) := by
  intro t p p'
  set fs := ContinuousLinearMap.fst ℝ B (B →L[ℝ] B)
  set sn := ContinuousLinearMap.snd ℝ B (B →L[ℝ] B)
  set il := ContinuousLinearMap.inl ℝ B (B →L[ℝ] B)
  set ir := ContinuousLinearMap.inr ℝ B (B →L[ℝ] B)
  set Bl := ContinuousLinearMap.compL ℝ B B B
  set e := p - p' with he
  have hfs : ‖fs‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ _ _
  have hsn : ‖sn‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ _ _
  have hil : ‖il‖ ≤ 1 := ContinuousLinearMap.norm_inl_le_one ℝ _ _
  have hir : ‖ir‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ _ _
  have hBl : ‖Bl‖ ≤ 1 := ContinuousLinearMap.norm_compL_le ℝ B B B
  have hfse : ‖fs e‖ ≤ ‖e‖ := (fs.le_opNorm e).trans (mul_le_of_le_one_left (norm_nonneg _) hfs)
  have hsne : ‖sn e‖ ≤ ‖e‖ := (sn.le_opNorm e).trans (mul_le_of_le_one_left (norm_nonneg _) hsn)
  have hCc0 : ∀ j, 0 ≤ Cc j := fun j => (norm_nonneg _).trans (hCc j 0)
  have hcut : ContDiff ℝ ∞ (cut (B := B) R) := contDiff_cut hR
  have hk : ∀ k : ℕ, ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := fun k => by exact_mod_cast le_top
  have hHt : ContDiff ℝ (n + 1 : ℕ) (H t) := hH.1 t
  have hDH : ContDiff ℝ n (fderiv ℝ (H t)) := (isJCn_fderiv hH).1 t
  -- the pieces
  set h1 : B → B := fun y => H t (y + fs e) - H t y with hh1
  set ga : B → (B →L[ℝ] B) := fun y => fderiv ℝ (H t) (y + fs e) - fderiv ℝ (H t) y with hga
  set gb : (B →L[ℝ] B) → (B →L[ℝ] B) := fun w => cut R (w + sn e) with hgb
  set gd : (B →L[ℝ] B) → (B →L[ℝ] B) := fun w => cut R (w + sn e) - cut R w with hgd
  have hh1c : ContDiff ℝ (n + 1 : ℕ) h1 := (hHt.comp (contDiff_id.add contDiff_const)).sub hHt
  have hgac : ContDiff ℝ n ga := (hDH.comp (contDiff_id.add contDiff_const)).sub hDH
  have hgbc : ContDiff ℝ ∞ gb := hcut.comp (contDiff_id.add contDiff_const)
  have hgdc : ContDiff ℝ ∞ gd := (hcut.comp (contDiff_id.add contDiff_const)).sub hcut
  have hFeq : (fun x => liftF H R t (x + e) - liftF H R t x) = fun x =>
      il (h1 (fs x)) + ir (Bl (ga (fs x)) (gb (sn x)) + Bl (fderiv ℝ (H t) (fs x)) (gd (sn x))) := by
    funext x
    simp only [liftF, hh1, hga, hgb, hgd, map_add, fs, sn, il, ir, Bl,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearMap.compL_apply, Prod.fst_add, Prod.snd_add]
    ext1
    · simp
    · simp only [Prod.snd_sub, Prod.mk_add_mk, add_zero, zero_add]
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
      abel
  -- reduce to the shifted difference
  have hFc : ContDiff ℝ n (liftF H R t) := (isJCn_liftF hH hR).1 t
  have hpp : p = p' + e := by rw [he]; abel
  rw [hpp, ← iteratedFDeriv_shift_sub hFc e p', hFeq]
  have hnN : ((n : ℕ) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := le_rfl
  have hA : ContDiff ℝ n (fun x => il (h1 (fs x))) :=
    il.contDiff.comp ((hh1c.of_le (by exact_mod_cast Nat.le_succ n)).comp fs.contDiff)
  have hBab : ContDiff ℝ n (fun x : B × (B →L[ℝ] B) => Bl (ga (fs x)) (gb (sn x))) :=
    Bl.isBoundedBilinearMap.contDiff.comp ((hgac.comp fs.contDiff).prodMk
      ((hgbc.comp sn.contDiff).of_le (hk n)))
  have hBcd : ContDiff ℝ n (fun x : B × (B →L[ℝ] B) => Bl (fderiv ℝ (H t) (fs x)) (gd (sn x))) :=
    Bl.isBoundedBilinearMap.contDiff.comp ((hDH.comp fs.contDiff).prodMk
      ((hgdc.comp sn.contDiff).of_le (hk n)))
  have hadd := iteratedFDeriv_add_apply (x := p') (f := fun x => il (h1 (fs x)))
    (g := fun x => ir (Bl (ga (fs x)) (gb (sn x)) + Bl (fderiv ℝ (H t) (fs x)) (gd (sn x))))
    hA.contDiffAt (ir.contDiff.comp (hBab.add hBcd)).contDiffAt
  simp only [Pi.add_def] at hadd
  rw [hadd]
  -- first piece
  have hP1 : ‖iteratedFDeriv ℝ n (fun x => il (h1 (fs x))) p'‖ ≤ Cs (n + 1) * ‖e‖ := by
    refine (norm_iteratedFDeriv_clm_comp_le il hil (hh1c.comp fs.contDiff) (Nat.le_succ n) p').trans ?_
    refine (norm_iteratedFDeriv_comp_clm_le fs hfs hh1c (Nat.le_succ n) p').trans ?_
    rw [iteratedFDeriv_shift_sub (hHt.of_le (by exact_mod_cast Nat.le_succ n))]
    refine (norm_sub_iteratedFDeriv_mv hHt (fun x => hb (n + 1) (by omega) le_rfl t x) _ _).trans ?_
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left hfse (hb.nonneg (by omega) le_rfl)
  -- the bilinear pieces
  have hga_b : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun x : B × (B →L[ℝ] B) => ga (fs x)) p'‖ ≤
      (|Cs (i + 2)| + |L|) * ‖e‖ := by
    intro i hi
    refine (norm_iteratedFDeriv_comp_clm_le fs hfs hgac hi p').trans ?_
    rw [iteratedFDeriv_shift_sub (hDH.of_le (by exact_mod_cast hi))]
    have hle : ‖iteratedFDeriv ℝ i (fderiv ℝ (H t)) (fs p' + fs e) -
        iteratedFDeriv ℝ i (fderiv ℝ (H t)) (fs p')‖ ≤ (|Cs (i + 2)| + |L|) * ‖fs e‖ := by
      rcases Nat.lt_or_ge i n with hin | hin
      · have hDi : ContDiff ℝ (i + 1 : ℕ) (fderiv ℝ (H t)) := hDH.of_le (by exact_mod_cast hin)
        refine (norm_sub_iteratedFDeriv_mv hDi (M := |Cs (i + 2)|) (fun x => ?_) _ _).trans ?_
        · rw [← norm_fderiv_iteratedFDeriv, norm_fderiv_iteratedFDeriv, norm_iteratedFDeriv_fderiv]
          exact (hb (i + 2) (by omega) (by omega) t x).trans (le_abs_self _)
        · rw [add_sub_cancel_left]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (norm_nonneg _)
      · obtain rfl : i = n := le_antisymm hi hin
        rw [← norm_sub_iteratedFDeriv_succ]
        refine (hL t _ _).trans ?_
        rw [add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_right ((le_abs_self L).trans (le_add_of_nonneg_left (abs_nonneg _)))
          (norm_nonneg _)
    exact hle.trans (mul_le_mul_of_nonneg_left hfse (by positivity))
  have hgb_b : ∀ j, ‖iteratedFDeriv ℝ j (fun x : B × (B →L[ℝ] B) => gb (sn x)) p'‖ ≤ Cc j := by
    intro j
    refine (norm_iteratedFDeriv_comp_clm_le sn hsn (hgbc.of_le (hk j)) le_rfl p').trans ?_
    rw [hgb, iteratedFDeriv_comp_add_right]
    exact hCc _ _
  have hc_b : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun x : B × (B →L[ℝ] B) => fderiv ℝ (H t) (fs x)) p'‖ ≤
      Cs (i + 1) := by
    intro i hi
    refine (norm_iteratedFDeriv_comp_clm_le fs hfs hDH hi p').trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact hb (i + 1) (by omega) (by omega) t _
  have hgd_b : ∀ j, ‖iteratedFDeriv ℝ j (fun x : B × (B →L[ℝ] B) => gd (sn x)) p'‖ ≤
      Cc (j + 1) * ‖e‖ := by
    intro j
    refine (norm_iteratedFDeriv_comp_clm_le sn hsn (hgdc.of_le (hk j)) le_rfl p').trans ?_
    rw [hgd, iteratedFDeriv_shift_sub (hcut.of_le (hk j))]
    refine (norm_sub_iteratedFDeriv_mv (hcut.of_le (hk (j + 1))) (fun x => hCc (j + 1) x) _ _).trans ?_
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left hsne (hCc0 _)
  have hP2 : ‖iteratedFDeriv ℝ n (fun x => ir (Bl (ga (fs x)) (gb (sn x)) +
      Bl (fderiv ℝ (H t) (fs x)) (gd (sn x)))) p'‖ ≤
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ((|Cs (i + 2)| + |L|) * Cc (n - i) + Cs (i + 1) * Cc (n - i + 1))) * ‖e‖ := by
    refine (norm_iteratedFDeriv_clm_comp_le ir hir (hBab.add hBcd) le_rfl p').trans ?_
    have hadd2 := iteratedFDeriv_add_apply (x := p') hBab.contDiffAt hBcd.contDiffAt
    simp only [Pi.add_def] at hadd2
    rw [hadd2]
    have hab := Bl.norm_iteratedFDeriv_le_of_bilinear (hgac.comp fs.contDiff)
      ((hgbc.comp sn.contDiff).of_le (hk n)) p' (n := n) hnN
    have hcd := Bl.norm_iteratedFDeriv_le_of_bilinear (hDH.comp fs.contDiff)
      ((hgdc.comp sn.contDiff).of_le (hk n)) p' (n := n) hnN
    have hab' : ‖iteratedFDeriv ℝ n (fun x : B × (B →L[ℝ] B) => Bl (ga (fs x)) (gb (sn x))) p'‖ ≤
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ((|Cs (i + 2)| + |L|) * ‖e‖) * Cc (n - i) := by
      refine hab.trans ((mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => by positivity) hBl).trans ?_)
      refine Finset.sum_le_sum fun i hi => ?_
      have hin : i ≤ n := by have := Finset.mem_range.1 hi; omega
      gcongr
      · exact hga_b i hin
      · exact hgb_b _
    have hcd' : ‖iteratedFDeriv ℝ n (fun x : B × (B →L[ℝ] B) =>
        Bl (fderiv ℝ (H t) (fs x)) (gd (sn x))) p'‖ ≤
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Cs (i + 1) * (Cc (n - i + 1) * ‖e‖) := by
      refine hcd.trans ((mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => by positivity) hBl).trans ?_)
      refine Finset.sum_le_sum fun i hi => ?_
      have hin : i ≤ n := by have := Finset.mem_range.1 hi; omega
      have hCs0 : 0 ≤ Cs (i + 1) := hb.nonneg (by omega) (by omega)
      gcongr
      · exact hc_b i hin
      · exact hgd_b _
    refine (norm_add_le_of_le (E := ContinuousMultilinearMap ℝ (fun _ : Fin n => B × (B →L[ℝ] B))
      (B →L[ℝ] B)) hab' hcd').trans (le_of_eq ?_)
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine (norm_add_le_of_le (E := ContinuousMultilinearMap ℝ (fun _ : Fin n => B × (B →L[ℝ] B))
    (B × (B →L[ℝ] B))) hP1 hP2).trans (le_of_eq ?_)
  unfold liftLip
  ring

end LiftLip

section Flow

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [FiniteDimensional ℝ B]

/-- Order one: the linearised flow is Lipschitz in the initial point (Gronwall). -/
theorem flow_lip_one {Cs : ℕ → ℝ} {L : ℝ} {H : ℝ → B → B} (hH : IsJCn (0 + 1) H)
    (hb : HasDBn (0 + 1) Cs H) (hL : TopLip (0 + 1) L H) {T : ℝ} (hT : 0 ≤ T) {u : B → ℝ → B}
    (hu : IsSolFam H T u) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ z z', ‖iteratedFDeriv ℝ (0 + 1) (fun z => u z t) z -
      iteratedFDeriv ℝ (0 + 1) (fun z => u z t) z'‖ ≤
      (|L| * Real.exp (|Cs 1| * T) ^ 2 * T * Real.exp (|Cs 1| * T)) * ‖z - z'‖ := by
  obtain ⟨Φ, hΦ1, hΦ2⟩ := flow_first_n hH hb hT hu
  set E := Real.exp (|Cs 1| * T) with hE
  have hC1 : 0 ≤ Cs 1 := hb.nonneg le_rfl le_rfl
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hulip : ∀ s ∈ Icc (0 : ℝ) T, ∀ z z', ‖u z s - u z' s‖ ≤ E * ‖z - z'‖ := fun s hs z z' =>
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => ((hΦ2 s hs).1 x).differentiableAt)
      (fun x _ => by rw [((hΦ2 s hs).1 x).fderiv]; exact (hΦ2 s hs).2.2 x) convex_univ
      (mem_univ z') (mem_univ z)
  have hDl : ∀ s y y', ‖fderiv ℝ (H s) y - fderiv ℝ (H s) y'‖ ≤ |L| * ‖y - y'‖ := fun s y y' => by
    rw [← norm_sub_iteratedFDeriv_one]
    exact (hL s y y').trans (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _))
  have hDc : Continuous (fun p : ℝ × B => fderiv ℝ (H p.1) p.2) := (isJCn_fderiv hH).continuous
  have hint : ∀ w, ∀ s ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun r => (fderiv ℝ (H r) (u w r)).comp (Φ w r)) volume 0 s := by
    intro w s hs
    have hsub : uIcc (0 : ℝ) s ⊆ Icc 0 T := by
      rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
    have h1 : ContinuousOn (fun r => fderiv ℝ (H r) (u w r)) (Icc 0 T) :=
      hDc.comp_continuousOn (continuousOn_id.prodMk (hu w).1)
    exact ((h1.clm_comp (hΦ1 w).1.continuousOn).mono hsub).intervalIntegrable
  intro t ht z z'
  rw [norm_sub_iteratedFDeriv_one, ((hΦ2 t ht).1 z).fderiv, ((hΦ2 t ht).1 z').fderiv]
  have hφc : ContinuousOn (fun s => ‖Φ z s - Φ z' s‖) (Icc 0 T) :=
    ((hΦ1 z).1.sub (hΦ1 z').1).norm.continuousOn
  have hA0 : 0 ≤ |L| * E ^ 2 * T * ‖z - z'‖ :=
    mul_nonneg (mul_nonneg (by positivity) hT) (norm_nonneg _)
  have hbound : ∀ s ∈ Icc (0 : ℝ) T, ‖Φ z s - Φ z' s‖ ≤
      |L| * E ^ 2 * T * ‖z - z'‖ + Cs 1 * ∫ r in (0 : ℝ)..s, ‖Φ z r - Φ z' r‖ := by
    intro s hs
    have hsub : uIcc (0 : ℝ) s ⊆ Icc 0 T := by
      rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
    rw [(hΦ1 z).2 s hs, (hΦ1 z').2 s hs, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hint z s hs) (hint z' s hs)]
    refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
    have hpt : ∀ r ∈ Icc (0 : ℝ) s, ‖(fderiv ℝ (H r) (u z r)).comp (Φ z r) -
        (fderiv ℝ (H r) (u z' r)).comp (Φ z' r)‖ ≤
        |L| * E ^ 2 * ‖z - z'‖ + Cs 1 * ‖Φ z r - Φ z' r‖ := by
      intro r hr
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1, hr.2.trans hs.2⟩
      have e : (fderiv ℝ (H r) (u z r)).comp (Φ z r) - (fderiv ℝ (H r) (u z' r)).comp (Φ z' r) =
          (fderiv ℝ (H r) (u z r) - fderiv ℝ (H r) (u z' r)).comp (Φ z r) +
            (fderiv ℝ (H r) (u z' r)).comp (Φ z r - Φ z' r) := by
        rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc ‖fderiv ℝ (H r) (u z r) - fderiv ℝ (H r) (u z' r)‖ * ‖Φ z r‖
            ≤ (|L| * (E * ‖z - z'‖)) * E := by
              gcongr
              · exact (hDl r _ _).trans (mul_le_mul_of_nonneg_left (hulip r hrT z z') (abs_nonneg _))
              · exact (hΦ2 r hrT).2.2 z
          _ = |L| * E ^ 2 * ‖z - z'‖ := by ring
      · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (hb.fderiv_le le_rfl r _) (norm_nonneg _)
    have hφi : IntervalIntegrable (fun r => ‖Φ z r - Φ z' r‖) volume 0 s :=
      (hφc.mono hsub).intervalIntegrable
    have hle := intervalIntegral.integral_mono_on hs.1 (((hint z s hs).sub (hint z' s hs)).norm)
      ((intervalIntegrable_const (c := |L| * E ^ 2 * ‖z - z'‖)).add (hφi.const_mul (Cs 1))) hpt
    refine hle.trans ?_
    rw [intervalIntegral.integral_add intervalIntegrable_const (hφi.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul, sub_zero]
    have h0 : 0 ≤ |L| * E ^ 2 * ‖z - z'‖ := by positivity
    have : s * (|L| * E ^ 2 * ‖z - z'‖) ≤ |L| * E ^ 2 * T * ‖z - z'‖ := by
      nlinarith [hs.2]
    linarith
  have hg := Impl.Holtsmark.gronwall_integral hC1 hφc hbound t ht
  refine hg.trans ?_
  have hex : Real.exp (Cs 1 * t) ≤ E := Real.exp_le_exp.2 (by
    rw [abs_of_nonneg hC1]; exact mul_le_mul_of_nonneg_left ht.2 hC1)
  calc _ ≤ |L| * E ^ 2 * T * ‖z - z'‖ * E := mul_le_mul_of_nonneg_left hex hA0
    _ = _ := by ring

end Flow

/-- **O1, top order.** The top derivative of the flow is Lipschitz, with a constant depending only on
`(B, T, Cs, L)`. -/
theorem flow_topLip (k : ℕ) :
    ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      (T : ℝ) (Cs : ℕ → ℝ) (L : ℝ), 0 ≤ T → ∃ C' : ℝ, ∀ (H : ℝ → B → B) (u : B → ℝ → B),
        IsJCn (k + 1) H → HasDBn (k + 1) Cs H → TopLip (k + 1) L H → IsSolFam H T u →
        ∀ t ∈ Icc (0 : ℝ) T, ∀ z z', ‖iteratedFDeriv ℝ (k + 1) (fun z => u z t) z -
          iteratedFDeriv ℝ (k + 1) (fun z => u z t) z'‖ ≤ C' * ‖z - z'‖ := by
  induction k with
  | zero =>
    intro B _ _ _ T Cs L hT
    let _ : MeasurableSpace B := borel B
    have : BorelSpace B := ⟨rfl⟩
    exact ⟨_, fun H u hH hb hL hu => flow_lip_one hH hb hL hT hu⟩
  | succ k ih =>
    intro B _ _ _ T Cs L hT
    let _ : MeasurableSpace B := borel B
    have : BorelSpace B := ⟨rfl⟩
    set E : ℝ := Real.exp (|Cs 1| * T) with hE
    set R : ℝ := E + 1 with hRdef
    have hR : 0 < R := by positivity
    obtain ⟨Cc, hCc⟩ := exists_cut_bounds (B := B) hR
    obtain ⟨Ct, hCt⟩ := flow_contDiff_fin k (B := B × (B →L[ℝ] B)) T (liftBounds Cs Cc) hT
    obtain ⟨C'', hC''⟩ := ih (B := B × (B →L[ℝ] B)) T (liftBounds Cs Cc) (liftLip (k + 1) Cs Cc L) hT
    refine ⟨C'', fun H u hH hb hL hu t ht z z' => ?_⟩
    have hGJ : IsJCn (k + 1) (liftF H R) := isJCn_liftF hH hR
    have hGb : HasDBn (k + 1) (liftBounds Cs Cc) (liftF H R) := hasDBn_liftF hH hb hR hCc
    have hGL : TopLip (k + 1) (liftLip (k + 1) Cs Cc L) (liftF H R) := topLip_liftF hH hb hL hR hCc
    obtain ⟨ut, hut, hfd⟩ := lift_fderiv hH hb hT hu hR (by linarith)
    obtain ⟨hIc, -, -⟩ := hCt _ ut hGJ hGb hut
    have hD : ∀ w, iteratedFDeriv ℝ (k + 1 + 1) (fun z => u z t) w =
        (continuousMultilinearCurryRightEquiv' ℝ (k + 1) B B).symm
          (readOff (k + 1) (iteratedFDeriv ℝ (k + 1) (fun p => ut p t)
            (w, ContinuousLinearMap.id ℝ B))) := by
      intro w
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
      congr 1
      rw [show (fun y => fderiv ℝ (fun z => u z t) y) = fderiv ℝ (fun z => u z t) from rfl,
        hfd t ht]
      exact iteratedFDeriv_snd_iota (hIc t ht) le_rfl w
    rw [hD, hD, ← dist_eq_norm, LinearIsometryEquiv.dist_map, dist_eq_norm,
      ← ContinuousLinearMap.map_sub]
    refine (norm_readOff_apply_le (k + 1) _).trans ?_
    refine (hC'' _ ut hGJ hGb hGL hut t ht _ _).trans (le_of_eq ?_)
    congr 1
    simp [Prod.norm_def]

end KineticRiesz.Impl.LaneE.FlowFin
