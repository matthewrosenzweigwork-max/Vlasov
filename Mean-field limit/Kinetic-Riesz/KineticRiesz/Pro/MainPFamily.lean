module
public import KineticRiesz.Pro.MainPDef

/-! Uniform local Lipschitz estimates in the state, with continuous parameters. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

namespace Fine

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {X Y V : Type*} [NormedAddCommGroup X] 
    [NormedAddCommGroup Y] 
    [NormedAddCommGroup V] 

structure Family (g : A → X → Y) : Prop where
  cont : Continuous (fun p : A × X => g p.1 p.2)
  lip : ∀ U : Set A, IsCompact U → ∀ S : Set X, IsCompact S →
    ∃ C : ℝ≥0, ∀ a ∈ U, LipschitzOnWith C (g a) S

namespace Family

variable {g : A → X → Y}

theorem ofLocal {f : X → Y} (hf : LocallyLipschitz f) :
    Family fun (_ : A) x => f x := by
  refine ⟨hf.continuous.comp continuous_snd, fun _ _ _ hS => ?_⟩
  obtain ⟨C,hC⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
  exact ⟨C,fun _ _ => hC⟩

theorem const {f : A → Y} (hf : Continuous f) : Family fun a (_ : X) => f a :=
  ⟨hf.comp continuous_fst, fun _ _ _ _ => ⟨0,fun a _ => (LipschitzWith.const (f a)).lipschitzOnWith⟩⟩

theorem reindex (hg : Family g) {p : B → A} (hp : Continuous p) :
    Family fun b x => g (p b) x := by
  refine ⟨hg.cont.comp ((hp.comp continuous_fst).prodMk continuous_snd), fun U hU S hS => ?_⟩
  obtain ⟨C,hC⟩ := hg.lip _ (hU.image hp) S hS
  exact ⟨C,fun b hb => hC _ (mem_image_of_mem _ hb)⟩

theorem comp {f : A → Y → V} (hf : Family f) (hg : Family g) :
    Family fun a x => f a (g a x) := by
  refine ⟨hf.cont.comp (continuous_fst.prodMk hg.cont), fun U hU S hS => ?_⟩
  obtain ⟨C,hC⟩ := hg.lip U hU S hS
  obtain ⟨D,hD⟩ := hf.lip U hU _ ((hU.prod hS).image hg.cont)
  exact ⟨D*C, fun a ha => (hD _ ha).comp (hC _ ha) (fun x hx => ⟨(a,x),⟨ha,hx⟩,rfl⟩)⟩

theorem prod {f : A → X → V} (hg : Family g) (hf : Family f) :
    Family fun a x => (g a x, f a x) := by
  refine ⟨hg.cont.prodMk hf.cont,fun U hU S hS => ?_⟩
  obtain ⟨C,hC⟩ := hg.lip U hU S hS
  obtain ⟨D,hD⟩ := hf.lip U hU S hS
  refine ⟨max C D,fun a ha => LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [Prod.dist_eq]
  exact max_le (((hC a ha).dist_le_mul _ hx _ hy).trans
      (mul_le_mul_of_nonneg_right (by simp) dist_nonneg))
    (((hD a ha).dist_le_mul _ hx _ hy).trans (mul_le_mul_of_nonneg_right (by simp) dist_nonneg))

theorem loc [ProperSpace X] (hg : Family g) (a : A) : LocallyLipschitz (g a) := by
  intro x
  obtain ⟨C,hC⟩ := hg.lip _ (isCompact_singleton (x := a)) _ (isCompact_closedBall x 1)
  exact ⟨C,_,closedBall_mem_nhds x zero_lt_one,hC a rfl⟩

variable [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ V]
theorem map {f : Y → V} (hg : Family g) (hf : ContDiff ℝ 1 f) :
    Family fun a x => f (g a x) := (ofLocal hf.locallyLipschitz).comp hg

theorem sub {f : A → X → Y} (hg : Family g) (hf : Family f) :
    Family fun a x => g a x - f a x :=
  (hg.prod hf).map (contDiff_fst.sub contDiff_snd)

theorem add {f : A → X → Y} (hg : Family g) (hf : Family f) :
    Family fun a x => g a x + f a x :=
  (hg.prod hf).map (contDiff_fst.add contDiff_snd)

theorem ofParam [FiniteDimensional ℝ X] {f : ℝ → X → Y}
    (hf : IsParamC1On (Icc (0:ℝ) T) f) :
    Family fun a x => f (projIcc (0:ℝ) T T.2 a) x := by
  refine ⟨hf.1.comp_continuous (((continuous_subtype_val.comp (continuous_projIcc (h := T.2))).comp
      continuous_fst).prodMk continuous_snd) (fun p => ⟨(projIcc _ _ T.2 p.1).2,mem_univ _⟩),
    fun U hU S hS => ?_⟩
  obtain ⟨R,hR⟩ := hS.isBounded.subset_closedBall (0:X)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:X) R)).exists_bound_of_continuousOn
    (hf.2.2.mono (prod_mono (Subset.refl _) (subset_univ _)))
  refine ⟨C.toNNReal, fun a _ => LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  let t := projIcc (0:ℝ) T T.2 a
  rw [dist_eq_norm,dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := f t)
    (f' := fderiv ℝ (f t)) (s := closedBall 0 R)
    (fun z _ => (hf.2.1 t t.2 z).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => (hC (t,z) ⟨t.2,hz⟩).trans (Real.le_coe_toNNReal _))
    (convex_closedBall _ _) (hR hy) (hR hx)

#print axioms ofParam
end Family
end Fine
end KineticRiesz.Pro.MainC
