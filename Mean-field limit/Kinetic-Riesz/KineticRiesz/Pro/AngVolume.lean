module
public import KineticRiesz.Pro.CutInvariant
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Velocity-strip estimate in the angular cutoff (manuscript lines 5420–5432).
The rectangular volume calculation specializes C4C1Dens.volume_plane_slab_le
to one restricted coordinate after an orthogonal reflection. -/
set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneE.C4
open MeasureTheory Set Metric
open LaneA.LemEst KineticRiesz.LaneF
open scoped RealInnerProductSpace NNReal ENNReal
variable {d q : ℕ}

theorem volume_axial_slab_le (a : Fin d) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) :
    volume {v : Pos d | ‖v‖ ≤ R ∧ |v.ofLp a| ≤ ε} ≤ ENNReal.ofReal ((2 * ε) ^ 1 * (2 * R) ^ (d - 1)) := by
  classical
  set P : Fin d → Prop := fun i => i = a with hP
  set r : Fin d → ℝ := fun i => if P i then ε else R with hr
  have hr0 : ∀ i, 0 ≤ r i := fun i => by simp only [hr]; split_ifs <;> assumption
  have hsub : {v : Pos d | ‖v‖ ≤ R ∧ |v.ofLp a| ≤ ε} ⊆
      (WithLp.ofLp : Pos d → (Fin d → ℝ)) ⁻¹' (univ : Set (Fin d)).pi (fun i => Icc (-(r i)) (r i)) := by
    rintro v ⟨hvR, hvε⟩
    simp only [mem_preimage, mem_pi, mem_univ, mem_Icc]
    intro i _
    rw [← abs_le, ← Real.norm_eq_abs]
    simp only [hr]
    split_ifs with hi
    · change i = a at hi
      subst i
      rwa [Real.norm_eq_abs]
    · exact (PiLp.norm_apply_le _ _).trans hvR
  have hbox : MeasurableSet ((univ : Set (Fin d)).pi (fun i => Icc (-(r i)) (r i))) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hcard : (Finset.univ.filter P).card = 1 := by
    have : Finset.univ.filter P = {a} := by
      ext i; simp [hP]
    rw [this, Finset.card_singleton]
  have hcard' : (Finset.univ.filter fun i => ¬ P i).card = d - 1 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d))) P
    rw [hcard, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hprod : ∏ i, (2 * r i) = (2 * ε) ^ 1 * (2 * R) ^ (d - 1) := by
    have e : (fun i => 2 * r i) = fun i => if P i then 2 * ε else 2 * R := by
      funext i; simp only [hr]; split_ifs <;> rfl
    rw [e, Finset.prod_ite, Finset.prod_const, Finset.prod_const, hcard, hcard']
  calc volume {v : Pos d | ‖v‖ ≤ R ∧ |v.ofLp a| ≤ ε}
      ≤ volume ((WithLp.ofLp : Pos d → (Fin d → ℝ)) ⁻¹' (univ : Set (Fin d)).pi (fun i => Icc (-(r i)) (r i))) :=
        measure_mono hsub
    _ = volume ((univ : Set (Fin d)).pi (fun i => Icc (-(r i)) (r i))) :=
        (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hbox.nullMeasurableSet
    _ = ∏ i, ENNReal.ofReal (2 * r i) := by
        rw [volume_pi_pi]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Real.volume_Icc]; congr 1; ring
    _ = ENNReal.ofReal ((2 * ε) ^ 1 * (2 * R) ^ (d - 1)) := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by linarith [hr0 i]), hprod]


theorem jvec_norm (hq : 2 * q ≤ d) (k : Fin q) (y : Pos d) :
    ‖jvec hq k y‖ = ‖pvec hq k y‖ := by
  have hx (x : Pos d) : ⟪x, jvec hq k y⟫ =
      -y.ofLp (ixB hq k) * x.ofLp (ixA hq k) + y.ofLp (ixA hq k) * x.ofLp (ixB hq k) := by
    simp only [jvec, inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right,
      one_mul, RCLike.conj_to_real]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_pvec_squared, ← real_inner_self_eq_norm_sq, hx]
  simp [jvec, PiLp.add_apply, PiLp.smul_apply, (ixA_ne_ixB hq k), (ixA_ne_ixB hq k).symm]
  <;> ring

theorem ang_volume_one (hq : 2 * q ≤ d) (k : Fin q) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    {x : Pos d} (hx : Real.sqrt ε ≤ ‖pvec hq k x‖) :
    volume {v : Pos d | ‖v‖ ≤ R ∧ |angMom q hq k (x,v)| ≤ 2 * ε} ≤
      ENNReal.ofReal ((4 * (2 * R) ^ (d - 1)) * Real.sqrt ε) := by
  let e : Pos d := EuclideanSpace.single (ixA hq k) (1 : ℝ)
  let u := jvec hq k x
  have hn : ‖u‖ = ‖‖u‖ • e‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    simp [e]
  let O := (ℝ ∙ (u - ‖u‖ • e))ᗮ.reflection
  have he : O u = ‖u‖ • e := Submodule.reflection_sub hn
  let S := {v : Pos d | ‖v‖ ≤ R ∧ |v.ofLp (ixA hq k)| ≤ 2 * Real.sqrt ε}
  have hS : MeasurableSet S := (isClosed_le continuous_norm continuous_const).measurableSet.inter
    (isClosed_le (continuous_coord _).abs continuous_const).measurableSet
  have hu : Real.sqrt ε ≤ ‖u‖ := (jvec_norm hq k x).symm ▸ hx
  have sub : {v : Pos d | ‖v‖ ≤ R ∧ |angMom q hq k (x,v)| ≤ 2 * ε} ⊆ O ⁻¹' S := by
    rintro v ⟨hv,hg⟩
    refine ⟨(O.norm_map v).le.trans hv, ?_⟩
    have h : ‖u‖ * (O v).ofLp (ixA hq k) = angMom q hq k (x,v) := by
      calc ‖u‖ * (O v).ofLp (ixA hq k) = ⟪O v, O u⟫ := by
            rw [he, real_inner_smul_right]
            simp [e, EuclideanSpace.inner_single_right]
        _ = ⟪v, u⟫ := O.inner_map_map v u
        _ = _ := by
          simp only [u, jvec, inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right,
            one_mul, RCLike.conj_to_real, angMom, ixA, ixB]
          ring
    rw [← h, abs_mul, abs_of_nonneg (norm_nonneg _)] at hg
    refine (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr hε)).mp ?_
    exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans
      (hg.trans_eq (by nlinarith [Real.sq_sqrt hε.le]))
  have hh := (measure_mono sub).trans_eq (O.measurePreserving.measure_preimage hS.nullMeasurableSet)
  exact hh.trans ((volume_axial_slab_le (ixA hq k) hR (by positivity : 0 ≤ 2 * Real.sqrt ε)).trans_eq
    (by congr 1; ring))

end KineticRiesz.Impl.LaneE.C4
