module
public import KineticRiesz.Ext.KRRec.Setup
public import KineticRiesz.Ext.KRReview.Energy
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Recovery
variable {d N : ℕ}

open KineticRiesz.Impl.LaneG.Perturb KineticRiesz.LaneG
variable {s h ℓ c S δ lam : ℝ} {n : ℕ}

open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.Round
open InformationTheory ProbabilityTheory Real
variable {a b η R r : ℝ} {D : FailData d}
variable {B K F L U V : ℝ} {Q : Fin n → Param d} {W : Fin n → ℝ → Config d 2}
    {x : ℝ → Config d (2*n)}
    {X : (Fin n → Param d) → Config d (2*n)}
    {j : ℕ}


lemma close_motion (H : Traj.Params d n s lam h B R η r K ℓ F L)
    (hq : Traj.Admissible s lam h B R r ℓ U V Q W)
    (hx : Traj.Motion s lam h B R r K ℓ F (Traj.shift h Q) (Traj.reference h Q W) x)
    (hres : h * Traj.res s lam r U F K h ℓ ≤ B) {t : ℝ} (ht : |t| = h) :
    EndpointClose h t (r/2) B R Q (x t) := by
  have ht' := abs_le.mp ht.le
  have htube := hx.htube t ht'
  refine ⟨?_,fun i l a b hil => compat_separation hq.hV H.hB (hq.hs i l hil) a b
    (hq.hv i a) (hq.hv l b) ht',?_,?_⟩
  · intro i a b hab
    have hne : finProdFinEquiv (a,i) ≠ finProdFinEquiv (b,i) := by simpa using hab
    have hsep := htube.hsep _ _ hne (by rw [grpOf_apply,grpOf_apply])
    rw [grpOf_apply] at hsep
    have hu := Traj.valid_shift H hq i
    have hh : h/2 ≤ ℓ + |t - Traj.shift h Q i| := by
      have hv := abs_norm_sub_norm_le t (Traj.shift h Q i)
      simp only [Real.norm_eq_abs,ht] at hv
      linarith [le_abs_self (h - |Traj.shift h Q i|),H.hl,H.hh]
    exact (by ring : r/2*h = r*(h/2)).le.trans ((mul_le_mul_of_nonneg_left hh H.hc.le).trans hsep)
  · intro i l a b _
    have h1 := (Traj.abs_pos H hq hx a i ht').trans hres
    have h2 := (Traj.abs_pos H hq hx b l ht').trans hres
    let y := broken h (Q i) a t
    let z := broken h (Q l) b t
    let yi := (x t (finProdFinEquiv (a,i))).1
    let zl := (x t (finProdFinEquiv (b,l))).1
    linarith [norm_sub_le_norm_sub_add_norm_sub y yi z, norm_sub_le_norm_sub_add_norm_sub yi zl z,
      norm_sub_rev y yi]
  · intro i l
    exact (norm_sub_le _ _).trans (by linarith [htube.hb i,htube.hb l])

lemma close_reflect {t : ℝ} {Z : Config d (2*n)} (he : EndpointClose h t r B R Q Z) :
    EndpointClose h t r B R Q (phaseMap (srcS d) Z) := by
  refine ⟨?_,he.sep,?_,?_⟩
  · simpa only [phaseMap, ← map_sub, LinearIsometryEquiv.norm_map] using he.within
  · simpa only [phaseMap, ← map_sub, LinearIsometryEquiv.norm_map] using he.cross
  · simpa only [phaseMap, ← map_sub, LinearIsometryEquiv.norm_map] using he.diam

lemma eventual_cost (H : Powers d s a b c η) (lam R r U K : ℝ) :
    ∀ᶠ n : ℕ in atTop, stepH a (2*n) * resScale d s lam a c η R r U K (2*n) ≤ sepB c (2*n) := by
  have hh := H.hhA lam R
  have ht := (((H.hhErr lam R).sub hh).const_mul (Traj.coeff s lam r * U)).add
    (hh.const_mul (8 * Real.exp (K/2)))
  rw [sub_zero,mul_zero,mul_zero,zero_add] at ht
  have ht' : Tendsto (fun N => stepH a N * resScale d s lam a c η R r U K N / sepB c N)
      atTop (𝓝 0) := by
    refine ht.congr' (Eventually.of_forall fun N => ?_)
    unfold resScale Traj.res Traj.amp Traj.loss err
    ring
  filter_upwards [eventually_gt_atTop 0,(ht'.comp double_inf).eventually (ge_mem_nhds zero_lt_one)]
    with n hn he
  exact (div_le_one (show 0 < sepB c (2*n) by unfold sepB; positivity)).mp he

end KineticRiesz.Pro.Round.Recovery
