module
public import KineticRiesz.Ext.KRReview.Admissible
public import KineticRiesz.LaneG.FailureTimeGen
public import KineticRiesz.Impl.LaneG.FailEntLower

/-! Two collision-free motions in the tube with identical staggered data agree.
Represent the acceleration difference as an element of the same weighted
space used to construct the solution. Its norm contracts by a factor 1/2. -/
set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.Round

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.Perturb Metric
open scoped ENNReal

variable {d n : ℕ}

open KineticRiesz.Impl.LaneG.FailEnt Traj
variable {s lam h B R η c K ℓ A L U V : ℝ} {τ : Fin n → ℝ}
  {g x y : ℝ → Config d (2*n)} {δ : FailData d} {j : ℕ}
local notation "J" => Fin (2*n)
local notation "Conf" => Config d (2*n)
local notation "Ω" => (Fin n → Param d)


theorem prim_eq_on {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} {f f' : ℝ → E} (hf : Continuous f')
    (ha : a ∈ Icc (-h) h) (hb : b ∈ Icc (-h) h) (h0 : f a = 0)
    (hd : ∀ t ∈ Icc (-h) h, HasDerivAt f (f' t) t) :
    prim a f' b = f b := by
  rw [prim,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hd x (uIcc_subset_Icc ha hb hx)) (hf.intervalIntegrable a b),h0,sub_zero]

theorem tube_unique (H : Params d n s lam h B R η c K ℓ A L)
    (G : Free s lam h B R c ℓ τ g)
    (hx : ∀ t ∈ Icc (-h) h, Tube h B R c ℓ τ t (x t))
    (hy : ∀ t ∈ Icc (-h) h, Tube h B R c ℓ τ t (y t))
    (hxd : ∀ t ∈ Icc (-h) h, HasDerivAt x (odeField s lam (x t)) t)
    (hyd : ∀ t ∈ Icc (-h) h, HasDerivAt y (odeField s lam (y t)) t)
    (hxy : ∀ j, x (τ (grpOf j)) j = y (τ (grpOf j)) j) : x 0 = y 0 := by
  let σ : J → ℝ := τ ∘ grpOf
  have hσ (i : J) : σ i ∈ Icc (-h) h :=
    abs_le.mp ((G.ht _).trans (by linarith [H.hh]))
  let F := fun i : J => fun t => (odeField s lam (x t) i).2 - (odeField s lam (y t) i).2
  have hcont (i : J) : ContinuousOn (F i) (Icc (-h) h) := by
    have hg (z : ℝ → Conf) (hz : ∀ t ∈ Icc (-h) h, Tube h B R c ℓ τ t (z t))
        (hz' : ∀ t ∈ Icc (-h) h, HasDerivAt z (odeField s lam (z t)) t) :
        ContinuousOn (fun t => (odeField s lam (z t) i).2) (Icc (-h) h) :=
      ((continuous_apply i).comp_continuousOn
        ((contDiffOn_odeField_top s lam (n:=1)).continuousOn.comp
        (show ContinuousOn z (Icc (-h) h) from fun t ht => (hz' t ht).continuousAt.continuousWithinAt)
        (fun t ht => cf H (hz t ht)))).snd
    exact (hg x hx hxd).sub (hg y hy hyd)
  have hp (u : ℝ) : 0 < wgt K ℓ u := zero_lt_one.trans_le (wgt_one H.hK _)
  let W : Curve h J (Pos d) := fun i =>
    ⟨fun t => (wgt K ℓ (t.val - σ i))⁻¹ • F i t,
      (((wgt_cont H.hl).comp (continuous_subtype_val.sub continuous_const)).inv₀
        (fun t => (hp _).ne')).smul (continuousOn_iff_continuous_domRestrict.mp (hcont i))⟩
  have ha (i : J) (t : ℝ) (ht : t ∈ Icc (-h) h) : Traj.acc H.hh.le K ℓ σ W i t = F i t := by
    rw [Traj.acc,projIcc_of_mem _ ht]
    exact smul_inv_smul₀ (hp _).ne' _
  have hv (i : J) (t : ℝ) (ht : t ∈ Icc (-h) h) :
      vc H.hh.le K ℓ σ W i t = (x t i).2 - (y t i).2 := by
    apply prim_eq_on (f:=fun t => (x t i).2 - (y t i).2)
      (acc_cont H.hh.le K H.hl σ W i) (hσ i) ht (by rw [show x (σ i) i = y (σ i) i from hxy i,sub_self])
    intro u hu
    rw [ha _ _ hu]
    have hu1 : HasDerivAt (fun t => (x t i).2) (odeField s lam (x u) i).2 u := (hasDerivAt_pi.mp (hxd u hu) i).snd
    have hu2 : HasDerivAt (fun t => (y t i).2) (odeField s lam (y u) i).2 u := (hasDerivAt_pi.mp (hyd u hu) i).snd
    exact hu1.sub hu2
  have hp' (i : J) (t : ℝ) (ht : t ∈ Icc (-h) h) :
      xc H.hh.le K ℓ σ W i t = (x t i).1 - (y t i).1 := by
    apply prim_eq_on (f:=fun t => (x t i).1 - (y t i).1)
      (vc_cont H.hh.le K H.hl σ W i) (hσ i) ht (by rw [show x (σ i) i = y (σ i) i from hxy i,sub_self])
    intro u hu
    rw [hv _ _ hu]
    have hu1 : HasDerivAt (fun t => (x t i).1) (odeField s lam (x u) i).1 u := (hasDerivAt_pi.mp (hxd u hu) i).fst
    have hu2 : HasDerivAt (fun t => (y t i).1) (odeField s lam (y u) i).1 u := (hasDerivAt_pi.mp (hyd u hu) i).fst
    exact hu1.sub hu2
  have hb : ‖W‖ ≤ ‖W‖/2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      ((W i).norm_le (by positivity)).mpr fun t => ?_
    change ‖(wgt K ℓ (t.val-σ i))⁻¹ • F i t‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hp _).le),inv_mul_le_iff₀ (hp _)]
    refine field_contraction H G t.2 (hx t t.2) (hy t t.2) (norm_nonneg W) (fun k => ?_) i
    rw [← hp' _ _ t.2]
    exact xc_bound H.hh.le H.hK H.hl σ W k t
  have hz : ‖W‖ = 0 := by linarith [norm_nonneg W]
  have h0 : 0 ∈ Icc (-h) h := ⟨neg_nonpos.mpr H.hh.le,H.hh.le⟩
  funext i
  have ht := xc_bound H.hh.le H.hK H.hl σ W i 0
  have hu := vc_bound H.hh.le H.hK H.hl σ W i 0
  rw [hp' i _ h0,hz,zero_mul] at ht
  rw [hv i _ h0,hz,zero_mul] at hu
  exact Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ht (norm_nonneg _))))
    (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hu (norm_nonneg _))))

#print axioms tube_unique
end KineticRiesz.Pro.Round
