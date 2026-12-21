module
public import KineticRiesz.Ext.KRRec.Entropy
public import KineticRiesz.Ext.KRFinal.Prescribed
public import KineticRiesz.Ext.KRLaw.Numeric
public import KineticRiesz.Ext.KRTraj.Exist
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

@[expose] def Feasible (s lam h B R r ℓ : ℝ)
    (X : (Fin n → Param d) → Config d (2*n)) (w : Fin n → Param d) : Prop :=
  (∀ i, |offset h w i| ≤ h / 3) ∧
  ∃ x : ℝ → Config d (2*n), IsCFSolutionIcc (odeField s lam) (-h) h (X w) x ∧
    (∀ t ∈ Icc (-h) h, Traj.Tube h B R r ℓ (offset h w) t (x t)) ∧
    frozen (offset h w) x = prescribed s lam (basePart ∘ w)

@[expose] def rows (d : ℕ) (s η B R : ℝ) :=
  2 * packK d (s+η) R * B ^ (-((d:ℝ) + (2-η)))

lemma feasible_good {B : ℝ} (H : Powers d s a b c η) (hh : 0 < h)
    (hB : 0 < B) (hR : B ≤ R)
    {X : (Fin n → Param d) → Config d (2*n)} {w : Fin n → Param d}
    (hw : Feasible s lam h B R r ℓ X w) :
    Good s lam ℓ h r (rows d s η B R) (prescribed s lam) X w := by
  obtain ⟨hτ, x, hx, ht, he⟩ := hw
  refine ⟨x, hx, ⟨fun i => by linarith [hτ i], ?_, hx.2.2⟩, he⟩
  intro t ht'
  have hu := ht t ht'
  refine ⟨hx.2.1 t ht', ?_, fun j k hne heq => hu.hsep j k hne.symm heq⟩
  intro j
  have hp := pack_row (add_pos H.hs H.heta) H.hdim hB hR
    (show 0 ≤ 2 - η by linarith [H.heta1]) (x t) j hu.hb hu.hext
  rw [show s + η + (2 - η) = s + 2 by ring] at hp
  exact hp

theorem eventual_system (H : Powers d s a b c η) (hlam : 0 < lam) (hr : 0 < r) (hR : 0 < R) :
    ∀ᶠ n : ℕ in atTop,
      sepB c (2*n) ≤ R ∧
      System s lam (stepH (1/s) (2*n)) (stepH a (2*n)) r (rows d s η (sepB c (2*n)) R) n
        (steps s lam r (2*n)) := by
  have t : Tendsto (fun n : ℕ => log (2*n:ℕ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp double_inf)
  have e := ((H.hhL lam R).const_mul 12).comp double_inf
  rw [mul_zero] at e
  filter_upwards [eventually_gt_atTop 0, t.eventually_gt_atTop 1,t.eventually_ge_atTop (log 5),
    e.eventually (ge_mem_nhds zero_lt_one),
    ((tendsto_nat_rpow_neg (neg_neg_of_pos H.cp)).comp double_inf).eventually (ge_mem_nhds hR)]
    with n hn ht h5 he hB
  have hN : 0 < 2*n := by omega
  have hN' : 1 ≤ ((2*n:ℕ):ℝ) := by exact_mod_cast hN
  have hs := H.hs
  have he' : 12 * (stepH a (2*n)^2 * grad d s η lam R c (2*n)) ≤ 1 := he
  rw [grad_eq _ _ hN] at he'
  have hd := sub_pos.mpr H.hdim
  refine ⟨hB, sys_of_bounds H.hs hlam hr ?_ (by unfold stepH; positivity) ?_
    (by unfold stepH; positivity) ?_ rfl hN ht h5 ?_⟩
  · unfold rows packK sepB
    positivity
  · exact Real.rpow_le_one_of_one_le_of_nonpos hN' (neg_nonpos.mpr H.ha.le)
  · exact Real.rpow_le_rpow_of_exponent_le hN' (neg_le_neg (H.hac.trans H.hc).le)
  · unfold external rows
    linarith

end KineticRiesz.Pro.Round.Recovery
