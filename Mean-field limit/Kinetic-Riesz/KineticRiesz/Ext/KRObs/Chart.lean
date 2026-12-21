module
public import KineticRiesz.Ext.KRObs.Scale
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal
namespace KRObs
open KineticRiesz KineticRiesz.LaneH
variable {d : ℕ}

def effects (V : Bool) (I : Finset (Fin d)) (z : Faces d × Duo d) : Active d × Duo d :=
  (delta V I z, broken 1 ((0,z.1)+delta V I z) - broken 1 (0,z.1))

theorem effects_reg (V : Bool) (I : Finset (Fin d)) {p : Faces d} (hp : axial p) :
    ContDiffAt ℝ 2 (effects V I) (p,0) := by
  have hb : ContDiff ℝ 2 (broken (d := d) 1) := by unfold broken; fun_prop
  have hD := delta_reg V I hp
  have ht : ContDiffAt ℝ 2 (fun z : Faces d × Duo d => ((0:Pos d),z.1)) (p,0) := by fun_prop
  exact hD.prodMk ((hb.contDiffAt.comp _ (ht.add hD)).sub (hb.contDiffAt.comp _ ht))

theorem scaled_displacement (V : Bool) (I : Finset (Fin d)) (p : Active d) (e : Duo d) :
    broken 1 (recover V I (broken 1 p + e)) - broken 1 p = (effects V I (p.2,e)).2 := by
  rw [recover_delta]
  unfold effects
  generalize delta V I (p.2,e) = D
  rcases D with ⟨C,q⟩
  rcases p with ⟨a,b⟩
  simp only [broken,Prod.mk_add_mk,Prod.mk_sub_mk,add_assoc,zero_add,add_sub_add_left_eq_sub]

def pole (z : Duo d) : Prop := lastCoord z.1.2 - lastCoord z.2.2 ≠ 0 ∧ tau z ≠ 0

theorem near_poles {p : Faces d} (hp : axial p) (hz : signOK (broken 1 (0,p))) :
    {z : Faces d × Duo d | pole (broken 1 (0,z.1) + z.2) ∧ signOK (broken 1 (0,z.1) + z.2)}
      ∈ 𝓝 (p,0) := by
  let g := fun z : Faces d × Duo d => broken 1 (0,z.1) + z.2
  have hg : Continuous g := by unfold g; fun_prop
  have hp' : pole (g (p,0)) := by simpa [g,pole] using separation (p := (0,p)) hp
  have hz' : signOK (g (p,0)) := by simpa [g] using hz
  have ha : ContinuousAt (fun z => lastCoord (g z).1.2) (p,0) :=
    (contDiff_last (f := fun z => (g z).1.2) (by unfold g broken; fun_prop)).continuousAt
  have hb : ContinuousAt (fun z => lastCoord (g z).2.2) (p,0) :=
    (contDiff_last (f := fun z => (g z).2.2) (by unfold g broken; fun_prop)).continuousAt
  have ht := (contDiff_tau hp'.1).continuousAt.comp (x := (p,0)) hg.continuousAt
  exact (((ha.sub hb).eventually_ne hp'.1).and (ht.eventually_ne hp'.2)).and
    ((ha.eventually (lt_mem_nhds hz'.1)).and (hb.eventually (gt_mem_nhds hz'.2)))

theorem chart (V : Bool) (I : Finset (Fin d)) {K : Set (Faces d)} (hK : IsCompact K)
    (hax : ∀ p ∈ K, axial p ∧ signOK (broken 1 (0,p))) :
    ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧
      (∀ p : Active d, p.2 ∈ K → ∀ e : Duo d, ‖e‖ ≤ r →
        ‖delta V I (p.2,e)‖ ≤ L * ‖e‖ ∧
        dist (broken 1 (recover V I (broken 1 p + e))) (broken 1 p) ≤ L * ‖e‖ ∧
        agree V I (broken 1 p + e) (broken 1 (recover V I (broken 1 p + e))) ∧
        signOK (broken 1 p + e)) ∧
      ∀ p ∈ K, ∀ q ∈ K, ∀ e f : Duo d, ‖e‖ ≤ r → ‖f‖ ≤ r →
        dist (delta V I (p,e)) (delta V I (q,f)) ≤ L * (dist e f + dist p q * ‖e‖) := by
  obtain ⟨t,L,ht,hL,hsize,hlip⟩ := variation (f := effects V I) hK
    (fun p hp => effects_reg V I (hax p hp).1)
    (fun p hp => by simp [effects,delta_zero V I (hax p hp).1])
  obtain ⟨s,hs,H⟩ := uniform_tube hK (fun p hp => near_poles (hax p hp).1 (hax p hp).2)
  refine ⟨min s t,L,lt_min hs ht,hL,?_,?_⟩
  · intro p hp e he
    have h := hsize _ hp e (le_min_iff.mp he).2
    rw [dist_eq_norm,scaled_displacement]
    have ha := H (a := (p.2,e)) ⟨hp,by simpa using (le_min_iff.mp he).1⟩
    have h' : pole (broken 1 p + e) ∧ signOK (broken 1 p + e) := by
      have h1 := ha.1.1
      have h2 := ha.1.2
      rw [show broken 1 p + e = addX p.1 (broken 1 (0,p.2) + e) by
        rcases e with ⟨⟨_,_⟩,⟨_,_⟩⟩; simp [broken,addX,Prod.mk_add_mk,add_assoc]]
      exact ⟨⟨h1, by rw [tau_addX]; exact h2⟩,ha.2⟩
    exact ⟨(norm_fst_le _).trans h,(norm_snd_le _).trans h,agree_recover _ _ h'.1.1 h'.1.2,h'.2⟩
  intro p hp q hq e f he hf
  have h := hlip p hp q hq e f (le_min_iff.mp he).2 (le_min_iff.mp hf).2
  rw [Prod.dist_eq] at h
  exact (max_le_iff.mp h).1
end KRObs
