module
public import KineticRiesz.Ext.KRObs.Kick
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal
namespace KRObs
open KineticRiesz KineticRiesz.LaneH
variable {d : ℕ}


abbrev Inp (d : ℕ) := Active d × Noise d
abbrev Out (d : ℕ) := Duo d × ℝ

theorem smooth_decode (V : Bool) (I : Finset (Fin d)) (q : Out d)
    (hp : pole q.1) : ContDiffAt ℝ 1 (decode V I) q := by
  have h1 : ContDiffAt ℝ 1 (fun y : Out d => recover V I y.1) q :=
    ((contDiff_recover V I hp.1 hp.2).of_le (by norm_num)).comp q contDiffAt_fst
  have h2 : ContDiffAt ℝ 1 (fun y : Out d => y.1 - broken 1 (recover V I y.1)) q := by
    have hb : ContDiff ℝ 1 (broken (d := d) 1) := by unfold broken; fun_prop
    exact contDiffAt_fst.sub (hb.contDiffAt.comp q h1)
  apply ContDiffAt.prodMk h1
  let f := fun y : Out d => y.1 - broken 1 (recover V I y.1)
  have hs (a : Out d → Phase d) (ha : ContDiffAt ℝ 1 a q) (j : Fin d) :
      ContDiffAt ℝ 1 (fun y => select V (a y) j) q := by
    cases V
    · exact (contDiffAt_piLp _).mp ha.fst j
    exact (contDiffAt_piLp _).mp ha.snd j
  change ContDiffAt ℝ 1 (fun y : Out d => readNoise V (f y) y.2) q
  rw [contDiffAt_pi]
  intro j
  by_cases hj : j.val = d-1
  · simp only [readNoise,hj,↓reduceIte]
    exact contDiffAt_snd
  simp only [readNoise,hj,↓reduceIte]
  exact (hs _ h2.fst j).add (hs _ h2.snd j)

def center (q : Out d) : Out d := (addX (-q.1.1.1) q.1,q.2)
def origin (q : Out d) : Inp d := ((q.1.1.1,0),0)
def joint (V : Bool) (I : Finset (Fin d)) (j : Fin d) (x : Inp d) : Out d :=
  (broken 1 x.1 + kick V I x.2,x.2 j)

@[fun_prop] theorem cont_center : Continuous (center (d := d)) := by
  unfold center addX; fun_prop

theorem joint_center (V : Bool) (I : Finset (Fin d)) (j : Fin d) (p : Active d) (r : Noise d) :
    center (joint V I j (p,r)) = center (joint V I j ((0,p.2),r)) := by
  simp only [center,addX,joint,broken,Prod.fst_add,Prod.snd_add,zero_add,Prod.mk.injEq,
    and_true,true_and]
  constructor <;> abel

theorem centered_decode (V : Bool) (I : Finset (Fin d)) (q : Out d) :
    decode V I q = origin q + decode V I (center q) := by
  have e (z : Duo d) (C : Pos d) (p : Active d) :
      addX C z - broken 1 ((C,0) + p) = z - broken 1 p := by
    rcases z with ⟨⟨_,_⟩,⟨_,_⟩⟩
    rcases p with ⟨_,_⟩
    simp only [broken,addX,Prod.mk_add_mk,Prod.mk_sub_mk,zero_add,
      add_assoc,add_sub_add_left_eq_sub]
  simp only [center,origin,decode,recover_addX,e,Prod.mk_add_mk,zero_add,Prod.mk.injEq,and_true]
  rw [←add_assoc,Prod.mk_add_mk]
  simp

theorem dist_origin (q p : Out d) : dist (origin q) (origin p) ≤ dist q p := by
  simp only [origin,Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
  exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)

theorem dist_center (q p : Out d) : dist (center q) (center p) ≤ 2 * dist q p := by
  have ho := dist_origin q p
  simp only [origin,Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at ho
  let a : Out d → Out d := fun x => (((x.1.1.1,0),(x.1.1.1,0)),0)
  have hx (x : Out d) : center x = x - a x := by
    rcases x with ⟨⟨⟨_,_⟩,⟨_,_⟩⟩,_⟩
    simp [center,a,addX,Prod.mk_sub_mk,sub_eq_add_neg,add_comm]
  have ha : dist (a q) (a p) ≤ dist q p := by
    simp only [a, Prod.dist_eq,dist_self,max_eq_left dist_nonneg,max_self]
    exact ho
  rw [hx,hx,two_mul]
  exact (dist_sub_sub_le _ _ _ _).trans (add_le_add le_rfl ha)

end KRObs
