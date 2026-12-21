module
public import KineticRiesz.Impl.LaneE.CriterionFlow
public import KineticRiesz.Impl.LaneE.CriterionChain
public import KineticRiesz.Impl.LaneA.LemEstPicClass

/-! Bounded Lipschitz accelerations on configuration space.
The flattening and Liouville argument follow Lane E's CriterionFlow.
Volterra iteration only needs a Lipschitz bound on the acceleration. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.Impl KineticRiesz.Impl.LaneE.Criterion
open KineticRiesz.Impl.LaneA.LemEstPicClass
variable {d n : ℕ}

def repField (A : (Fin n → Pos d) → Fin n → Pos d) (z : Config d n) (i : Fin n) : Phase d :=
  ((z i).2, A (fun j => (z j).1) i)

theorem repField_lip {A : (Fin n → Pos d) → Fin n → Pos d} {L : ℝ≥0}
    (hA : LipschitzWith L A) : LipschitzWith (max 1 L) (repField A) := by
  refine LipschitzWith.of_dist_le_mul fun Z Z' => ?_
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · calc dist (Z i).2 (Z' i).2 ≤ dist (Z i) (Z' i) := by
          rw [Prod.dist_eq]; exact le_max_right _ _
      _ ≤ dist Z Z' := dist_le_pi_dist _ _ _
      _ ≤ (max 1 L : ℝ≥0) * dist Z Z' := by
          refine le_mul_of_one_le_left dist_nonneg ?_
          exact_mod_cast le_max_left 1 L
  · have hP : dist (fun j => (Z j).1) (fun j => (Z' j).1) ≤ dist Z Z' :=
      (dist_pi_le_iff dist_nonneg).2 fun j =>
        (by rw [Prod.dist_eq]; exact le_max_left _ _ : dist (Z j).1 (Z' j).1 ≤ dist (Z j) (Z' j)).trans
          (dist_le_pi_dist _ _ _)
    calc dist (A (fun j => (Z j).1) i) (A (fun j => (Z' j).1) i)
        ≤ dist (A (fun j => (Z j).1)) (A (fun j => (Z' j).1)) :=
          dist_le_pi_dist _ _ _
      _ ≤ L * dist (fun j => (Z j).1) (fun j => (Z' j).1) := hA.dist_le_mul _ _
      _ ≤ (max 1 L : ℝ≥0) * dist Z Z' := by
          gcongr
          exact_mod_cast le_max_right 1 L


theorem volterra_mp {G : Pos d → Pos d} {B L : ℝ≥0} {T : ℝ}
    (hT : 0 ≤ T) (hG : LipschitzWith L G) (hb : ∀ x, ‖G x‖ ≤ B) :
    ∃ Y : ℝ → Phase d → Phase d, (∀ z, Y 0 z = z) ∧
      (∀ z, ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun u => Y u z)
        ((Y t z).2,G (Y t z).1) (Icc 0 T) t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, MeasurePreserving (Y t) volume volume) := by
  let H := fun (_ : ℝ) (z : Phase d) => (z.2, G z.1)
  have hc : Continuous (fun p : ℝ × Phase d => H p.1 p.2) :=
    continuous_snd.snd.prodMk (hG.continuous.comp continuous_snd.fst)
  have hl (t : ℝ) (z w : Phase d) : ‖H t z - H t w‖ ≤ max 1 (L:ℝ) * ‖z - w‖ := by
    simp only [H,Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
    refine max_le ((le_max_right _ _).trans (le_mul_of_one_le_left (by positivity)
      (le_max_left _ _))) ?_
    have h := hG.dist_le_mul z.1 w.1
    rw [dist_eq_norm,dist_eq_norm] at h
    exact h.trans (mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _) (by positivity))
  choose y _ hy he using fun z : Phase d => Holtsmark.exists_volterra_solution
    (G := H) (a := fun _ => z) (by positivity : 0 ≤ max 1 (L:ℝ)) hT continuous_const hc hl
  have hi (z) : ContinuousOn (fun t => H t (y z t)) (Icc 0 T) :=
    hc.comp_continuousOn (continuousOn_id.prodMk (hy z))
  refine ⟨fun t z => y z t,fun z => ?_,fun z t ht => ?_,fun t ht => ?_⟩
  · simpa using he z 0 ⟨le_rfl,hT⟩
  · exact ((hasDerivWithinAt_integral_Icc hT (hi z) ht).const_add z).congr
      (fun u hu => he z u hu) (he z t ht)
  · exact (IntFlow.intFlow_measurePreserving (F := fun _ => G) (Φ := fun t z => y z t)
      (fun _ _ => hG) (fun _ _ => hb) (fun _ => aestronglyMeasurable_const)
      (fun z u hu => ((hi z).mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1)
      he t ht).2.2

theorem rep_flow {A : (Fin n → Pos d) → Fin n → Pos d} {L : ℝ≥0} {B T : ℝ}
    (hT : 0 ≤ T) (hA : LipschitzWith L A) (hb : ∀ x, ‖A x‖ ≤ B) :
    ∃ Y : ℝ → Config d n → Config d n, (∀ z, Y 0 z = z) ∧
      Continuous (fun p : ℝ × Config d n => Y p.1 p.2) ∧
      (∀ z, ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun u => Y u z)
        (repField A (Y t z)) (Icc 0 T) t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, MeasurePreserving (Y t) volume volume) := by
  let G := fun x : Pos (n*d) => flat (A (unflat x))
  have hG := ((flatCLM (d := d) (N := n)).lipschitzWith.comp hA).comp
    (unflatCLM (d := d) (N := n)).lipschitzWith
  have hB (x) : ‖G x‖ ≤ Real.toNNReal (‖flatCLM (d := d) (N := n)‖ * B) :=
    ((flatCLM (d := d) (N := n)).le_opNorm (A (unflat x))).trans
      ((mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)).trans (Real.le_coe_toNNReal _))
  obtain ⟨W,hW,hd,hm⟩ := volterra_mp (G := G) hT hG hB
  let X := fun t z => cfgUnflat (W t (cfgFlat z))
  have hX (z) : X 0 z = z := by simp only [X,hW,cfgUnflat_cfgFlat]
  have hdX (z) (t) (ht : t ∈ Icc (0:ℝ) T) :
      HasDerivWithinAt (fun u => X u z) (repField A (X t z)) (Icc 0 T) t := by
    have H := cfgUnflatCLM.hasFDerivAt.comp_hasDerivWithinAt t (hd (cfgFlat z) t ht)
    have he (p : Phase (n*d)) : cfgUnflat (p.2,G p.1) = repField A (cfgUnflat p) := by
      funext i
      simp only [cfgUnflat,G,unflat_flat,repField]
    rw [← he]
    exact H
  have hc := continuousOn_flow_prod (Y := X) (repField_lip hA)
    (fun z t ht => (hdX z t ht).continuousWithinAt) hdX hX
  refine ⟨fun t => X (clampT T t),fun z => ?_,?_,fun z t ht => ?_,fun t ht => ?_⟩
  · simp only
    rw [clampT_of_mem (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩),hX]
  · exact hc.comp_continuous (((continuous_clampT T).comp continuous_fst).prodMk
      continuous_snd) (fun p => ⟨clampT_mem hT _,mem_univ _⟩)
  · simp only
    rw [clampT_of_mem ht]
    exact (hdX z t ht).congr (fun u hu => by simp only [clampT_of_mem hu]) (by simp only [clampT_of_mem ht])
  · simp only
    rw [clampT_of_mem ht]
    exact measurePreserving_cfgUnflat.comp ((hm t ht).comp measurePreserving_cfgFlat)

#print axioms rep_flow
end KineticRiesz.Pro.Class
