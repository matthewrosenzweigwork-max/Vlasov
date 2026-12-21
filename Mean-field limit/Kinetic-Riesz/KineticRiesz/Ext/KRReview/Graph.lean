module
public import KineticRiesz.Ext.KRReview.Unique
public import KineticRiesz.Ext.KRReview.FlowMap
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


local notation "I" => (Set.Icc (-h) h)

@[expose] def markers (s lam : ℝ) (Q : Ω) (k : J) : Phase d :=
  let q := Q (grpOf k)
  q.1 + pm (finProdFinEquiv.symm k).1 • pairCentral s lam (2*n) q.2.1 0

theorem markers_eq {Q : Ω} {W : Fin n → ℝ → Config d 2}
    (F : Admissible s lam h B R c ℓ U V Q W) (k : J) :
    markers s lam Q k = reference h Q W (shift h Q (grpOf k)) k := by
  obtain ⟨⟨a,i⟩,rfl⟩ := finProdFinEquiv.surjective k
  have hpair := F.hw i
  apply Prod.ext
  · simp only [markers,grpOf_apply,Equiv.symm_apply_apply,ref_fst,sub_self,zero_smul,
      add_zero,Prod.fst_add,Prod.smul_fst,← hpair.h0,(hpair.hasym 0 a).1]
  · simp only [markers,grpOf_apply,Equiv.symm_apply_apply,ref_snd,sub_self,Prod.snd_add,
      Prod.smul_snd,← hpair.h0,(hpair.hasym 0 a).2]

theorem markers_meas {D : ℝ} (hlip : PairLip δ s lam D (2*n))
    (hm : MeasurableSet (core δ j)) :
    ∃ f : Ω → Conf, Measurable f ∧ ∀ Q : Ω, (∀ i, Q i ∈ core δ j) → f Q = markers s lam Q := by
  classical
  let g (q : Param d) := pairCentral s lam (2*n) q.2.1 0
  have hc : ContinuousOn g (core δ j) := by
    have ht : LipschitzOnWith (Real.toNNReal ((stepH (1/s) (2*n) + 1) * |D|))
        (fun q => pairCentral s lam (2*n) q 0) (pairCut δ j) := by
      refine LipschitzOnWith.of_dist_le_mul (fun q hq p hp => ?_)
      have he : 0 ≤ stepH (1/s) (2*n) := by unfold stepH; positivity
      obtain ⟨u,v⟩ := hlip j _ hq _ hp
      rw [Prod.dist_eq, max_le_iff, Real.coe_toNNReal _ (by positivity)]
      constructor
      · rw [dist_eq_norm]
        apply u.trans
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ dist_nonneg
        exact mul_le_mul_of_nonneg_left (le_abs_self D) he |>.trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))
      · rw [dist_eq_norm]
        apply v.trans
        exact mul_le_mul_of_nonneg_right ((le_abs_self D).trans
          (le_mul_of_one_le_left (abs_nonneg _) (by linarith))) dist_nonneg
    exact ht.continuousOn.comp continuous_snd.fst.continuousOn (fun q hq => hq.2.1)
  let G := Set.indicator (core δ j) g
  have hg : Measurable G := hc.measurable_piecewise continuousOn_const hm
  let f (Q : Ω) (k : J) := (Q (grpOf k)).1 + pm (finProdFinEquiv.symm k).1 • G (Q (grpOf k))
  refine ⟨f,?_,fun Q hQ => ?_⟩
  · unfold f; fun_prop
  · funext k
    simp only [f,G,Set.indicator_of_mem (hQ _),g,markers]

theorem measurable_graph (hh : 0 < h) (f : Ω → Conf) (hf : Measurable f)
    (φ : Conf → C(I,Conf)) (hφ : Measurable φ) :
    MeasurableSet {p : Ω × Conf | NoCollision p.2 ∧
      (∀ t : I, Tube h B R c ℓ (shift h p.1) t (φ p.2 t)) ∧
      ∀ k, φ p.2 (projIcc _ _ (neg_le_self hh.le) (shift h p.1 (grpOf k))) k = f p.1 k} := by
  simp only [Set.ofPred_and]
  apply MeasurableSet.inter ((isOpen_noCollision d (2*n)).measurableSet.preimage measurable_snd)
  have hm : Measurable (fun p : Ω × Conf => shift h p.1) := by unfold shift; fun_prop
  refine MeasurableSet.inter ?_ ?_
  · exact (all_tube_closed (d:=d) (n:=n) (B:=B) (R:=R) (h:=h) (c:=c) (ℓ:=ℓ)).measurableSet.preimage
      (hm.prodMk (hφ.comp measurable_snd))
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  apply measurableSet_eq_fun _ ((measurable_pi_apply k).comp (hf.comp measurable_fst))
  have he : Continuous (fun p : C(I,Conf) × I => p.1 p.2 k) := by fun_prop
  exact he.measurable.comp ((hφ.comp measurable_snd).prodMk
    ((show Continuous (projIcc _ _ (neg_le_self hh.le)) from continuous_projIcc).measurable.comp ((measurable_pi_apply (grpOf k)).comp hm)))

#print axioms measurable_graph
end KineticRiesz.Pro.Round
