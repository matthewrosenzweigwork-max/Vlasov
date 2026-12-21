module
public import KineticRiesz.Ext.KRReview.Graph

/-! A measurable central choice from the exact staggered initial conditions.
The graph is Borel, and its first projection is one-to-one by tube_unique.
Apply the Lusin-Souslin theorem to the projection. -/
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

theorem bsel {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace α]
    [StandardBorelSpace β] [Zero β] (S : Set α) (hm : MeasurableSet S)
    (G : Set (α × β)) (hg : MeasurableSet G) (P : α → β → Prop)
    (he : ∀ q ∈ S, ∃ x, P q x ∧ (q,x) ∈ G)
    (hu : ∀ q ∈ S, ∀ x y, (q,x) ∈ G → (q,y) ∈ G → x = y) :
    ∃ X : α → β, Measurable X ∧ ∀ q ∈ S, P q (X q) := by
  classical
  choose F hF using fun q : S => he q.1 q.2
  let X := fun q => if hq : q ∈ S then F ⟨q,hq⟩ else 0
  refine ⟨X,?_,fun q hq => by rw [show X q = F ⟨q,hq⟩ from dite_eq_left hq]; exact (hF ⟨q,hq⟩).1⟩
  intro B hB
  let T := (S ×ˢ B) ∩ G
  have ht : MeasurableSet T := (hm.prod hB).inter hg
  have hi : InjOn Prod.fst T := by
    rintro ⟨q,x⟩ hx ⟨q',y⟩ hy h
    change q = q' at h
    subst q'
    exact Prod.ext rfl (hu q hx.1.1 x y hx.2 hy.2)
  have him := ht.image_of_measurable_injOn measurable_fst hi
  have heq : X ⁻¹' B = Prod.fst '' T ∪ Sᶜ ∩ (fun _ : α => (0:β)) ⁻¹' B := by
    ext q
    constructor
    · intro hq
      by_cases hs : q ∈ S
      · left
        exact ⟨(q,X q),⟨⟨hs,hq⟩,by rw [show X q = F ⟨q,hs⟩ from dite_eq_left hs]; exact (hF ⟨q,hs⟩).2⟩,rfl⟩
      · exact Or.inr ⟨hs,by simpa [X,hs] using hq⟩
    · rintro (⟨⟨q,x⟩,hx,rfl⟩|⟨hq,h⟩)
      · have hs : q ∈ S := hx.1.1
        rw [Set.mem_preimage, show X q = F ⟨q,hs⟩ from dite_eq_left hs,
          hu q hs (F ⟨q,hs⟩) x (hF ⟨q,hs⟩).2 hx.2]
        exact hx.1.2
      · rw [Set.mem_preimage, show X q = 0 from dite_eq_right hq]
        exact h
  rw [heq]
  exact him.union (hm.compl.inter (measurable_const hB))

theorem select_motion {C : ℝ} (H : Params d n s lam h B R η c K ℓ A L)
    (_hsd : s < d)
    (hj : ∀ Q : Ω, admitR h B V (core δ j) Q → ∃ W, Admissible s lam h B R c ℓ U V Q W)
    (hm : MeasurableSet (core δ j)) (hlip : PairLip δ s lam C (2*n)) :
    ∃ X : Ω → Conf, Measurable X ∧ ∀ Q : Ω, admitR h B V (core δ j) Q →
      ∃ W x, Admissible s lam h B R c ℓ U V Q W ∧
        Motion s lam h B R c K ℓ A (shift h Q) (reference h Q W) x ∧ X Q = x 0 := by
  obtain ⟨φ,hφ,hsol⟩ := motion_map H
  obtain ⟨f,hf,he⟩ := markers_meas hlip hm
  let G := {p : Ω × Conf | NoCollision p.2 ∧
      (∀ t : I, Tube h B R c ℓ (shift h p.1) t (φ p.2 t)) ∧
      ∀ k, φ p.2 (projIcc _ _ (neg_le_self H.hh.le) (shift h p.1 (grpOf k))) k = f p.1 k}
  let S := {Q : Ω | admitR h B V (core δ j) Q}
  let P := fun Q : Ω => fun X : Conf => ∃ W x, Admissible s lam h B R c ℓ U V Q W ∧
    Motion s lam h B R c K ℓ A (shift h Q) (reference h Q W) x ∧ X = x 0
  have hg : MeasurableSet G := measurable_graph H.hh f hf φ hφ
  have hs : MeasurableSet S := admit_meas _ _ _ hm
  have hσ (Q : Ω) (hQ : Q ∈ S) (k : J) : shift h Q (grpOf k) ∈ Icc (-h) h := by
    obtain ⟨W,hW⟩ := hj Q hQ
    exact abs_le.mp ((valid_shift H hW _).trans (by linarith [H.hh]))
  haveI : StandardBorelSpace (Pos d) := inferInstance
  haveI : StandardBorelSpace (Pos d × Pos d) := inferInstance
  haveI : StandardBorelSpace (Pos d × ℝ) := inferInstance
  haveI : StandardBorelSpace (Pos d × Pos d × ℝ) := inferInstance
  haveI : StandardBorelSpace (ℝ × Pos d × Pos d × ℝ) := inferInstance
  haveI : StandardBorelSpace ((ℝ × Pos d × Pos d × ℝ) × ℝ) := inferInstance
  haveI : StandardBorelSpace (Param d) := by unfold Param; infer_instance
  haveI : StandardBorelSpace Ω := inferInstance
  refine bsel S hs G hg P ?_ ?_
  · intro Q hQ
    obtain ⟨W,hW⟩ := hj Q hQ
    obtain ⟨x,hx⟩ := uncut H hW
    have hb : NoCollision (x 0) := hx.hsol.2.1 0 ⟨neg_nonpos.mpr H.hh.le,H.hh.le⟩
    obtain ⟨y,hy0,hy,heq⟩ := hsol _ hb
    have he' (t : I) : φ (x 0) t = x t := (heq t).trans
      ((exactFlowAt_eq H.hs.le H.hh.le hy0 hy t.2).symm.trans (flow_eq H hx.hsol t.2))
    refine ⟨x 0,⟨W,x,hW,hx,rfl⟩,hb,?_,?_⟩
    · change ∀ t : I, Tube h B R c ℓ (shift h Q) t (φ (x 0) t)
      exact fun t => (he' t).symm ▸ hx.htube t t.2
    · change ∀ k, φ (x 0) (projIcc _ _ (neg_le_self H.hh.le) (shift h Q (grpOf k))) k = f Q k
      intro k
      rw [he', projIcc_of_mem _ (hσ Q hQ k), he Q hQ.1, markers_eq hW]
      exact hx.hstart k
  · intro Q hQ X Y hX hY
    obtain ⟨W,hW⟩ := hj Q hQ
    have haux (Z : Conf) (hZ : (Q,Z) ∈ G) :
        ∃ z : ℝ → Conf, z 0 = Z ∧
          (∀ t ∈ Icc (-h) h, Tube h B R c ℓ (shift h Q) t (z t)) ∧
          (∀ t ∈ Icc (-h) h, HasDerivAt z (odeField s lam (z t)) t) ∧
          (∀ k, z (shift h Q (grpOf k)) k = f Q k) := by
      obtain ⟨z,h0,hz,hφz⟩ := hsol Z hZ.1
      refine ⟨z,h0,?_,fun t _ => (hz t).2,?_⟩
      · intro t ht
        have h := hZ.2.1 ⟨t,ht⟩
        exact (hφz ⟨t,ht⟩) ▸ h
      · intro k
        have hh : φ Z (projIcc _ _ (neg_le_self H.hh.le) (shift h Q (grpOf k))) k = f Q k := hZ.2.2 k
        rw [hφz, projIcc_of_mem _ (hσ Q hQ k)] at hh
        exact hh
    obtain ⟨x,hx0,hx,hxd,hxf⟩ := haux X hX
    obtain ⟨y,hy0,hy,hyd,hyf⟩ := haux Y hY
    rw [← hx0,← hy0]
    exact tube_unique H (reference_free H hW) hx hy hxd hyd (fun k => (hxf k).trans (hyf k).symm)

#print axioms select_motion
end KineticRiesz.Pro.Round
