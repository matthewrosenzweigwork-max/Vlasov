module
public import KineticRiesz.Ext.KRFinal.Population
public import KineticRiesz.Ext.KRReview.Packaged
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Round
open MeasureTheory Set Metric Filter Topology KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal
variable {d : ℕ}
open KineticRiesz.LaneH
open KRCycles KineticRiesz.Impl.LaneG.Round
variable {n : ℕ}

variable {δ : FailData d} {s a b c u V R lam : ℝ} {j : ℕ}
open Recovery
variable {η W r K U : ℝ} {E : ℕ → ℕ → ℝ}
    {X : ℕ → (n : ℕ) → (Fin n → Param d) → Config d (2*n)}
    {M σ : ℕ → ℝ}

theorem build_population (H : Powers d s a b c η) (hl : 0 < lam) (hu : 0 < u) :
    ∃ E V R r K U X M σ, Population (pairBundle d H.hd s) s lam a b c η u E V R r K U X M σ := by
  let D := pairBundle d H.hd s
  have hδ : IsFailData d s D := isFailData_pairBundle H.hd (Or.inl ⟨H.hs,H.hsd⟩)
  obtain ⟨V,R,r,U,K,Y,hV,hVR,hr,hU,hK,ht,hm,hx⟩ := packaged H hl hδ
  have hR := hV.trans_le hVR
  obtain ⟨C,hC,hsize⟩ := error_size H lam R r U K V
  obtain ⟨M,hM,hbar⟩ := barriers H.hd ⟨H.hs,H.hsd⟩
  let σ := margin d s η lam R a c C
  let E := fun j N => M j * σ N
  have hz : Tendsto σ atTop (𝓝 0) := by
    simpa only [σ,margin,mul_zero] using! (H.hErr lam R).const_mul C
  have hp : ∀ᶠ N in atTop, 0 < σ N := by
    filter_upwards [eventually_gt_atTop 0] with N hn
    apply mul_pos hC
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by unfold stepH; positivity) (H.nonneg hl hR N).1)
      (Real.rpow_pos_of_pos (by unfold stepH; positivity) _)
  have hE : ∀ j, ∀ᶠ N in atTop, 0 ≤ E j N :=
    fun j => hp.mono fun N hn => (mul_pos (hM j) hn).le
  have he : ∀ j, Tendsto (fun N => stepH a N * E j N / sepB c N) atTop (𝓝 0) := by
    intro j
    have h := (H.hhErr lam R).const_mul (M j*C)
    rw [mul_zero] at h
    exact h.congr fun N => by dsimp only [E,σ,margin]; ring
  have T : Setup D s lam a b c η u E V R R r K U Y := by
    refine ⟨H,hδ,hl,hu,hV,hR,hR,hr,hE,?_,he,ht,?_,?_⟩
    · exact fun j => by simpa only [mul_zero] using hz.const_mul (M j)
    · exact Eventually.of_forall fun j => Eventually.of_forall (hm j)
    filter_upwards with j
    filter_upwards [hx] with n hn
    exact Eventually.of_forall fun w hw => hn j w (event_core hw)
  refine ⟨E,V,R,r,K,U,Y,M,σ,T,hVR,hU,hK,hm,hx,hbar,fun _ _ => rfl,hz,hp,?_⟩
  filter_upwards [hsize,ht] with n hn hp j Q hQ
  exact hn hp hQ

#print axioms build_population
end KineticRiesz.Pro.Round
