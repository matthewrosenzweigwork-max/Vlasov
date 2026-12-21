module
public import KineticRiesz.Ext.KRReview.Frame
public import KineticRiesz.LaneG.TailsPos
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory Set Filter Topology KineticRiesz.LaneG
  KineticRiesz.Impl.LaneD KineticRiesz.Impl.LaneD.PairThetaRange
  KineticRiesz.Impl.LaneD.PairInverse intervalIntegral

variable {d : ℕ}


theorem coeffs_pos {s : ℝ} (hs : 0 < s)
    {K : Set (PairParam d)} (hK : IsCompact K) (hdom : ∀ k ∈ K, IsPairParamDomain s k) :
    ∃ α : ℝ, 0 < α ∧ ∀ k ∈ K,
      α ≤ 2 * Real.cos (pairTheta s k.2.1) ∧ α ≤ 2 * Real.sin (pairTheta s k.2.1) := by
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨1, one_pos, by simp [h]⟩
  let f := fun k : PairParam d => pairTheta s k.2.1
  have hf : ContinuousOn f K := by
    simp only [f,pairTheta,ite_eq_right hs.ne']
    exact (continuousOn_thetaPos hs).comp continuous_snd.fst.continuousOn
      (fun k hk => ⟨((hdom k hk).2.1 hs).1.le, ((hdom k hk).2.1 hs).2⟩)
  let m := fun k => min (2*Real.cos (f k)) (2*Real.sin (f k))
  have hm : ContinuousOn m K :=
    (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn hf)).inf (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hf))
  obtain ⟨k,hk,hmin⟩ := hK.exists_isMinOn h hm
  have hθ : f k ∈ Ioo 0 (Real.pi/2) := by
    simpa only [f,pairTheta,ite_eq_right hs.ne'] using PairUnique.thetaPos_mem hs ((hdom k hk).2.1 hs)
  refine ⟨m k, lt_min ?_ ?_, fun k' hk' => le_min_iff.mp (hmin hk')⟩
  · exact mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩)
  · exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos]))

theorem frame_lip {s : ℝ} (hs : 0 < s)
    {K : Set (PairParam d)} (hK : IsCompact K) (hdom : ∀ k ∈ K, IsPairParamDomain s k) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ∈ K, ∀ k' ∈ K, dist k k' ≤ C * dist (qParam s k) (qParam s k') := by
  obtain ⟨α,hα,hcoef⟩ := coeffs_pos hs hK hdom
  obtain ⟨μ, hμ, hμK⟩ := compact_pos_lower hK (f := fun k : PairParam d => 1 - k.2.1)
    (continuous_const.sub continuous_snd.fst)
    (fun k hk => sub_pos.mpr ((hdom k hk).2.1 hs).2)
  have hmem : ∀ k ∈ K, k.2.1 ∈ Icc 0 (1-μ) := fun k hk =>
    ⟨((hdom k hk).2.1 hs).1.le, by linarith [hμK k hk]⟩
  obtain ⟨C,hC,hgap⟩ := theta_gap hs (show 1-μ < 1 by linarith)
  let L := max 1 (max (C * Real.pi) (2/α*2))
  refine ⟨L, one_pos.trans_le (le_max_left _ _), ?_⟩
  intro k hk k' hk'
  let D := dist (qParam s k) (qParam s k')
  have hp : dist k.1 k'.1 ≤ D := dist_fst_le' (qParam s k) (qParam s k')
  have hu : dist k.2.2.2.2 k'.2.2.2.2 ≤ D :=
    (dist_snd_le' (qParam s k).2.2 (qParam s k').2.2).trans
      ((dist_snd_le' (qParam s k).2 (qParam s k').2).trans (dist_snd_le' _ _))
  obtain ⟨hθ,hA,hB⟩ := proj_data hs hα (hdom k hk) (hdom k' hk')
    (hcoef k hk).1 (hcoef k hk).2
  have ht : dist k.2.1 k'.2.1 ≤ L * D := by
    rw [Real.dist_eq]
    refine (hgap _ (hmem k hk) _ (hmem k' hk')).trans
      ((mul_le_mul_of_nonneg_left hθ hC.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) dist_nonneg
  have hd : D ≤ L * D := le_mul_of_one_le_left dist_nonneg (le_max_left _ _)
  have hl : 2/α * (2*D) ≤ L * D := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) dist_nonneg
  change dist k k' ≤ L * D
  simp only [Prod.dist_eq, max_le_iff]
  exact ⟨hp.trans hd, ht, hA.trans hl, hB.trans hl, hu.trans hd⟩

theorem caps_lip {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    {K : Set (PairParam d)} (hK : IsCompact K) (hdom : ∀ k ∈ K, IsPairParamDomain s k) :
    ∃ L : ℝ, 0 < L ∧ ∀ {N : ℕ}, 0 < N → ∀ k ∈ K, ∀ k' ∈ K, ∀ w w',
      IsPairOrbit s lam N k w → IsPairOrbit s lam N k' w' →
      dist ((((N : ℝ) ^ (1 / s)) • (w 0 0).1, (w 0 0).2) : Phase d)
        ((((N : ℝ) ^ (1 / s)) • (w' 0 0).1, (w' 0 0).2) : Phase d) ≤
          L * dist (qParam s k) (qParam s k') := by
  obtain ⟨p₁, hp₁, hp₁K⟩ := compact_pos_lower hK (f := fun k : PairParam d => k.1) continuous_fst
    (fun k hk => (hdom k hk).1)
  obtain ⟨p₂, hp₂K⟩ := compact_upper hK (f := fun k : PairParam d => k.1) continuous_fst
  obtain ⟨η₁, hη₁, hη₁K⟩ := compact_pos_lower hK (f := fun k : PairParam d => k.2.1)
    continuous_snd.fst (fun k hk => ((hdom k hk).2.1 hs).1)
  obtain ⟨μ, hμ, hμK⟩ := compact_pos_lower hK (f := fun k : PairParam d => 1 - k.2.1)
    (continuous_const.sub continuous_snd.fst)
    (fun k hk => sub_pos.mpr ((hdom k hk).2.1 hs).2)
  obtain ⟨U, hUK⟩ := compact_upper hK (f := fun k : PairParam d => |k.2.2.2.2|)
    continuous_snd.snd.snd.snd.abs
  obtain ⟨B,hB⟩ := PairForward.central_fwd_lip (d:=d) hs hlam one_pos
    (pmax:=p₂) (U:=U) hp₁ hη₁ (show 1-μ<1 by linarith)
  obtain ⟨C,hC,hf⟩ := frame_lip hs hK hdom
  have hb : 0 < max 1 B := one_pos.trans_le (le_max_left _ _)
  refine ⟨max 1 B * C,mul_pos hb hC,?_⟩
  intro N hN k hk k' hk' w w' hw hw'
  obtain ⟨z,hz⟩ := exists_isPairOrbit hs.le hlam one_pos k (hdom k hk)
  obtain ⟨z',hz'⟩ := exists_isPairOrbit hs.le hlam one_pos k' (hdom k' hk')
  rw [PairScale.scaled_eq hs hlam.le hN (q:=qParam s k) (z:=w 0) (z₁:=z 0)
        ⟨k,hdom k hk,rfl,rfl,rfl,rfl,w,hw,rfl⟩ ⟨k,hdom k hk,rfl,rfl,rfl,rfl,z,hz,rfl⟩,
      PairScale.scaled_eq hs hlam.le hN (q:=qParam s k') (z:=w' 0) (z₁:=z' 0)
        ⟨k',hdom k' hk',rfl,rfl,rfl,rfl,w',hw',rfl⟩ ⟨k',hdom k' hk',rfl,rfl,rfl,rfl,z',hz',rfl⟩]
  refine (hB k k' z z' (hdom k hk) (hdom k' hk') hz hz'
    ⟨hp₁K k hk,hp₂K k hk⟩ ⟨hη₁K k hk, by linarith [hμK k hk]⟩ (hUK k hk)
    ⟨hp₁K k' hk',hp₂K k' hk'⟩ ⟨hη₁K k' hk', by linarith [hμK k' hk']⟩ (hUK k' hk')).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (le_max_right _ _) (hf k hk k' hk') dist_nonneg hb.le

#print axioms caps_lip
end KineticRiesz.Pro.Round

