module
public import KineticRiesz.Pro.MainCLog
public import KineticRiesz.LaneE.TwoTimeFlow

/-! Joint local Lipschitz regularity and free transport, uniformly for all the frozen exponents. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneC.LemPairAux
variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {T : ℝ≥0}

theorem inverse_lip
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    {L B : ℝ≥0}
    (hL : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (vlasovForce K (f t)))
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖vlasovForce K (f t) x‖ ≤ B) :
    LocallyLipschitz fun p : ℝ × Phase d =>
      Z ⟨0, left_mem_Icc.2 T.2⟩ (projIcc 0 (T : ℝ) T.2 p.1) p.2 := by
  let W : ℝ × Phase d → Phase d := fun p =>
    Z ⟨0, left_mem_Icc.2 T.2⟩ (projIcc 0 (T : ℝ) T.2 p.1) p.2
  let c := Real.exp (max 1 (L : ℝ) * T)
  have hc : 0 < c := Real.exp_pos _
  intro p
  let M := ‖p.2.2‖ + 1 + (B : ℝ) * (T + 1)
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨⟨c + c * M, by positivity⟩, ball p 1, ball_mem_nhds p one_pos,
    LipschitzOnWith.of_dist_le_mul fun q _ x hx => ?_⟩
  let u' := projIcc 0 (T : ℝ) T.2 q.1
  let u := projIcc 0 (T : ℝ) T.2 x.1
  have h1 : dist (W q) (W (q.1, x.2)) ≤ c * dist q x := by
    have h := flow_zero_lip hZ hL u' q.2 x.2
    rw [mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by rw [Prod.dist_eq (x := q)]; exact le_max_right _ _) hc.le)
  have h2 : dist (W (q.1,x.2)) (W x) ≤ c * M * dist q x := by
    show dist (Z ⟨0, left_mem_Icc.2 T.2⟩ u' x.2) (Z ⟨0, left_mem_Icc.2 T.2⟩ u x.2) ≤ _
    rw [← flow_cocycle_zero hZ hL u' u x.2]
    refine (flow_zero_lip hZ hL u' _ _).trans ?_
    rw [mul_comm, mul_assoc, dist_comm, dist_eq_norm]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    refine (flow_disp_le hZ hB u x.2 u').trans ?_
    have hx' : dist x.2.2 p.2.2 ≤ 1 := by
      rw [mem_ball, Prod.dist_eq, Prod.dist_eq] at hx
      exact (le_max_right _ _).trans ((le_max_right _ _).trans hx.le)
    have hz : ‖x.2.2‖ ≤ ‖p.2.2‖ + 1 := by linarith [norm_sub_norm_le x.2.2 p.2.2, dist_eq_norm x.2.2 p.2.2]
    refine mul_le_mul (add_le_add_left hz _) ?_ (abs_nonneg _) hM
    have habs : |(u' : ℝ) - u| ≤ |q.1 - x.1| := Set.abs_projIcc_sub_projIcc T.2
    refine habs.trans ?_
    rw [← Real.dist_eq, Prod.dist_eq (x := q)]
    exact le_max_left _ _
  change dist (W q) (W x) ≤ (c + c * M) * dist q x
  rw [add_mul]
  exact (dist_triangle _ _ _).trans (add_le_add h1 h2)

theorem finite_prod_lip (g : ℝ × Phase d → ℝ) (hg : LocallyLipschitz g) (N : ℕ)
    (s : Finset (Fin N)) :
    LocallyLipschitz (fun p : ℝ × Config d N => ∏ i ∈ s, g (p.1, p.2 i)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact (contDiff_const (𝕜 := ℝ) (n := 1)).locallyLipschitz
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    have hi : ContDiff ℝ 1 (fun p : ℝ × Config d N => (p.1, p.2 a)) := by fun_prop
    have hm : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1 * p.2) := by fun_prop
    exact hm.locallyLipschitz.comp ((hg.comp hi.locallyLipschitz).prodMk ih)

theorem product_regular (hd : 2 ≤ d)
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    (∀ N, LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ univ)
      (fun p : ℝ × Config d N => prodDensity (f p.1) p.2)) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ z, f t (Φ t z) = f 0 z) ∧
    (∀ t ∈ Icc (0 : ℝ) T, Function.Surjective (Φ t)) := by
  obtain ⟨Z, hZ, -⟩ := KineticRiesz.LaneE.twoTimeFlow_existsUnique hd hK2 hs hKb hr hw hsol
  have hsd : s < (d : ℝ) - 1 := by
    have := KineticRiesz.Impl.LaneA.ForceC1.one_add_lt_of_eqRange hr; linarith
  obtain ⟨L,B,hL,hB⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb hsd hw hsol
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hmeas := KineticRiesz.LaneA.weightedCharSol_force_meas hKm hsol hL
  refine ⟨?_, KineticRiesz.LaneA.charFlow_transport_eq hL hB hmeas hsol.flow_zero hsol.flow_ode
    (fun t ht => (hsol.regular t ht).1.continuous) hsol.nonneg hsol.pushforward, ?_⟩
  · let g : ℝ × Phase d → ℝ := fun p => f (projIcc 0 (T : ℝ) T.2 p.1) p.2
    have hg : LocallyLipschitz g := by
      have he : g = fun p => f₀ (Z ⟨0, left_mem_Icc.2 T.2⟩ (projIcc 0 (T : ℝ) T.2 p.1) p.2) := by
        funext p; exact f_eq_transport hf₀ hsol hZ hL hB hKm _ _
      rw [he]
      exact hf₀.2.1.locallyLipschitz.comp (inverse_lip hZ hL hB)
    intro N p hp
    let S := Icc (0 : ℝ) (T : ℝ) ×ˢ (univ : Set (Config d N))
    obtain ⟨M,U,hU,hM⟩ := finite_prod_lip g hg N Finset.univ p
    refine ⟨M, U ∩ S, inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin, ?_⟩
    intro x hx y hy
    have h := hM hx.1 hy.1
    have hpr (a : ℝ) (ha : a ∈ Icc (0 : ℝ) T) :
        (projIcc 0 (T : ℝ) T.2 a : ℝ) = a := congrArg Subtype.val (projIcc_of_mem T.2 ha)
    simpa only [prodDensity, g, hpr x.1 hx.2.1, hpr y.1 hy.2.1] using h
  · intro t ht z
    exact ⟨_, (KineticRiesz.Impl.LaneB.Vacuum.Glaeser.twoTime_inverse
      (F := fun r => vlasovForce K (f r)) hL hsol.flow_zero hsol.flow_ode hZ ⟨t,ht⟩ z).2⟩

#print axioms product_regular
end KineticRiesz.Pro.MainC
