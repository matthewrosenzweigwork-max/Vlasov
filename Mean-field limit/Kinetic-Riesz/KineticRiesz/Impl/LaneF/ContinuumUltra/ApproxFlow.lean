module
public import KineticRiesz.Impl.LaneF.ContinuumUltra.ApproxRows

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open MeasureTheory Set Filter Topology KineticRiesz.LaneF
open KineticRiesz.Impl.LaneE
open scoped ENNReal NNReal

variable {d q : ℕ}

@[expose] def Realized (s : ℝ) (u : Phase d → ℝ) (T : ℝ) (Ψ : ℝ → Phase d → Phase d) : Prop :=
  IsRieszCharSol s u T Ψ ∧
    (∀ Ψ' : ℝ → Phase d → Phase d, IsRieszCharSol s u T Ψ' →
      ∀ t ∈ Icc (0 : ℝ) T, Ψ' t = Ψ t) ∧
    ∃ (F : ℝ → Phase d → ℝ) (K : Set (Phase d)), IsCompact K ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry F) (Icc 0 T ×ˢ univ) ∧
      ∀ t ∈ Icc (0 : ℝ) T, (∀ z, z ∉ K → F t z = 0) ∧
        pushDensity u Ψ t = densMeas (F t)

theorem realized_of_life (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    {hq : 2*q ≤ d} {u : Phase d → ℝ} (hu : BumpForm q hq u)
    {T : ℝ} (hLife : ENNReal.ofReal T < smoothLifespanFwd s 1 u)
    {Ψ : ℝ → Phase d → Phase d} (hΨ : IsRieszCharSol s u T Ψ) :
    Realized s u T Ψ := by
  obtain ⟨hpu, -, hcu⟩ := KineticRiesz.Pro.ThMain.bump_props hu
  obtain ⟨Φ, hΦ, -, F, K, hK, hsm, hpush⟩ :=
    X5s.exists_good hs0 (by linarith : s + 1 < (d : ℝ)) hpu.1 hcu hLife
  obtain ⟨c,k,hb⟩ := hu
  have huniq (Ψ' : ℝ → Phase d → Phase d) (hΨ' : IsRieszCharSol s u T Ψ') :
      ∀ t ∈ Icc 0 T, Ψ' t = Ψ t :=
    LaneA.rieszCharSol_eqOn_of_bump (c := c) (h := k) hd hs0 hs hb hΨ' hΨ
  refine ⟨hΨ, huniq, F, K, hK, hsm, fun t ht => ?_⟩
  refine ⟨(hpush t ht).1,?_⟩
  unfold KineticRiesz.pushDensity
  rw [← huniq Φ hΦ t ht]
  exact (hpush t ht).2

theorem Minorants.fixed_time (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    {hq : 2*q ≤ d} {f₀ : Phase d → ℝ} (_hf : IsRotationAdmissible s q hq f₀)
    (htop : 0 < rieszTMax s f₀) (G : Minorants s q hq f₀)
    {T : ℝ} (hT : ENNReal.ofReal T < rieszTMax s f₀)
    {Φ : ℝ → Phase d → Phase d} (_hΦ : IsRieszCharSol s f₀ T Φ)
    (huniq : ∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ' →
        ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) :
    ∃ Φj : ℕ → ℝ → Phase d → Phase d,
      (∀ j, ContinuousOn (Function.uncurry (Φj j)) (Icc 0 T ×ˢ univ)) ∧
      (∀ᶠ j in atTop, Realized s (G.u j) T (Φj j)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc 0 T, ∀ z, ‖Φ t z - Φj j t z‖ ≤ ε := by
  classical
  choose Ψ hΨ hcmp using fun j => (G.flows j).2
  let S := horizon (rieszTMax s f₀)
  let Φj := fun j => if T ≤ S j then Ψ j else fun _ => id
  have hchar (j : ℕ) (hj : T ≤ S j) : IsRieszCharSol s (G.u j) T (Φj j) := by
    rw [show Φj j = Ψ j by simp [Φj,hj]]
    exact LaneA.rieszCharSol_mono (hΨ j) hj
  refine ⟨Φj, fun j => ?_, ?_, ?_⟩
  · by_cases hj : T ≤ S j
    · exact (hchar j hj).flow_continuous
    · have he : Φj j = fun (_ : ℝ) (z : Phase d) => z := by
        change (if T ≤ S j then Ψ j else fun _ => id) = fun _ => id
        exact ite_eq_right hj
      rw [he]
      exact (continuous_snd : Continuous (fun p : ℝ × Phase d => p.2)).continuousOn
  · filter_upwards [eventually_le_horizon htop hT] with j hj
    exact realized_of_life hd hs0 hs (G.bump j)
      ((ENNReal.ofReal_le_ofReal hj).trans_lt (G.flows j).1) (hchar j hj)
  · intro ε hε
    filter_upwards [eventually_le_horizon htop hT, loss_tendsto_zero.eventually (gt_mem_nhds hε)]
      with j hj he
    obtain ⟨Θ,hΘ⟩ := TMax.exists_of_lt_rieszTMax (horizon_lt htop j)
    have heq := huniq Θ (LaneA.rieszCharSol_mono hΘ hj)
    intro t ht z
    have hjS : T ≤ S j := hj
    have hjΨ : Φj j = Ψ j := by
      change (if T ≤ S j then Ψ j else fun _ => id) = Ψ j
      exact ite_eq_left hjS
    rw [← heq t ht, hjΨ]
    exact (hcmp j Θ hΘ t ⟨ht.1, ht.2.trans hj⟩ z).trans he.le

end KineticRiesz.Impl.LaneF.ContinuumUltra
