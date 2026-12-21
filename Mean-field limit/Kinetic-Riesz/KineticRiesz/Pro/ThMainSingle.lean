module

public import KineticRiesz.Pro.ThMainSelect
public import KineticRiesz.Impl.LaneE.X5cTVAbove
public import KineticRiesz.Impl.LaneE.X5cPath

/-! A single sequence of angular approximants for every subcritical horizon. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneE

variable {d q : ℕ} {s : ℝ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

theorem dates_below (r : ℝ≥0∞) :
    ∃ S : ℕ → ℝ, (∀ j, 0 < S j) ∧
      ∀ T : ℝ, 0 < T → ENNReal.ofReal T < r →
        ∀ᶠ j in atTop, T ≤ S j ∧ ENNReal.ofReal (S j) < r := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ r) with h|h
  · exact ⟨fun _ => 1,fun _ => one_pos,fun T _ ht => (not_lt_of_ge (h ▸ zero_le) ht).elim⟩
  obtain ⟨-,S,-,hS,hST⟩ := choose_dates (u := fun _ => r) (r := r)
    (fun _ => h) (fun _ _ ht => Eventually.of_forall fun _ => ht)
  exact ⟨S,fun j => (hS j).1,fun T ht hl =>
    (hST T ht hl).mono fun j hj => ⟨hj,(hS j).2⟩⟩

theorem bump_L1 {u : Phase d → ℝ} (hf : IsProbDensity f) (hu : IsProbDensity u)
    {a : ℝ} (ha : a < 1) (hle : ∀ᵐ z, a * u z ≤ f z) :
    ∫ z, |f z - u z| ≤ 2 * (1 - a) := by
  have hfi := hf.2.1
  have hui := hu.2.1
  have hv := hui.const_mul a
  calc
    _ ≤ ∫ z, ((f z - a * u z) + (u z - a * u z)) := by
      refine integral_mono_ae (hfi.sub hui).abs ((hfi.sub hv).add (hui.sub hv)) ?_
      filter_upwards [hle] with z hz
      have ha' := mul_le_mul_of_nonneg_right ha.le (hu.1 z)
      change |f z - u z| ≤ (f z - a * u z) + (u z - a * u z)
      rw [abs_le]
      constructor <;> linarith
    _ = _ := by
      rw [integral_add (hfi.sub' hv) (hui.sub' hv),integral_sub hfi hv,
        integral_sub hui hv,integral_const_mul,hf.2.2,hu.2.2]
      ring

theorem bumps_of_rows (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hf : IsRotationAdmissible s q hq f) (hgt : (d : ℝ) - 2 < s)
    (hrow : ∀ {T ε : ℝ}, 0 < T → 0 < ε →
      ∃ (u : Phase d → ℝ) (a : ℝ), BumpForm q hq u ∧ 0 < a ∧ a < 1 ∧
        1 - ε < a ∧ (∀ᵐ z, a * u z ≤ f z) ∧
        (ENNReal.ofReal T < rieszTMax s f →
          ∃ Ψ, IsRieszCharSol s u T Ψ ∧ ∀ Φ, IsRieszCharSol s f T Φ →
            ∀ t ∈ Icc (0:ℝ) T, ∀ z, ‖Φ t z - Ψ t z‖ ≤ ε)) :
    Bumps s q hq f := by
  obtain ⟨S,hS,hSt⟩ := dates_below (rieszTMax s f)
  obtain ⟨ε,-,hε,ht⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ) < 1 from zero_lt_one)
  choose u a hb ha ha' hεa hle hsol using fun j => hrow (hS j) (hε j).1
  have ht' : Tendsto (fun j => 1 - ε j) atTop (𝓝 1) := by simpa using ht.const_sub 1
  have hat := tendsto_of_tendsto_of_tendsto_of_le_of_le ht' tendsto_const_nhds
    (fun j => (hεa j).le) (fun j => (ha' j).le)
  refine ⟨u,a,hb,ha,ha',hat,hle,?_⟩
  intro T hT hl
  obtain ⟨Φ,hΦ,hun⟩ := TMax.exists_unique_of_lt_rieszTMax hd s hs0 hs q hq f hf T hl
  let Good (j : ℕ) := T ≤ S j ∧ ENNReal.ofReal (S j) < rieszTMax s f
  have hG : ∀ᶠ j in atTop, Good j := hSt T hT hl
  have hj (j : ℕ) : ∃ Ψ, ContinuousOn (Function.uncurry Ψ) (Icc 0 T ×ˢ univ) ∧
      (Good j → IsRieszCharSol s (u j) T Ψ ∧
        ∀ t ∈ Icc (0:ℝ) T, ∀ z, ‖Φ t z - Ψ t z‖ ≤ ε j) := by
    by_cases hg : Good j
    · obtain ⟨Ψ,hΨ,hcl⟩ := hsol j hg.2
      obtain ⟨Φ',hΦ'⟩ := TMax.exists_of_lt_rieszTMax hg.2
      have hΨT := LaneA.rieszCharSol_mono hΨ hg.1
      refine ⟨Ψ,hΨT.flow_continuous, fun _ => ⟨hΨT,fun t ht z => ?_⟩⟩
      rw [← hun Φ' (LaneA.rieszCharSol_mono hΦ' hg.1) t ht]
      exact hcl Φ' hΦ' t ⟨ht.1,ht.2.trans hg.1⟩ z
    · exact ⟨Φ,hΦ.flow_continuous,fun h => (hg h).elim⟩
  choose Ψ hc hgood using hj
  have hp (j) := (bump_props (hb j)).1
  have hcon : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ t ∈ Icc (0:ℝ) T, ∀ z,
      ‖Φ t z - Ψ j t z‖ ≤ δ := by
    intro δ hδ
    filter_upwards [hG, ht.eventually (ge_mem_nhds hδ)] with j hg he t htm z
    exact ((hgood j hg).2 t htm z).trans he
  have h2 : Tendsto (fun j => 2 * (1 - a j)) atTop (𝓝 0) := by
    simpa using (hat.const_sub 1).const_mul 2
  have hL : Tendsto (fun j => ∫ z, |f z - u j z|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun j => integral_nonneg fun _ => abs_nonneg _)
      (fun j => bump_L1 hf.1 (hp j) (ha' j) (hle j))
  exact ⟨Φ,hΦ,hun,Ψ,hc,hG.mono fun j hg => (hgood j hg).1,
    fun δ hδ => (hcon δ hδ).mono fun _ h t ht z _ => h t ht z,
    X5c.x5c_pathlaw hΦ.flow_continuous hf.1 (Eventually.of_forall hp) hL hc hcon,
    X5c.x5c_tv_above hd hs0 hs hgt hf.1 hΦ
      (hG.mono fun j hg => ⟨hp j,(hgood j hg).1⟩) hL hcon⟩

#print axioms bumps_of_rows
end KineticRiesz.Pro.ThMain
