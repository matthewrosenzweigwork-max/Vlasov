module
public import KineticRiesz.Pro.ClassSurvivalData
public import KineticRiesz.Pro.CorEqualDyadEst
public import KineticRiesz.Pro.CorEqualTC8
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneT.LemEst
open KineticRiesz.Pro.Class KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneT.LemEst
variable {β : ℝ}

theorem exact_survival_data (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀)
    (Tst : ℝ) (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f₀)
    (ζ : Pos d → ℝ) (hζ : IsCompCutoff s q hq f₀ Tst ζ) (hT0 : 0 ≤ T) :
    ∃ K : Set (Pos d), ∃ δ R M : ℝ, IsCompact K ∧ 0 < δ ∧ 0 < R ∧ 0 ≤ M ∧
      ∀ᶠ N in atTop, ∀ Ψ, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
      SurvivalData hq f₀ h Ψ T Tst K δ R M := by
  obtain ⟨K,δ,Rb,M,B,_,Nt,hK,hδ,hkr,_,hTC⟩ := exact_tc2 d q s hd hs0 hs hq hp horb hq0 hβ hrate f₀ c h hbump T hT Tst hTT hTst ζ hζ
  have hn : Tendsto (fun n : ℕ => n) atTop atTop := tendsto_id
  refine ⟨K,δ,max 1 Rb,max 0 M,hK,hδ,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop Nt, (tendsto_natCast_atTop_atTop.comp hn).eventually
    (eventually_ge_atTop B)] with N hN hB
  intro Ψ hΨ
  have htc := hTC N hN Ψ hΨ
  have h₁ := fun i t (ht : t ∈ Icc (0 : ℝ) T) =>
    (htc i).1 t (Icc_subset_Icc_right hTT.le ht)
  have h₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ i z, compDens f₀ Ψ i t z ≠ 0 → ‖z‖ ≤ max 1 Rb :=
    fun t ht i z hz => ((h₁ i t ht).1 z hz).2.trans (le_max_right _ _)
  refine ⟨fun t ht i => (h₁ i t ht).2.2.1,h₂,
    fun t ht i z => ((h₁ i t ht).2.1 z).trans (le_max_right _ _),?_,?_,?_,?_⟩
  · exact fun t ht i z hz k => (planeRadius_le_norm' q hq k z.1).trans
      ((norm_fst_le z).trans (h₂ t ht i z hz))
  · intro t ht i z hz
    have hx := ((h₁ i t ht).1 z hz).1
    exact ⟨hx,(hkr _ hx).2⟩
  · intro t ht i z hz
    have hh := (h₁ i t ht).2.2.2.2.2.1 z hz 1 (by norm_num)
    rw [norm_iteratedFDeriv_one] at hh
    exact hh.trans hB
  · exact fun i => clamp_hflow_of_D (hT0.trans hTT.le) i
      (fun u hu z => ⟨_, ((htc i).1 u hu).2.2.2.2.2.2 z⟩)


end KineticRiesz.Pro.EqualGrid
