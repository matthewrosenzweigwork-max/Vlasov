module
public import KineticRiesz.Pro.CorEqualFlowExist
public import KineticRiesz.Pro.CorEqualStop
public import KineticRiesz.Pro.ClassDiff
public import KineticRiesz.Pro.ClassSmall

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA
open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneT.LemEst
open KineticRiesz.Pro.Class

variable {d q : ℕ} {hq : 2*q ≤ d} {s β A T Tst c : ℝ} {f h : Phase d → ℝ}
variable {ζ : Pos d → ℝ}

theorem exact_flow_data (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (hb : BumpWith q hq c h f) (hT : 0 ≤ T) (hTT : T ≤ Tst) (hmax : ENNReal.ofReal Tst < rieszTMax s f)
    (hζ : IsCompCutoff s q hq f Tst ζ) (hA : 0 ≤ A) :
    ∃ K : Set (Pos d), ∃ δ R M : ℝ, IsCompact K ∧ 0 < δ ∧ 0 < R ∧ 0 ≤ M ∧
      ∀ᶠ n : ℕ in atTop,
        (∃ Ψ : Fin n → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f ζ (count β q n) (side β n q) Tst Ψ) ∧
        ∀ Ψ, IsCompFlow s q hq f ζ (count β q n) (side β n q) Tst Ψ →
          SurvivalData hq f h Ψ T Tst K δ R M ∧
          AccGap s hq f ζ (count β q n) (side β n q) Ψ ∅ T A (A*(s+1)+1) := by
  have hTst : 0 ≤ Tst := hT.trans hTT
  have hd' : 1 ≤ d := by omega
  have hs' : s+1 < (d:ℝ) := by linarith
  obtain ⟨K,δ,Rb,M,N₁,hK,hδ,hK1,hsupport⟩ := exact_compFlow_KRM hd hs0 hs hb hmax hTst hζ hq0 hβ hrate
  obtain ⟨B,N₂,hB⟩ := exact_compFlow_hess hd hs0 hs hb hmax hTst hζ hq0 hβ hrate
  obtain ⟨N₃,hExists⟩ := exists_exact_compFlow hd hs0 hs hq0 hβ hrate hb hmax hTst hζ
  let R := max 1 Rb
  let M' := max 0 M
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨K,δ,R,M',hK,hδ,by dsimp [R]; positivity,le_max_left _ _,?_⟩
  filter_upwards [eventually_ge_atTop N₁,eventually_ge_atTop N₂,eventually_ge_atTop N₃,
    eventually_gt_atTop (0:ℕ),hcast.eventually (eventually_ge_atTop B),
    hcast.eventually (eventually_ge_atTop (max 1 (angleMass q)+|M'*fieldConst d s R|))]
    with n hN₁ hN₂ hN₃ hn hBn hbound
  refine ⟨hExists n hN₃,?_⟩
  intro Ψ hΨ
  have ht' (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : t ∈ Icc (0:ℝ) Tst := ⟨ht.1,ht.2.trans hTT⟩
  have hk (t) (ht : t ∈ Icc (0:ℝ) T) (i) := hsupport n hN₁ Ψ hΨ i t (ht' t ht)
  have hnorm : ∀ t ∈ Icc (0:ℝ) T, ∀ i z, compDens f Ψ i t z ≠ 0 → ‖z‖ ≤ R :=
    fun t ht i z hz => ((hk t ht i).1 z hz).2.trans (le_max_right _ _)
  have hDens : ∀ t ∈ Icc (0:ℝ) T, ∀ i z, compDens f Ψ i t z ≤ M' :=
    fun t ht i z => ((hk t ht i).2 z).trans (le_max_right _ _)
  refine ⟨⟨fun t ht i => (LemEstFlowMP.compFlow_measurePreserving hd' hs0 hs' hb hζ hΨ i t (ht' t ht)).2.2,
    hnorm,hDens,?_,?_,?_,?_⟩,?_⟩
  · exact fun t ht i z hz l => (planeRadius_le_norm' q hq l z.1).trans ((norm_fst_le z).trans (hnorm t ht i z hz))
  · intro t ht i z hz
    have hKz := ((hk t ht i).1 z hz).1
    exact ⟨hKz,(hK1 _ hKz).2⟩
  · intro t ht i z hz
    have hh := (hB n hN₂ Ψ hΨ i t (ht' t ht)).2 z hz 1 (by norm_num)
    rw [norm_iteratedFDeriv_one] at hh
    exact hh.trans hBn
  · exact fun i => clamp_hflow_of_D hTst i (fun u hu z =>
      ⟨_, LemEstTransport.compFlow_transport hd' hs0 hs' hb hζ hΨ i hu z⟩)
  · intro t ht x hx hsep i
    exact rep_diff_point hd' hs0 hs' hb hΨ (ht' t ht) (hnorm t ht) (hDens t ht)
      (sum_gridWeight hn) ∅ x
      (fun j => (hK1 _ ((hk t ht j).1 _ (hx j).ne').1).1) hsep (by exact_mod_cast hn) hA hbound i

theorem exact_close_compField (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (hT0 : 0 ≤ Tst) (hmax : ENNReal.ofReal Tst < rieszTMax s f)
    (hb : BumpWith q hq c h f) {Φ : ℝ → Phase d → Phase d} (hΦ : IsRieszCharSol s f Tst Φ)
    (hζ : IsCompCutoff s q hq f Tst ζ) (V : ℝ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ (∀ n, 0 ≤ e n) ∧
      ∀ᶠ n : ℕ in atTop, ∀ Ψ, IsCompFlow s q hq f ζ (count β q n) (side β n q) Tst Ψ →
      ∀ t ∈ Icc (0:ℝ) Tst, (∀ j y, compDens f Ψ j t y ≠ 0 → ‖y‖ ≤ V) →
      ∀ x, ‖compField s f (gridWeight (count β q n) (side β n q)) Ψ t x -
        rieszField s ((pushDensity f Φ t).map Prod.fst) x‖ ≤ e n := by
  obtain ⟨ft,_,Λ,_,Rf,_,_,_,hm,hfA,hfR,hL,htr,hfield⟩ :=
    LemEstCloseRef.ref_data hd hs0 hs hb hmax hΦ
  obtain ⟨eΦ,N₀,heΦ,hclose⟩ := exact_compFlow_close hd hs0 hs hb hmax hT0 hΦ hζ hq0 hβ hrate
  refine ⟨fun n => |(Λ*eΦ n)*fieldConst d s (max V Rf)|,?_,fun _ => abs_nonneg _,?_⟩
  · simpa using ((heΦ.const_mul (Λ:ℝ)).mul_const (fieldConst d s (max V Rf))).abs
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_ge_atTop N₀] with n hn hN
  intro Ψ hΨ t ht hV x
  have he := LemEstCloseField.compField_sub_ref_le (by omega) hs0 (by linarith) hΨ
    (gridWeight (count β q n) (side β n q)) (hm t ht) (hfA t ht) (hfR t ht) (hL t ht) (htr t ht)
    ht hV (γ:=eΦ n) (fun i w => by rw [norm_sub_rev]; exact hclose n hN Ψ hΨ i t ht w) x
  simp_rw [abs_of_nonneg (ThClassFb.gridWeight_nonneg (count β q n) (side β n q) _)] at he
  rw [sum_gridWeight hn,one_smul,one_mul] at he
  rw [hfield t ht x]
  exact he.trans (le_abs_self _)

end KineticRiesz.Pro.EqualGrid
