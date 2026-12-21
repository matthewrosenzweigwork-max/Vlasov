module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Order.ProjIcc
public import KineticRiesz.Frozen.Shared.IsRieszCharSol
public import KineticRiesz.Frozen.LaneF.AdmData
public import KineticRiesz.Frozen.LaneF.BumpForm
public import KineticRiesz.Frozen.LaneF.EqPaths
public import KineticRiesz.Frozen.LaneF.ExtraCond
public import KineticRiesz.Frozen.LaneF.IsGridFamily
public import KineticRiesz.Frozen.LaneF.LikeCond
public import KineticRiesz.Frozen.LaneF.PowersCond
public import KineticRiesz.Frozen.LaneF.TVGrowing
public import KineticRiesz.Frozen.LaneF.ArrayLaw
public import KineticRiesz.Frozen.LaneF.CharPathOf
public import KineticRiesz.Frozen.LaneF.OrbitExcess
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.odeField
public import KineticRiesz.Frozen.Shared.particlePathC
public import KineticRiesz.Frozen.Shared.pushDensity
public import KineticRiesz.Frozen.Shared.rieszTMax
public import KineticRiesz.Pro.ThMainAllPositive
public import KineticRiesz.Pro.ThMainZero
public import KineticRiesz.Impl.LaneA.ThClassEntropy
public import KineticRiesz.Impl.LaneA.ThClassTV
public import KineticRiesz.Impl.LaneA.ThClassBlocks

/-! Theorem 4.1. Quantitative transfer and growing marginals for the actual
symmetrised law. Each grid is fixed before the datum and horizon. -/
set_option autoImplicit false

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology InformationTheory
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.TC

section Trim
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneA.ThClass
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Pro.Class KineticRiesz.Pro.ThMain
variable {d q N k n : ℕ} {s T S c : ℝ} {hq : 2*q ≤ d} {h f : Phase d → ℝ}
variable {Φ : ℝ → Phase d → Phase d}

/- The one-event loss r can be discarded before the block entropy argument.
The infimum is symmetric even if the specific survivor event was not. -/
theorem symm_inf {P Q : Measure (Config d N)} (hp : IsSymmetric P) (hq' : IsSymmetric Q) :
    IsSymmetric (P ⊓ Q) := by
  have mono (σ : Equiv.Perm (Fin N)) :
      (P ⊓ Q).map (fun z => z ∘ σ) ≤ P ⊓ Q := by
    have hm : Measurable (fun z : Config d N => z ∘ σ) := by fun_prop
    exact le_inf ((Measure.map_mono inf_le_left hm).trans_eq (hp σ))
      ((Measure.map_mono inf_le_right hm).trans_eq (hq' σ))
  intro σ
  refine le_antisymm (mono σ) ?_
  have hm : Measurable (fun z : Config d N => z ∘ σ) := by fun_prop
  have hi : Measurable (fun z : Config d N => z ∘ σ.symm) := by fun_prop
  have he := Measure.map_mono (mono σ.symm) hm
  have hh : (fun z : Config d N => z ∘ σ) ∘ (fun z => z ∘ σ.symm) = id := by
    funext z i
    simp
  rwa [Measure.map_map hm hi,hh,Measure.map_id] at he

theorem trim {P Q : Measure (Config d N)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hp : IsSymmetric P) (hq' : IsSymmetric Q) {r C : ℝ≥0∞}
    (h : ∀ U, MeasurableSet U → P U ≤ r + C * Q U) :
    ∃ R : Measure (Config d N), IsProbabilityMeasure R ∧ IsSymmetric R ∧
      R ≤ (C+1) • Q ∧ ∀ U, MeasurableSet U → P U ≤ r + R U := by
  let M := P ⊓ C • Q
  have hm : M ≤ P := inf_le_left
  have hC : M ≤ C • Q := inf_le_right
  have hM : M univ ≤ 1 := (hm _).trans_eq measure_univ
  have ha : 1 - r ≤ M univ := by
    rw [show M = P ⊓ C • Q from rfl,Measure.inf_apply MeasurableSet.univ]
    refine le_sInf ?_
    rintro _ ⟨E,rfl⟩
    rw [inter_univ,inter_univ,Measure.smul_apply,smul_eq_mul,tsub_le_iff_right]
    have hu := h (toMeasurable Q Eᶜ) (measurableSet_toMeasurable _ _)
    rw [measure_toMeasurable] at hu
    calc
      _ = P (E ∪ Eᶜ) := by simp
      _ ≤ P E + P Eᶜ := measure_union_le _ _
      _ ≤ P E + (r + C * Q Eᶜ) := add_le_add le_rfl
        ((measure_mono (subset_toMeasurable _ _)).trans hu)
      _ = _ := by ac_rfl
  let b := 1 - M univ
  have hb : b ≤ r := tsub_le_iff_left.mpr (tsub_le_iff_right.mp ha)
  have him : IsSymmetric M := symm_inf hp (by
    intro σ
    have hσ : Measurable (fun z : Config d N => z ∘ σ) := by fun_prop
    rw [Measure.map_smul C hσ.aemeasurable,hq' σ])
  refine ⟨M + b • Q,⟨?_⟩,?_,?_,?_⟩
  · rw [Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ (μ := Q),mul_one]
    exact add_tsub_cancel_of_le hM
  · intro σ
    have hσ : Measurable (fun z : Config d N => z ∘ σ) := by fun_prop
    rw [Measure.map_add _ _ hσ, Measure.map_smul b hσ.aemeasurable,him σ,hq' σ]
  · rw [add_smul]
    apply add_le_add hC
    apply Measure.le_iff.mpr
    intro U _
    simp only [Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul_left (tsub_le_self : b ≤ 1) _
  · intro U hU
    have ht' := measure_le_sublaw hm (show M ≤ (1:ℝ≥0∞) • M by simp) hU
    rw [one_mul,measure_univ] at ht'
    rw [Measure.add_apply]
    exact ht'.trans (add_le_add hb le_self_add)

theorem finite_tv (hN : 2 ≤ N) (hk : 1 ≤ k) (hkN : k ≤ N)
    (P : Measure (Config d N)) [IsProbabilityMeasure P] (hsym : IsSymmetric P)
    (ν : Measure (Phase d)) [IsProbabilityMeasure ν] {r : ℝ≥0∞}
    (hdom : ∀ U, MeasurableSet U → P U ≤ r + (N:ℝ≥0∞) * (Measure.pi fun _ : Fin N => ν) U) :
    etvDist (margLE k hkN P) (Measure.pi fun _ : Fin k => ν) ≤
      2 * (r + ENNReal.ofReal (Real.sqrt (8 * ((k:ℝ) * Real.log N / N)))) := by
  let Q := Measure.pi fun _ : Fin N => ν
  have hQ : IsSymmetric Q := fun σ => pi_map_comp_of_injective ν σ.injective
  obtain ⟨R,hR,hs,hdomR,hr⟩ := trim hsym hQ hdom
  have hm : Measurable fun Z : Config d N => fun i => Z (Fin.castLE hkN i) := by fun_prop
  have : IsProbabilityMeasure (margLE k hkN P) := by unfold margLE; infer_instance
  have : IsProbabilityMeasure (margLE k hkN R) := by unfold margLE; infer_instance
  have hNr : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N:ℝ) := by linarith
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hK : klDiv R Q ≤ ENNReal.ofReal (2 * Real.log N) := by
    have h := ref_shift (P:=R) (by positivity)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _,ENNReal.one_ne_top⟩) hdomR
    rw [klDiv_self,zero_add,ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,
      ENNReal.toReal_natCast,ENNReal.toReal_one] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Real.log_rpow hN0]
    rw [Real.rpow_two]
    exact Real.log_le_log (by positivity) (show (N:ℝ) + 1 ≤ (N:ℝ)^2 by nlinarith)
  let M := margLE k hkN R
  let B := Measure.pi fun _ : Fin k => ν
  have hL : 0 < N / k := Nat.div_pos hkN hk
  have hLr : 0 < ((N / k : ℕ):ℝ) := by exact_mod_cast hL
  have hblock : ((N/k : ℕ) : ℝ≥0∞) * klDiv M B ≤ ENNReal.ofReal (2 * Real.log N) :=
    (nat_div_mul_klDiv_marg_le hkN R hs ν).trans hK
  have hfin : klDiv M B ≠ ⊤ := by
    intro he
    rw [he,ENNReal.mul_top (by positivity)] at hblock
    exact ENNReal.ofReal_ne_top (top_unique hblock)
  have hblock' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hblock
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity)] at hblock'
  have hcount : (N:ℝ) ≤ 2 * k * ((N/k:ℕ):ℝ) := by
    have h' : N ≤ 2*k*(N/k) := by
      have hmod := Nat.mod_lt N hk
      have hmul := Nat.le_mul_of_pos_right k hL
      have := Nat.mod_add_div N k
      nlinarith
    exact_mod_cast h'
  have htv : etvDist M B ≤ ENNReal.ofReal (Real.sqrt (8 * ((k:ℝ) * Real.log N / N))) := by
    have hf : etvDist M B ≠ ⊤ := by
      obtain ⟨U,_,he⟩ := exists_etvDist_eq M B
      rw [he]
      exact ENNReal.mul_ne_top (by norm_num) (ENNReal.sub_ne_top (measure_ne_top _ _))
    rw [← ENNReal.ofReal_toReal hf]
    refine ENNReal.ofReal_le_ofReal ((etvDist_toReal_le_sqrt_klDiv M B hfin).trans
      (Real.sqrt_le_sqrt ?_))
    rw [← mul_div_assoc,le_div_iff₀ hN0]
    have hmul := mul_le_mul_of_nonneg_left hblock' (by positivity : 0 ≤ (4:ℝ)*k)
    have hmul' := mul_le_mul_of_nonneg_left hcount (by positivity : 0 ≤ 2*(klDiv M B).toReal)
    linarith
  rw [etvDist_comm]
  apply etvDist_le_two_mul
  intro U hU
  have hu : margLE k hkN P U ≤ r + M U := by
    unfold M margLE
    rw [Measure.map_apply hm hU,Measure.map_apply hm hU]
    exact hr _ (hm hU)
  refine hu.trans ?_
  calc
    _ ≤ r + (B U + etvDist M B) := add_le_add le_rfl (measure_le_add_etvDist hU)
    _ = B U + (r + etvDist M B) := by ac_rfl
    _ ≤ _ := add_le_add le_rfl (add_le_add le_rfl htv)

end Trim

section SingleScaled
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneA.ThClass
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Pro.Class KineticRiesz.Pro.ThMain
variable {d q N k n : ℕ} {s T S c : ℝ} {hq : 2*q ≤ d} {h f : Phase d → ℝ}
variable {Φ : ℝ → Phase d → Phase d}

open KineticRiesz.Impl.LaneA.ThClassStab KineticRiesz.Impl.LaneA.ThClassPathMeas
variable {h0 : 2*0 ≤ d} {Tst : ℝ} {ζ : Pos d → ℝ}

theorem single_scaled (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < (d:ℝ)-1)
    (horb : orbitExcess d 0 s < 1/4)
    (hbump : BumpWith 0 h0 c h f) (hT : 0 < T) (hΦ : IsRieszCharSol s f T Φ)
    (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f)
    (hζ : IsCompCutoff s 0 h0 f Tst ζ)
    (hstop : ∃ K : Set (Pos d), ∃ δ : ℝ, IsCompact K ∧ 0 < δ ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ l γ : ℝ, 0 < l ∧ 3*l < ρ ∧ 0 < γ ∧
        SurvivalBound s h0 (1/2) 3 2 (3/2) K δ T Tst f ζ id (fun n => n^4) singleSide l γ) :
    ∃ W : ℝ, 0 < W ∧ ∀ κ : ℝ, 0 < κ → κ < W → ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun N : ℕ => (N:ℝ≥0∞)^κ * prodLaw f N {Z | ε ≤ avgPath s T Φ Z}) atTop (𝓝 0) := by

  have hT' := (ENNReal.ofReal_le_ofReal hTT.le).trans_lt hTst
  obtain ⟨K',δ',V,M,_,_,N₀,hK',hδ',_,_,hTC⟩ := LemEstTC2.compFlow_tc2 d 0 s hd hs hsd h0 hd horb
    (fun h => by omega) 4 0 (1/2) 3 2 (3/2) (2/3) (3/4) id singleSide
    (fun h => by omega) (fun _ _ => rfl) f c h hbump T hT' Tst hTT hTst ζ hζ
  obtain ⟨_,_,_,_,_,B,_,hB,_⟩ := LemEstCloseRef.ref_data hd hs hsd hbump hT' hΦ
  obtain ⟨ρ,hρ,C₁,D,hC₁,hD,h₁⟩ := tc15 hd hs hsd hd horb hbump hT.le hT' hΦ hK' hδ' (abs_nonneg M) V 1
  obtain ⟨K,δ,_,_,hstop'⟩ := hstop
  obtain ⟨l,γ,_,hl,hγ,Csp,C,hC,hsu⟩ := hstop' ρ hρ
  refine ⟨min (ρ-3*l) γ,lt_min (sub_pos.mpr hl) hγ,?_⟩
  intro κ hκ hk ε hε
  obtain ⟨hk₁,hk₂⟩ := lt_min_iff.mp hk
  let e := fun N : ℕ => (N:ℝ)⁻¹ * |B|
  have hn : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using (tendsto_inv_atTop_zero.comp hn).mul_const |B|
  obtain ⟨τ,hτ,hτ',hgap⟩ := threshold hε hD he T
  have hlim₁ := scaled_bound_small (nG := id) hn (κ := κ) (u := 3*l-ρ) (by linarith) hC₁
    (ENNReal.ofReal_ne_top (r := T)) hτ
  have hlim₀ := scaled_bound_small (nG := id) hn (κ := κ) (u := -γ)
    (by linarith) hC ENNReal.one_ne_top one_ne_zero
  have hlim := hlim₀.add hlim₁
  simp only [id,zero_add,one_mul,div_one] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hsu,hgap,eventually_ge_atTop N₀,eventually_gt_atTop 0]
    with N hN hgN hn₀ hnN
  obtain ⟨Ψ,Y,S,acc,hΨ,hsurv,hS,hY,hsc,hlaw⟩ := hN
  have hTC' := hTC N hn₀ Ψ hΨ
  have ht' (t) (ht : t ∈ Icc (0:ℝ) T) : t ∈ Icc (0:ℝ) Tst :=
    ⟨ht.1,ht.2.trans hTT.le⟩
  have hh (t) (ht : t ∈ Icc (0:ℝ) T) (i) := (hTC' i).1 t (ht' t ht)
  let : IsProbabilityMeasure (densMeas f) := ⟨by
    rw [densMeas,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact hbump.2.2.2.2.2.2⟩
  let : IsProbabilityMeasure (prodLaw f N) := by unfold prodLaw; infer_instance
  have hsize : (∑ i, ∏ k, singleSide N i k) = N := by simp
  have hder := hsurv
  obtain ⟨_,exc,_,_,_,_,hpath⟩ := hder
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  refine le_trans (measure_mono (show {Z : Config d N | ε ≤ avgPath s T Φ Z} ⊆
    Sᶜ ∪ {x | x ∈ S ∧ ε ≤ repError N (singleSide N) T Φ (fun t => Y t x)} from ?_))
    ((measure_union_le _ _).trans (add_le_add hsc ?_))
  · intro x hx
    by_cases h : x ∈ S
    · exact Or.inr ⟨h,le_trans hx (survivor_error hs hsurv h (Φ := Φ)).le⟩
    exact Or.inl h
  refine h₁ l N N (singleSide N) Ψ (prodLaw f N) Y S acc (e N) τ ε hnN hsize
    (by unfold e; positivity) hτ hτ' hgN ?_ hY ?_
    (fun t ht i => (hh t ht i).2.2.1)
    (fun t ht i y => ((hh t ht i).2.1 y).trans (le_abs_self _))
    (fun t ht i y hy => (norm_snd_le y).trans ((hh t ht i).1 y hy).2)
    (fun t ht i y hy => ⟨((hh t ht i).1 y hy).1,fun j => Fin.elim0 j⟩)
    ?_ hlaw (fun x hx => (hpath x hx).2.1) ?_
  · intro j p hp'
    have htr := (LemEstTransport.compFlow_transport (by omega : 1 ≤ d) hs (by linarith)
      hbump hζ hΨ j (ht' p.1 hp'.1) p.2).continuousWithinAt
    exact htr.mono (prod_mono (Icc_subset_Icc_right hTT.le) subset_rfl)
  · obtain ⟨_,_,hreg⟩ := hΨ.regular
    exact fun t ht j => (hreg j t (ht' t ht)).1.continuous.measurable
  · intro i
    rw [weight_single,mul_inv_cancel₀ (by positivity : (N:ℝ) ≠ 0)]
  · intro x hx i t ht
    have hν (j) := ((hTC' j).2 Φ hΦ t ht).2 rfl
    rw [(hpath x hx).2.2.1 i t ht]
    exact single_acceleration_bound hnN (singleSide N) exc (Y t x) i Ψ t hν (hB t ht)

end SingleScaled

section SingleLift
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneA.ThClass
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Pro.Class KineticRiesz.Pro.ThMain
variable {d q N k n : ℕ} {s T S c : ℝ} {hq : 2*q ≤ d} {h f : Phase d → ℝ}
variable {Φ : ℝ → Phase d → Phase d}

open KineticRiesz.Impl.LaneA.ThClassStab KineticRiesz.Impl.LaneA.ThClassPathMeas
variable {h0 : 2*0 ≤ d} {Tst : ℝ} {ζ : Pos d → ℝ}

open KineticRiesz.Impl.LaneG.Failure
variable {θ κ : ℝ} {Ξ : (N : ℕ) → Measure (DataSp d 0 N (singleSide N))}

theorem single_lift (hA : AdmData h0 θ id singleSide Ξ)
    (hf : IsProbDensity f) (hL : LikeCond f κ id singleSide Ξ) :
    ∃ r : ℕ → ℝ≥0∞, Tendsto r atTop (𝓝 0) ∧ ∀ N,
      IsProbabilityMeasure (arrayLaw h0 N (Ξ N)) ∧ IsSymmetric (arrayLaw h0 N (Ξ N)) ∧
      ∀ U, MeasurableSet U →
      arrayLaw h0 N (Ξ N) U ≤ r N + (N:ℝ≥0∞)^κ * prodLaw f N U := by
  obtain ⟨M,hM,hw,hm⟩ := hL
  refine ⟨fun N => 1 - M N univ,?_,?_⟩
  · simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) hm (Or.inl ENNReal.one_ne_top)
  intro N
  let : IsProbabilityMeasure (Ξ N) := hA.1 N
  let : IsProbabilityMeasure ((Ξ N).map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  let e : Fin N ≃ Vertex (singleSide N) :=
    ⟨fun i => ⟨i,fun i => Fin.elim0 i⟩,Sigma.fst,fun _ => rfl,by
      rintro ⟨i,a⟩
      have ha : ((fun i => Fin.elim0 i) : GridIdx (singleSide N i)) = a := by funext b; exact Fin.elim0 b
      exact congrArg (Sigma.mk i) ha⟩
  have he : (Ξ N).map (labelled h0 e) = (Ξ N).map Prod.fst := by
    refine Measure.map_congr ?_
    filter_upwards [hA.2.2.2 rfl N] with ξ hξ
    funext i
    simp [labelled,e,arrayMap,hξ.1,hξ.2,phaseRotation,rotate_single]
  rw [array_symm e,he]
  refine ⟨isProbabilityMeasure_symmLaw _,isSymmetric_symmLaw _,?_⟩
  intro U hU
  rw [symmLaw_apply _ hU]
  let D := 1 - M N univ + (N:ℝ≥0∞)^κ * prodLaw f N U
  have hh (σ : Equiv.Perm (Fin N)) :
      (Ξ N).map Prod.fst ((fun Z : Config d N => Z ∘ σ) ⁻¹' U) ≤ D := by
    have hu := measure_le_sublaw (hM N) (hw N) (measurable_comp_perm σ hU)
    have hx : prodLaw f N ((fun Z : Config d N => Z ∘ σ) ⁻¹' U) = prodLaw f N U := by
      rw [← Measure.map_apply (measurable_comp_perm σ) hU,prod_symm N hf σ]
    rw [measure_univ] at hu
    exact hu.trans (le_of_eq (congrArg (fun a => 1 - M N univ + (N:ℝ≥0∞)^κ * a) hx))
  refine (mul_le_mul_right (Finset.sum_le_sum (fun σ _ => hh σ)) _).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc,
    ENNReal.inv_mul_cancel (by simp [Fintype.card_ne_zero]) (ENNReal.natCast_ne_top _),one_mul]

end SingleLift

section Control
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneA.ThClass
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Pro.Class KineticRiesz.Pro.ThMain
variable {d q N k n : ℕ} {s T S c : ℝ} {hq : 2*q ≤ d} {h f : Phase d → ℝ}
variable {Φ : ℝ → Phase d → Phase d}

open KineticRiesz.Impl.LaneA.ThClassStab KineticRiesz.Impl.LaneA.ThClassPathMeas
variable {h0 : 2*0 ≤ d} {Tst : ℝ} {ζ : Pos d → ℝ}
theorem single_control (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < (d:ℝ)-1)
    (horb : orbitExcess d 0 s < 1/4)
    (hbump : BumpWith 0 h0 c h f) (hT : 0 < T) (hΦ : IsRieszCharSol s f T Φ)
    (hTT : T < Tst) (hTst : ENNReal.ofReal Tst < rieszTMax s f)
    (hζ : IsCompCutoff s 0 h0 f Tst ζ)
    (hstop : ∃ K : Set (Pos d), ∃ δ : ℝ, IsCompact K ∧ 0 < δ ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ l γ : ℝ, 0 < l ∧ 3*l < ρ ∧ 0 < γ ∧
        SurvivalBound s h0 (1/2) 3 2 (3/2) K δ T Tst f ζ id (fun n => n^4) singleSide l γ) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
      ∀ (θ : ℝ) (Ξ : (N : ℕ) → Measure (DataSp d 0 N (singleSide N))),
      AdmData h0 θ id singleSide Ξ → LikeCond f κ id singleSide Ξ →
      (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N => arrayLaw h0 N (Ξ N) {Z | ε ≤ avgError s T Φ Z})
        atTop (𝓝 0)) ∧
      TVGrowing (fun N => N) (fun _ => odeField s 1) T (fun N => arrayLaw h0 N (Ξ N))
        (fun t => pushDensity f Φ t) := by
  obtain ⟨W,hW,hscaled⟩ := single_scaled hd hs hsd horb hbump hT hΦ hTT hTst hζ hstop
  have hb : BumpForm 0 h0 f := ⟨c,h,hbump⟩
  obtain ⟨hf,hfc,hfs⟩ := bump_props hb
  obtain ⟨Φ',hΦ'⟩ := Impl.LaneE.TMax.exists_of_lt_rieszTMax hTst
  have he := LaneA.rieszCharSol_eqOn_of_bump hd hs hsd hbump hΦ
    (LaneA.rieszCharSol_mono hΦ' hTT.le)
  obtain ⟨N₀,hEq⟩ := LemEstCloseQ0.compDens_eq_push_of_q_eq_zero hd hs hsd rfl hbump
    hTst (hT.le.trans hTT.le) hΦ' hζ 4 0 (1/2) id singleSide
      (fun _ => ⟨_,singleFamily⟩) (fun _ _ => rfl)
  obtain ⟨K,δ,_,_,hstop⟩ := hstop
  obtain ⟨l,γ,hl,hl',hγ,Csp,C,hC,hstop⟩ := hstop (1/2) (by norm_num)
  let r := fun N : ℕ => (N:ℝ≥0∞)^(-γ)*C
  have hgood : ∀ᶠ N in atTop, ∃ (Y : ℝ → Config d N → Config d N)
      (S : Set (Config d N)) (acc : ℝ → Config d N → Fin N → Pos d),
      survivors s h0 (1/2) 3 2 (3/2) K δ T Csp N (N^4) (singleSide N) Y S acc ∧
      MeasurableSet S ∧ Measurable (fun p : Config d N × ℝ => Y p.2 p.1) ∧
      prodLaw f N Sᶜ ≤ r N ∧ ∀ t : Icc (0:ℝ) T, ((prodLaw f N).restrict S).map (Y t) ≤
        (N:ℝ≥0∞)^(3*l) • Measure.pi (fun _ : Fin N => pushDensity f Φ t) := by
    filter_upwards [hstop,eventually_ge_atTop N₀] with N hN hn
    obtain ⟨Ψ,Y,S,acc,hΨ,hy,hS,hY,hr,hdom⟩ := hN
    refine ⟨Y,S,acc,hy,hS,hY,hr,fun t => ?_⟩
    refine le_trans (hdom t t.2) ?_
    have ht : (t:ℝ) ∈ Icc (0:ℝ) Tst := ⟨t.2.1,t.2.2.trans hTT.le⟩
    have hEq' (i) : densMeas (compDens f Ψ i t) = pushDensity f Φ t := by
      rw [hEq N hn Ψ hΨ i t ht,pushDensity,pushDensity,he t t.2]
    simp only [hEq']
    exact le_rfl

  obtain ⟨κ,hκ,hκ'⟩ := exists_between (lt_min hW (lt_min hγ (show (0:ℝ) < 1/2 from by norm_num)))
  obtain ⟨hw,hg⟩ := lt_min_iff.mp hκ'
  obtain ⟨hg,hhalf⟩ := lt_min_iff.mp hg
  refine ⟨κ,hκ,by linarith,?_⟩
  intro θ Ξ hA hL
  obtain ⟨ρ,hρ,hdom⟩ := single_lift hA hf hL
  constructor
  · intro ε hε
    have hb := hρ.add (hscaled κ hκ hw ε hε)
    rw [zero_add] at hb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le)
      (fun N => (hdom N).2.2 _ (measurableSet_le measurable_const (measurable_avgError hs hΦ)))
  intro k hk hlim ε hε
  have hrate : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt
      (8 * ((k n:ℝ) * Real.log n / n)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hlim.const_mul 8).sqrt
  have hr : Tendsto (fun n : ℕ => (n:ℝ≥0∞)^(κ + -γ)*C) atTop (𝓝 0) :=
    power_small (nG:=id) tendsto_natCast_atTop_atTop (by linarith) hC
  have htot := (hρ.add hr).add hrate
  rw [zero_add,zero_add] at htot
  have htotal := htot.add htot
  rw [zero_add] at htotal
  simp_rw [←two_mul] at htotal
  have := restore_densMeas_isProb hf
  filter_upwards [eventually_ge_atTop 2,hgood,htotal.eventually_lt_const hε] with N hN hgoodN hεN hkN t
  obtain ⟨Y,S,acc,hy,hS,hY,hb,hdomY⟩ := hgoodN
  obtain ⟨hp,hsym,hdomN⟩ := hdom N
  have hm : Measurable (fun Z : Config d N => particlePath (odeField s 1) T Z t) :=
    ContinuousMap.measurable_iff_eval.1 (measurable_particlePathC_ode hs T) t
  have : IsProbabilityMeasure (prodLaw f N) := by unfold prodLaw; infer_instance
  have : IsProbabilityMeasure (lawAt (odeField s 1) T (arrayLaw h0 N (Ξ N)) t) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hp
  have := push_prob hf hΦ.flow_continuous t
  have hs' : IsSymmetric (lawAt (odeField s 1) T (arrayLaw h0 N (Ξ N)) t) :=
    lawAt_isSymmetric (pairField_equivariant (1/N) (rieszForce s)) T hsym t hm.aemeasurable
  refine (finite_tv hN (hk N) hkN _ hs' _ (r := ρ N + (N:ℝ≥0∞)^(κ + -γ)*C) ?_).trans hεN.le
  intro U hU
  have hu := (ThMain.survivor_law hs hy hS hY (hdomY t) U hU).trans (add_le_add hb le_rfl)
  have hdom' : lawAt (odeField s 1) T (arrayLaw h0 N (Ξ N)) t U ≤
      ρ N + (N:ℝ≥0∞)^κ * lawAt (odeField s 1) T (prodLaw f N) t U := by
    unfold lawAt
    rw [Measure.map_apply hm hU,Measure.map_apply hm hU]
    exact hdomN _ (hm hU)
  have hN1 : 1 ≤ (N:ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN' := ne_of_gt (zero_lt_one.trans_le hN1)
  refine (hdom'.trans (add_le_add le_rfl (mul_le_mul_right hu _))).trans ?_
  unfold r
  rw [Measure.smul_apply,smul_eq_mul,mul_add,←add_assoc,←mul_assoc,←mul_assoc,←ENNReal.rpow_add _ _ hN' (ENNReal.natCast_ne_top _),
    ←ENNReal.rpow_add _ _ hN' (ENNReal.natCast_ne_top _)]
  refine add_le_add le_rfl (mul_le_mul_left ?_ _)
  exact (ENNReal.rpow_le_rpow_of_exponent_le hN1 (show κ + 3*l ≤ 1 by linarith)).trans_eq
    (ENNReal.rpow_one _)

end Control

section Empirical
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneA.ThClass
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Pro.Class KineticRiesz.Pro.ThMain
variable {d q N k n : ℕ} {s T S c : ℝ} {hq : 2*q ≤ d} {h f : Phase d → ℝ}
variable {Φ : ℝ → Phase d → Phase d}

open KineticRiesz.Impl.LaneA.ThClassStab KineticRiesz.Impl.LaneA.ThClassPathMeas
variable {h0 : 2*0 ≤ d} {Tst : ℝ} {ζ : Pos d → ℝ}

open KineticRiesz.Impl.LaneE.X5a
variable {sd : Fin n → Fin q → ℕ} {β η lam θ κ : ℝ}
variable {nG m : ℕ → ℕ} {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
variable {Ξ : (N : ℕ) → Measure (DataSp d q (nG N) (side N))}

theorem rotate_integral (hb : BumpWith q hq c h f) (α : Fin q → ℝ) (ψ : Phase d → ℝ) :
    ∫ z, ψ (phaseRotation q hq α z) ∂densMeas f = ∫ z, ψ z ∂densMeas f := by
  have hm : Measurable (fun z => ENNReal.ofReal (f z)) :=
    (bump_contDiff hb (n:=0)).continuous.measurable.ennreal_ofReal
  have ht : ∀ᵐ z ∂volume, ENNReal.ofReal (f z) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [densMeas,integral_withDensity_eq_integral_toReal_smul hm ht,
    integral_withDensity_eq_integral_toReal_smul hm ht]
  have he := (measurePreserving_rotME q hq α).integral_comp'
    (fun z => (ENNReal.ofReal (f z)).toReal • ψ z)
  simp only [rotME_apply,bump_invariant hb] at he
  exact he

def empirical (hq : 2*q ≤ d) (N : ℕ) (sd : Fin n → Fin q → ℕ) (ψ : Phase d → ℝ)
    (Z : Config d n) : ℝ :=
  (N : ℝ)⁻¹ * ∑ a : Vertex sd, ψ (phaseRotation q hq (gridAngle a.2) (Z a.1))

theorem grid_deviation (hb : BumpWith q hq c h f) {ψ : Phase d → ℝ} (hψ : Measurable ψ)
    {B C ε : ℝ} (hB : 0 < B) (hbnd : ∀ x, |ψ x| ≤ B) (hC : 0 < C)
    (hε : 0 < ε) (hn : 0 < (n:ℝ)) (hw : ∀ i, (n:ℝ) * gridWeight N sd i ≤ C)
    (hsum : ∑ i, gridWeight N sd i = 1) :
    prodLaw f n {Z | ε ≤ |empirical hq N sd ψ Z - ∫ x, ψ x ∂densMeas f|} ≤
      ENNReal.ofReal ((n:ℝ)⁻¹ * ((C*B)^2 / ε^2)) := by
  obtain ⟨hf,_,_⟩ := bump_props (show BumpForm q hq f from ⟨c,h,hb⟩)
  have := restore_densMeas_isProb hf
  let D := C*B
  have hD : 0 < D := mul_pos hC hB
  let g (i : Fin n) (α : GridIdx (sd i)) (x : Phase d) := ψ (phaseRotation q hq (gridAngle α) x)
  let v (i : Fin n) (x : Phase d) := (N:ℝ)⁻¹ * ∑ α, g i α x
  let G (i : Fin n) (x : Phase d) := (n:ℝ) * v i x / D
  have hm (i α) : Measurable (g i α) :=
    hψ.comp (LemEst.phRot q hq (gridAngle α)).continuous.measurable
  have hgm (i) : Measurable (G i) :=
    (measurable_const.mul (measurable_const.mul
      (Finset.measurable_fun_sum _ fun α _ => hm i α))).div_const _
  have hgb (i x) : |G i x| ≤ 1 := by
    have hv : |v i x| ≤ gridWeight N sd i * B := by
      unfold v
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)⁻¹)]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (g:=fun _ => B) (fun α _ => hbnd _))) (by positivity)).trans ?_
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,gridWeight]
      exact le_of_eq (by ring)
    unfold G
    rw [abs_div,abs_of_pos hD,abs_mul,abs_of_pos hn,div_le_iff₀ hD,one_mul]
    refine (mul_le_mul_of_nonneg_left hv hn.le).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw i) hB.le
  have hi (i α) : Integrable (g i α) (densMeas f) :=
    Integrable.of_bound (hm i α).aestronglyMeasurable B (ae_of_all _ fun _ => hbnd _)
  have he (i) : D / (n:ℝ) * (∫ z, G i z ∂densMeas f) =
      gridWeight N sd i * (∫ x, ψ x ∂densMeas f) := by
    unfold G v
    rw [integral_div,integral_const_mul,integral_const_mul,
      integral_finsetSum _ (fun α _ => hi i α)]
    have eq (α) : ∫ z, g i α z ∂densMeas f = ∫ z, ψ z ∂densMeas f := rotate_integral hb _ _
    simp only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,gridWeight]
    field_simp
  have he' : ∑ i, D / (n:ℝ) * (∫ z, G i z ∂densMeas f) = ∫ x, ψ x ∂densMeas f := by
    simp_rw [he]
    rw [←Finset.sum_mul,hsum,one_mul]
  have hx (Z : Config d n) : ∑ i, D / (n:ℝ) * G i (Z i) = empirical hq N sd ψ Z := by
    simp only [empirical,Vertex,Fintype.sum_sigma,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold G v g
    rw [←Finset.mul_sum]
    field_simp
  have ht := pi_chebyshev (densMeas f) G hgm hgb (fun _ => D / (n:ℝ)) hε
  simp_rw [hx,he'] at ht
  refine ht.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold D
  exact le_of_eq (by field_simp)


def repBad (hq : 2*q ≤ d) (N : ℕ) (sd : Fin n → Fin q → ℕ) (f ψ : Phase d → ℝ)
    (ε : ℝ) : Set (Config d n) :=
  {Z | ¬ ∀ i, f (Z i) ≠ 0} ∪ {Z | ε ≤ |empirical hq N sd ψ Z - ∫ x, ψ x ∂densMeas f|}

theorem rep_small (hb : BumpWith q hq c h f) {ψ : Phase d → ℝ} (hψ : Measurable ψ)
    {B ε : ℝ} (hB : 0 < B) (hbnd : ∀ x, |ψ x| ≤ B) (hε : 0 < ε)
    (hη : η < 1) (hlam : lam ≤ β / 2) (hG : IsGridFamily q β η lam nG m side)
    (h0' : q = 0 → ∀ N, nG N = N) (hn : Tendsto (fun N => (nG N:ℝ)) atTop atTop)
    (hA : AdmData hq θ nG side Ξ) (hL : LikeCond f κ nG side Ξ) (hκ : κ < 1) :
    Tendsto (fun N => (Ξ N).map Prod.fst (repBad hq N (side N) f ψ ε)) atTop (𝓝 0) := by
  obtain ⟨C,N₀,hw⟩ := nGridWeight_bound q β η lam hη hlam nG m side hG
  obtain ⟨hf,hfc,_⟩ := bump_props (show BumpForm q hq f from ⟨c,h,hb⟩)
  have := restore_densMeas_isProb hf
  have hs := LemEstCloseEv.gridWeight_sum_ev (fun _ => ⟨m,hG⟩) h0'
  have he : ∀ᵐ x ∂densMeas f, f x ≠ 0 := by
    refine (ae_withDensity_iff hfc.continuous.measurable.ennreal_ofReal).mpr ?_
    exact ae_of_all _ fun x hx he => hx (by rw [he,ENNReal.ofReal_zero])
  apply sublaw_outer hA.1 hL
  let D := |C|+1
  have hD : 0 < D := by unfold D; positivity
  have hr := power_small hn (show κ + (-1:ℝ) < 0 by linarith)
    (ENNReal.ofReal_ne_top (r := (D*B)^2/ε^2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hs,hn.eventually (eventually_gt_atTop 0),eventually_ge_atTop N₀] with N hsum hN hN₀
  have hgood : ∀ᵐ Z ∂prodLaw f (nG N), ∀ i, f (Z i) ≠ 0 :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin (nG N) => densMeas f) i).quasiMeasurePreserving.ae he
  have hub := grid_deviation hb hψ hB hbnd hD hε hN
    (fun i => ((hw N hN₀ i).2.trans (le_abs_self _)).trans (le_add_of_nonneg_right zero_le_one))
    hsum
  have hv : prodLaw f (nG N) (repBad hq N (side N) f ψ ε) ≤
      ENNReal.ofReal ((nG N:ℝ)⁻¹ * ((D*B)^2/ε^2)) := by
    refine (measure_union_le _ _).trans ?_
    rw [ae_iff.mp hgood,zero_add]
    exact hub
  refine (mul_le_mul_right hv _).trans ?_
  have hN0 : (nG N:ℝ≥0∞) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos hN,ENNReal.ofReal_natCast,
      ENNReal.rpow_add _ _ hN0 (ENNReal.natCast_ne_top _),ENNReal.rpow_neg,
      ENNReal.rpow_one,mul_assoc]

end Empirical

section Noise
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneA.ThClass
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Pro.Class KineticRiesz.Pro.ThMain
variable {d q N k n : ℕ} {s T S c : ℝ} {hq : 2*q ≤ d} {h f : Phase d → ℝ}
variable {Φ : ℝ → Phase d → Phase d}

open KineticRiesz.Impl.LaneA.ThClassStab KineticRiesz.Impl.LaneA.ThClassPathMeas
variable {h0 : 2*0 ≤ d} {Tst : ℝ} {ζ : Pos d → ℝ}

open KineticRiesz.Impl.LaneE.X5a
variable {sd : Fin n → Fin q → ℕ} {β η lam θ κ : ℝ}
variable {nG m : ℕ → ℕ} {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
variable {Ξ : (N : ℕ) → Measure (DataSp d q (nG N) (side N))}

open KineticRiesz.Impl.LaneA.ThClassSubmult
variable {L ε : ℝ} {γ : Phase d → Trace d T}

theorem rotated_noise (hq : 2*q ≤ d) (ξ : DataSp d q n sd) (hN : NoiseOK θ ξ.2.1 ξ.2.2)
    (hS : ∀ i l, 0 < sd i l) (a : Vertex sd) :
    dist (arrayMap hq ξ a) (phaseRotation q hq (gridAngle a.2) (ξ.1 a.1)) ≤
      Real.exp (-(n:ℝ)^θ) := by
  have hi : ∀ i, anorm 1 1 (ξ.2.1 i) + anorm 1 0 (ξ.2.2 i) ≤ Real.exp (-(n : ℝ) ^ θ) := by
    intro i
    refine le_trans (le_of_eq ?_) (hN i)
    simp only [anorm, one_mul, pow_one, pow_zero, mul_one, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  let y := ξ.2.1 a.1 a.2
  let v := ξ.2.2 a.1 a.2
  let U := LemEst.phRot q hq (gridAngle a.2)
  change dist (U (ξ.1 a.1 + (y,v))) (U (ξ.1 a.1)) ≤ _
  rw [U.isometry.dist_eq,dist_eq_norm,add_sub_cancel_left,Prod.norm_def]
  refine (max_le ?_ ?_).trans (hi a.1)
  · exact ((norm_le_anorm (hS a.1) zero_le_one _ a.2).trans
      (anorm_mono 1 (Nat.zero_le 1) _)).trans (le_add_of_nonneg_right (anorm_nonneg _ _ _))
  · exact (norm_le_anorm (hS a.1) zero_le_one _ a.2).trans
      (le_add_of_nonneg_left (anorm_nonneg _ _ _))

theorem test_control (hγ : Continuous γ) (hf : HasCompactSupport f)
    (φ : BoundedContinuousFunction (Trace d T) ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ z, f z ≠ 0 → ∀ x, |φ x - φ (γ z)| ≤ ε + D * dist x (γ z) := by
  have hc : IsCompact (γ '' tsupport f) := (show IsCompact (tsupport f) from hf).image hγ
  obtain ⟨r,hr,hm⟩ := Metric.uniformity_basis_dist.mem_iff.mp
    (hc.uniformContinuousAt_of_continuousAt φ (fun _ _ => φ.continuous.continuousAt)
      (Metric.dist_mem_uniformity hε))
  let D := (2*‖φ‖+1)/r
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  intro z hz x
  by_cases hlt : dist x (γ z) < r
  · have h₁ : dist (γ z) x < r := by rwa [dist_comm]
    have h₂ : dist (φ (γ z)) (φ x) < ε :=
      hm (show (γ z,x) ∈ {p | dist p.1 p.2 < r} from h₁)
        ⟨z,subset_tsupport f hz,rfl⟩
    rw [dist_comm,Real.dist_eq] at h₂
    exact h₂.le.trans (le_add_of_nonneg_right (by positivity))
  · have hm' := mul_le_mul_of_nonneg_left (le_of_not_gt hlt) hD.le
    have he : D * r = 2 * ‖φ‖ + 1 := div_mul_cancel₀ _ hr.ne'
    have hb := (abs_sub (φ x) (φ (γ z))).trans
      (add_le_add (φ.norm_coe_le_norm x) (φ.norm_coe_le_norm (γ z)))
    linarith

theorem avg_real (s : ℝ) (hΦ : IsRieszCharSol s f T Φ) (Z : Config d N) (hN : 0 < N) :
    ENNReal.ofReal ((N:ℝ)⁻¹ * ∑ i, dist (pathOf (odeField s 1) T Z i)
      (charPathOf hΦ.flow_continuous (Z i))) = avgError s T Φ Z := by
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
  simp_rw [←edist_dist,ContinuousMap.edist_eq_iSup]
  rfl

end Noise

section PathBound
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneA.ThClass
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Pro.Class KineticRiesz.Pro.ThMain
variable {d q N k n : ℕ} {s T S c : ℝ} {hq : 2*q ≤ d} {h f : Phase d → ℝ}
variable {Φ : ℝ → Phase d → Phase d}

open KineticRiesz.Impl.LaneA.ThClassStab KineticRiesz.Impl.LaneA.ThClassPathMeas
variable {h0 : 2*0 ≤ d} {Tst : ℝ} {ζ : Pos d → ℝ}

open KineticRiesz.Impl.LaneE.X5a
variable {sd : Fin n → Fin q → ℕ} {β η lam θ κ : ℝ}
variable {nG m : ℕ → ℕ} {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
variable {Ξ : (N : ℕ) → Measure (DataSp d q (nG N) (side N))}

open KineticRiesz.Impl.LaneA.ThClassSubmult
variable {L ε : ℝ} {γ : Phase d → Trace d T}

theorem path_bound (hΦ : IsRieszCharSol s f T Φ) (hb : BumpWith q hq c h f)
    (φ : BoundedContinuousFunction (Trace d T) ℝ)
    (hL : 0 ≤ L) (hlip : ∀ z w, dist (charPathOf hΦ.flow_continuous z)
      (charPathOf hΦ.flow_continuous w) ≤ L * dist z w)
    (D : ℝ) (hD : 0 < D) (hε : 0 < ε)
    (htest : ∀ z, f z ≠ 0 → ∀ x, |φ x - φ (charPathOf hΦ.flow_continuous z)| ≤
      ε / 4 + D * dist x (charPathOf hΦ.flow_continuous z))
    (hN : 0 < N) (hS : ∀ i l, 0 < sd i l)
    (hsmall : L * Real.exp (-(n:ℝ)^θ) ≤ ε/(8*D))
    (ξ : DataSp d q n sd) (hnoise : NoiseOK θ ξ.2.1 ξ.2.2)
    (hgood : ξ.1 ∉ repBad hq N sd f (fun z => φ (charPathOf hΦ.flow_continuous z)) (ε/2))
    (e : Fin N ≃ Vertex sd)
    (htrack : avgError s T Φ (labelled hq e ξ) < ENNReal.ofReal (ε/(8*D))) :
    |(N:ℝ)⁻¹ * ∑ i, φ (pathOf (odeField s 1) T (labelled hq e ξ) i) -
      ∫ z, φ (charPathOf hΦ.flow_continuous z) ∂densMeas f| ≤ ε := by
  let g := charPathOf hΦ.flow_continuous
  let Z := labelled hq e ξ
  let u (i) := pathOf (odeField s 1) T Z i
  let a (i : Fin N) := phaseRotation q hq (gridAngle (e i).2) (ξ.1 (e i).1)
  let r := ε/(8*D)
  let w (i : Fin N) := dist (u i) (g (Z i))
  have hr : 0 < r := by unfold r; positivity
  have hw : (N:ℝ)⁻¹ * ∑ i, w i < r := by
    apply lt_of_not_ge
    intro hh
    rw [← avg_real s hΦ _ hN] at htrack
    exact (not_le_of_gt htrack) (ENNReal.ofReal_le_ofReal hh)
  have hclean : ∀ i, f (ξ.1 i) ≠ 0 := by_contra fun h' => hgood (Or.inl h')
  have hdev : |(N:ℝ)⁻¹ * ∑ i, φ (g (a i)) - ∫ z, φ (g z) ∂densMeas f| < ε/2 := by
    have he : (N:ℝ)⁻¹ * ∑ i, φ (g (a i)) = empirical hq N sd (fun z => φ (g z)) ξ.1 :=
      congrArg (fun x => (N:ℝ)⁻¹*x) (Equiv.sum_comp e (fun a => φ (g
        (phaseRotation q hq (gridAngle a.2) (ξ.1 a.1)))))
    rw [he]
    exact lt_of_not_ge (fun h' => hgood (Or.inr h'))
  have hpt (i) : |φ (u i) - φ (g (a i))| ≤ ε/4 + D*(w i + r) := by
    have hfa : f (a i) ≠ 0 := by unfold a; rw [bump_invariant hb]; exact hclean _
    refine (htest _ hfa _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hD.le))
    exact (dist_triangle _ (g (Z i)) _).trans (add_le_add le_rfl ((hlip _ _).trans
      ((mul_le_mul_of_nonneg_left (rotated_noise hq ξ hnoise hS (e i)) hL).trans hsmall)))
  have hdif : |(N:ℝ)⁻¹ * ∑ i, φ (u i) - (N:ℝ)⁻¹ * ∑ i, φ (g (a i))| ≤ ε/2 := by
    rw [←mul_sub,←Finset.sum_sub_distrib,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)⁻¹)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun i _ => hpt i))) (by positivity)).trans ?_
    rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
    have hn : (N:ℝ) ≠ 0 := by positivity
    calc
      _ = ε/4 + D*((N:ℝ)⁻¹ * ∑ i, w i + r) := by field_simp
      _ ≤ ε/4 + D*(r+r) := add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add hw.le le_rfl) hD.le)
      _ = ε/2 := by unfold r; field_simp; ring
  exact (abs_sub_le _ _ _).trans ((add_le_add hdif hdev.le).trans_eq (add_halves ε))

end PathBound

section Paths
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneA.ThClass
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Pro.Class KineticRiesz.Pro.ThMain
variable {d q N k n : ℕ} {s T S c : ℝ} {hq : 2*q ≤ d} {h f : Phase d → ℝ}
variable {Φ : ℝ → Phase d → Phase d}

open KineticRiesz.Impl.LaneA.ThClassStab KineticRiesz.Impl.LaneA.ThClassPathMeas
variable {h0 : 2*0 ≤ d} {Tst : ℝ} {ζ : Pos d → ℝ}

open KineticRiesz.Impl.LaneE.X5a
variable {sd : Fin n → Fin q → ℕ} {β η lam θ κ : ℝ}
variable {nG m : ℕ → ℕ} {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
variable {Ξ : (N : ℕ) → Measure (DataSp d q (nG N) (side N))}

open KineticRiesz.Impl.LaneA.ThClassSubmult
variable {L ε : ℝ} {γ : Phase d → Trace d T}

theorem paths (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < (d:ℝ)-1)
    (hb : BumpWith q hq c h f) (hT : 0 < T) (hmax : ENNReal.ofReal T < rieszTMax s f)
    (hΦ : IsRieszCharSol s f T Φ) (hθ : 0 < θ) (hη : η < 1) (hlam : lam ≤ β / 2)
    (hG : IsGridFamily q β η lam nG m side)
    (h0' : q = 0 → ∀ N, nG N = N) (hn : Tendsto (fun N => (nG N:ℝ)) atTop atTop)
    (hA : AdmData hq θ nG side Ξ) (hL : LikeCond f κ nG side Ξ) (hκ : κ < 1)
    (htrack : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N => arrayLaw hq N (Ξ N)
      {Z | ε ≤ avgError s T Φ Z}) atTop (𝓝 0)) :
    EqPaths (fun N => N) (fun _ => odeField s 1) T (fun N => arrayLaw hq N (Ξ N))
      (densMeas f) (charPathOf hΦ.flow_continuous) := by
  obtain ⟨L,hL0,hl⟩ := reference_lipschitz hd hs hsd hb hT hmax hΦ
  let g := charPathOf hΦ.flow_continuous
  have hγ (z w) : dist (g z) (g w) ≤ L * dist z w := by
    apply (ContinuousMap.dist_le (by positivity : 0 ≤ L * dist z w)).mpr
    intro t
    rw [dist_eq_norm,dist_eq_norm]
    exact hl _ t.2 z w
  have hgc : Continuous g := (LipschitzWith.of_dist_le_mul (K := ⟨L,hL0⟩) hγ).continuous
  intro φ ε hε
  obtain ⟨D,hD,hctrl⟩ := test_control hgc (bump_hasCompactSupport hb) φ
    (show 0 < ε/4 by positivity)
  let r := ε/(8*D)
  have hr : 0 < r := by unfold r; positivity
  have he := htrack _ (ENNReal.ofReal_pos.mpr hr)
  have hbnd (x) : |φ (g x)| ≤ ‖φ‖+1 := (φ.norm_coe_le_norm _).trans
    (le_add_of_nonneg_right zero_le_one)
  have hrep := rep_small hb (φ.continuous.measurable.comp hgc.measurable)
    (by positivity) hbnd (half_pos hε) hη hlam hG h0' hn hA hL hκ
  have he' := he.add (hA.2.2.1.add hrep)
  rw [zero_add,zero_add] at he'
  have hne : Tendsto (fun N => -((nG N:ℝ)^θ)) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [((tendsto_rpow_atTop hθ).comp hn).eventually
      (eventually_ge_atTop (-b))] with N hN
    exact neg_le.mp hN
  have hl₀ := (Real.tendsto_exp_atBot.comp hne).const_mul L
  rw [mul_zero] at hl₀
  obtain ⟨_,hgr⟩ := hG.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he'
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hgr,hl₀.eventually_lt_const hr,eventually_gt_atTop 0] with N hgrN heN hN
  let E := repBad hq N (side N) f (fun z => φ (g z)) (ε/2)
  let B := {Z : Config d N | ε < |(N:ℝ)⁻¹ * ∑ i, φ (pathOf (odeField s 1) T Z i) -
      ∫ x, φ (g x) ∂densMeas f|}
  let A := {Z : Config d N | ENNReal.ofReal r ≤ avgError s T Φ Z}
  have hB : MeasurableSet B := measurableSet_lt measurable_const
    (((measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
      φ.continuous.measurable.comp (trace_meas hs T i))).sub measurable_const).abs)
  have hA' : MeasurableSet A := measurableSet_le measurable_const (measurable_avgError hs hΦ)
  refine (measure_mono (show B ⊆ A ∪ (B \ A) from fun z hz =>
    or_iff_not_imp_left.mpr (fun ha => ⟨hz,ha⟩))).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl ?_))
  refine (arrayLaw_le hq (Ξ N) (hB.diff hA')
    ({ξ | ¬ NoiseOK θ ξ.2.1 ξ.2.2} ∪ Prod.fst ⁻¹' E) ?_).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl
      (Measure.le_map_apply measurable_fst.aemeasurable _)))
  intro e ξ hx
  by_cases hnoise : NoiseOK θ ξ.2.1 ξ.2.2
  · exact Or.inr (by_contra fun hξ => (not_le_of_gt hx.1) (path_bound hΦ hb φ hL0 hγ
      D hD hε hctrl hN hgrN.1 heN.le ξ hnoise hξ e (lt_of_not_ge hx.2)))
  exact Or.inl hnoise

end Paths

section Restrict
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneA.ThClass
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Pro.Class KineticRiesz.Pro.ThMain
variable {d q N k n : ℕ} {s T S c : ℝ} {hq : 2*q ≤ d} {h f : Phase d → ℝ}
variable {Φ : ℝ → Phase d → Phase d}

open KineticRiesz.Impl.LaneA.ThClassStab KineticRiesz.Impl.LaneA.ThClassPathMeas
variable {h0 : 2*0 ≤ d} {Tst : ℝ} {ζ : Pos d → ℝ}

open KineticRiesz.Impl.LaneE.X5a
variable {sd : Fin n → Fin q → ℕ} {β η lam θ κ : ℝ}
variable {nG m : ℕ → ℕ} {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
variable {Ξ : (N : ℕ) → Measure (DataSp d q (nG N) (side N))}

open KineticRiesz.Impl.LaneA.ThClassSubmult
variable {L ε : ℝ} {γ : Phase d → Trace d T}

theorem paths_restrict (hs : 0 ≤ s) (hST : S ≤ T)
    (hΦ : IsRieszCharSol s f T Φ)
    {P : (N : ℕ) → Measure (Config d N)}
    (hp : EqPaths (fun N => N) (fun _ => odeField s 1) T P
      (densMeas f) (charPathOf hΦ.flow_continuous)) :
    EqPaths (fun N => N) (fun _ => odeField s 1) S P (densMeas f)
      (charPathOf (LaneA.rieszCharSol_mono hΦ hST).flow_continuous) := by
  intro φ ε hε
  let ι : C(Icc (0:ℝ) S,Icc (0:ℝ) T) :=
    ⟨fun t => ⟨t,t.2.1,t.2.2.trans hST⟩,by fun_prop⟩
  let ψ : BoundedContinuousFunction (Trace d T) ℝ :=
    { toFun := fun u => φ (u.comp ι)
      continuous_toFun := φ.continuous.comp (by fun_prop)
      map_bounded' := ⟨2 * ‖φ‖,fun u v => by
        rw [Real.dist_eq,two_mul]
        exact (abs_sub _ _).trans (add_le_add (φ.norm_coe_le_norm _) (φ.norm_coe_le_norm _))⟩ }
  have he (N) (Z : Config d N) (i : Fin N) :
      ψ (pathOf (odeField s 1) T Z i) = φ (pathOf (odeField s 1) S Z i) := by
    apply congrArg φ
    ext t : 1
    exact congrFun (particle_restrict hs hST Z t).symm i
  have h := hp ψ ε hε
  simp_rw [he] at h
  exact h

theorem growing_restrict (hs : 0 ≤ s) (hST : S ≤ T)
    {P : (N : ℕ) → Measure (Config d N)}
    (hp : TVGrowing (fun N => N) (fun _ => odeField s 1) T P (fun t => pushDensity f Φ t)) :
    TVGrowing (fun N => N) (fun _ => odeField s 1) S P (fun t => pushDensity f Φ t) := by
  intro k hk ht ε hε
  filter_upwards [hp k hk ht ε hε] with N hN hkn t
  simpa only [lawAt,particle_restrict hs hST] using hN hkn ⟨t,t.2.1,t.2.2.trans hST⟩

def GridConclusion (s : ℝ) (hq : 2*q ≤ d) (θ : ℝ)
    (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (f : Phase d → ℝ) (T : ℝ) (Φ : ℝ → Phase d → Phase d)
    (hΦ : IsRieszCharSol s f T Φ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ Ξ, AdmData hq θ nG side Ξ → LikeCond f δ nG side Ξ →
    EqPaths (fun N => N) (fun _ => odeField s 1) T (fun N => arrayLaw hq N (Ξ N))
      (densMeas f) (charPathOf hΦ.flow_continuous) ∧
    (q = 0 → TVGrowing (fun N => N) (fun _ => odeField s 1) T (fun N => arrayLaw hq N (Ξ N))
      (fun t => pushDensity f Φ t))

theorem conclusion_restrict (hs : 0 ≤ s) (hST : S ≤ T)
    (hΦ : IsRieszCharSol s f T Φ)
    (hp : GridConclusion s hq θ nG side f T Φ hΦ) :
    GridConclusion s hq θ nG side f S Φ (LaneA.rieszCharSol_mono hΦ hST) := by
  obtain ⟨δ,hδ,H⟩ := hp
  refine ⟨δ,hδ,?_⟩
  intro Ξ ha hl
  obtain ⟨hx,hy⟩ := H Ξ ha hl
  exact ⟨paths_restrict hs hST hΦ hx,fun h => growing_restrict hs hST (hy h)⟩

end Restrict

section Choice
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneA.ThClass
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Pro.Class KineticRiesz.Pro.ThMain
variable {d q N k n : ℕ} {s T S c : ℝ} {hq : 2*q ≤ d} {h f : Phase d → ℝ}
variable {Φ : ℝ → Phase d → Phase d}

open KineticRiesz.Impl.LaneA.ThClassStab KineticRiesz.Impl.LaneA.ThClassPathMeas
variable {h0 : 2*0 ≤ d} {Tst : ℝ} {ζ : Pos d → ℝ}

open KineticRiesz.Impl.LaneE.X5a
variable {sd : Fin n → Fin q → ℕ} {β η lam θ κ : ℝ}
variable {nG m : ℕ → ℕ} {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
variable {Ξ : (N : ℕ) → Measure (DataSp d q (nG N) (side N))}

open KineticRiesz.Impl.LaneA.ThClassSubmult
variable {L ε : ℝ} {γ : Phase d → Trace d T}

theorem singleton_choice (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < (d:ℝ)-1)
    (horb : orbitExcess d 0 s < 1/4) (hb : BumpWith 0 h0 c h f)
    (hT : 0 < T) (hmax : ENNReal.ofReal T < rieszTMax s f)
    (hΦ : IsRieszCharSol s f T Φ) :
    GridConclusion s h0 (3/4) id singleSide f T Φ hΦ := by
  obtain ⟨Tst,hTT,hTst,ζ,hζ⟩ := (Impl.LaneF.lem_est d 0 s hd hs hsd h0 hd
    horb (by omega) 4 0 (1/2) 3 2 (3/2) (2/3) (3/4) id singleSide (by omega)
    (fun _ _ => rfl) f c h hb T hmax).1
  have hstop := survival_bound_singleton hd hs hsd rfl (nG:=id) (fun _ => rfl)
    hd horb (by omega) (singlePowers hd) singleFamily hb hT.le hTT hTst hζ
  obtain ⟨κ,hκ,hκ1,H⟩ := single_control hd hs hsd horb hb hT hΦ hTT hTst hζ hstop
  refine ⟨κ,hκ,?_⟩
  intro Ξ ha hl
  obtain ⟨htr,htv⟩ := H (3/4) Ξ ha hl
  refine ⟨?_,fun _ => htv⟩
  exact paths hd hs hsd hb hT hmax hΦ (by norm_num : (0:ℝ) < 3/4)
    (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ)/2 ≤ 4/2) singleFamily
    (fun _ _ => rfl) tendsto_natCast_atTop_atTop ha hl hκ1 htr

theorem grid_choice {A A' A'' R : ℝ} (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < (d:ℝ)-1)
    (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4) (hq0 : 0 < q)
    (hextra : 0 < q → 4 ≤ d-q → ExtraCond (d-q) (orbitExcess d q s))
    (hP : PowersCond (d-q) q s (orbitExcess d q s) β η lam A A' A'' R θ)
    (hG : IsGridFamily q β η lam nG m side)
    (hb : BumpWith q hq c h f)
    (hT : 0 < T) (hmax : ENNReal.ofReal T < rieszTMax s f)
    (hΦ : IsRieszCharSol s f T Φ) :
    GridConclusion s hq θ nG side f T Φ hΦ := by
  obtain ⟨Tst,hTT,hTst,ζ,hζ⟩ := (LaneF.lem_est d q s hd hs hsd hq hp horb hextra
    β η lam A A' A'' R θ nG side (fun _ => ⟨hP,m,hG⟩) (fun hq' => absurd hq' hq0.ne')
    f c h hb T hmax).1
  obtain ⟨K,δ,hK,hδ,hstop⟩ :=
    survival_bound hd hs hsd hq0 hp horb hextra hP hG hb hT.le hTT hTst hζ
  obtain ⟨ρ,hρ,htrack⟩ := tracking_probability_of_stop hd hs hsd hp horb hq0 hP hG
    hK hδ hT hTT.le hTst hb hΦ hζ
  obtain ⟨l,γ,_,hl,hγ,hbound⟩ := hstop ρ hρ
  obtain ⟨κ,hκ,hκ'⟩ := exists_between (lt_min (lt_min (sub_pos.mpr hl) hγ) zero_lt_one)
  obtain ⟨h₁,hκ1⟩ := lt_min_iff.mp hκ'
  obtain ⟨hl',hγ'⟩ := lt_min_iff.mp h₁
  have hn := ThClassFbGrowth.tendsto_nG hG hP.1 hP.2.2.2.1
  have hθ : 0 < θ := lt_trans hP.2.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.2.1
  refine ⟨κ,hκ,?_⟩
  intro Ξ ha hlk
  refine ⟨?_,fun h' => absurd h' hq0.ne'⟩
  exact paths hd hs hsd hb hT hmax hΦ hθ hP.2.2.1 hP.2.2.2.2.1 hG
    (fun h' => absurd h' hq0.ne') hn ha hlk hκ1
    (htrack l κ γ (lt_sub_iff_add_lt.mp hl') hγ' hbound Ξ ha hlk)

end Choice

section Conclude
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneA.ThClass
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Pro.Class KineticRiesz.Pro.ThMain
variable {d q N k n : ℕ} {s T S c : ℝ} {hq : 2*q ≤ d} {h f : Phase d → ℝ}
variable {Φ : ℝ → Phase d → Phase d}

open KineticRiesz.Impl.LaneA.ThClassStab KineticRiesz.Impl.LaneA.ThClassPathMeas
variable {h0 : 2*0 ≤ d} {Tst : ℝ} {ζ : Pos d → ℝ}

open KineticRiesz.Impl.LaneE.X5a
variable {sd : Fin n → Fin q → ℕ} {β η lam θ κ : ℝ}
variable {nG m : ℕ → ℕ} {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
variable {Ξ : (N : ℕ) → Measure (DataSp d q (nG N) (side N))}

open KineticRiesz.Impl.LaneA.ThClassSubmult
variable {L ε : ℝ} {γ : Phase d → Trace d T}

theorem conclude (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1) (hq : 2*q ≤ d)
    (θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hn : Tendsto (fun N => (nG N:ℝ)) atTop atTop)
    (hc : ∀ (f : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ), BumpWith q hq c h f →
      ∀ T, 0 < T → ENNReal.ofReal T < rieszTMax s f →
      ∀ Φ (hΦ : IsRieszCharSol s f T Φ), GridConclusion s hq θ nG side f T Φ hΦ) :
    ∀ μ : Phase d → ℝ, BumpForm q hq μ →
      ∀ T : ℝ, ENNReal.ofReal T < rieszTMax s μ →
        ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s μ T Φ,
          (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s μ T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
          ∃ δ : ℝ, 0 < δ ∧
            (∀ Ξ, AdmData hq θ nG side Ξ → LikeCond μ δ nG side Ξ →
              (∀ N, AEMeasurable (particlePathC (odeField s 1) T) (arrayLaw hq N (Ξ N))) ∧
              EqPaths (fun N => N) (fun _ => odeField s 1) T (fun N => arrayLaw hq N (Ξ N))
                (densMeas μ) (charPathOf hΦ.flow_continuous)) ∧
            (∀ Ξ, AdmData hq θ nG side Ξ →
              Tendsto (fun N => InformationTheory.klDiv ((Ξ N).map Prod.fst)
                  (Measure.pi fun _ : Fin (nG N) => densMeas μ) / ENNReal.ofReal (Real.log (nG N)))
                atTop (𝓝 0) →
              (∀ N, AEMeasurable (particlePathC (odeField s 1) T) (arrayLaw hq N (Ξ N))) ∧
              EqPaths (fun N => N) (fun _ => odeField s 1) T (fun N => arrayLaw hq N (Ξ N))
                (densMeas μ) (charPathOf hΦ.flow_continuous)) ∧
            (q = 0 → ∀ Ξ, AdmData hq θ nG side Ξ →
              (∀ N, (Ξ N).map Prod.fst = Measure.pi fun _ : Fin (nG N) => densMeas μ) →
              (∀ N, AEMeasurable (particlePathC (odeField s 1) T) (arrayLaw hq N (Ξ N))) ∧
              EqPaths (fun N => N) (fun _ => odeField s 1) T (fun N => arrayLaw hq N (Ξ N))
                (densMeas μ) (charPathOf hΦ.flow_continuous) ∧
              TVGrowing (fun N => N) (fun _ => odeField s 1) T (fun N => arrayLaw hq N (Ξ N))
                (fun t => pushDensity μ Φ t)) ∧
            (q = 0 → ∀ Ξ, AdmData hq θ nG side Ξ → LikeCond μ δ nG side Ξ →
              (∀ N, AEMeasurable (particlePathC (odeField s 1) T) (arrayLaw hq N (Ξ N))) ∧
              TVGrowing (fun N => N) (fun _ => odeField s 1) T (fun N => arrayLaw hq N (Ξ N))
                (fun t => pushDensity μ Φ t)) := by
  rintro μ ⟨c,h,hb⟩ T hT
  obtain ⟨U,_,hTU,hU⟩ := ENNReal.lt_iff_exists_real_btwn.mp hT
  have hU0 := ENNReal.ofReal_pos.mp (lt_of_le_of_lt (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal T) hTU)
  have ht := (ENNReal.ofReal_lt_ofReal_iff hU0).mp hTU
  obtain ⟨Φ,hΦ⟩ := Impl.LaneE.TMax.exists_of_lt_rieszTMax hU
  have hΦT := LaneA.rieszCharSol_mono hΦ ht.le
  obtain ⟨δ,hδ,H⟩ := conclusion_restrict hs0 ht.le hΦ (hc μ c h hb U hU0 hU Φ hΦ)
  obtain ⟨hf,_,_⟩ := bump_props (show BumpForm q hq μ from ⟨c,h,hb⟩)
  have := restore_densMeas_isProb hf
  let Q := fun N => Measure.pi fun _ : Fin (nG N) => densMeas μ
  have hQ : ∀ N, IsProbabilityMeasure (Q N) := by intros; unfold Q; infer_instance
  have hm (Ξ : (N : ℕ) → Measure (DataSp d q (nG N) (side N))) (N) :
      AEMeasurable (particlePathC (odeField s 1) T) (arrayLaw hq N (Ξ N)) :=
    (measurable_particlePathC_ode hs0 T).aemeasurable
  have hrep (Ξ : (N : ℕ) → Measure (DataSp d q (nG N) (side N))) (ha : AdmData hq θ nG side Ξ)
      (N) : IsProbabilityMeasure ((Ξ N).map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr (ha.1 N)
  refine ⟨Φ,hΦT,fun _ h' => LaneA.rieszCharSol_eqOn_of_bump hd hs0 hs hb h' hΦT,
    δ,hδ,fun Ξ ha hl => ⟨hm Ξ,(H Ξ ha hl).1⟩,?_,?_,fun hz Ξ ha hl => ⟨hm Ξ,(H Ξ ha hl).2 hz⟩⟩
  · intro Ξ ha hkl
    have := hrep Ξ ha
    have hl : LikeCond μ δ nG side Ξ :=
      exists_sublaw_of_klDiv (fun N => (Ξ N).map Prod.fst) Q nG hn hkl hδ
    exact ⟨hm Ξ,(H Ξ ha hl).1⟩
  · intro hz Ξ ha heq
    have := hrep Ξ ha
    have hl : LikeCond μ δ nG side Ξ :=
      exists_sublaw_of_eq (fun N => (Ξ N).map Prod.fst) Q heq nG hn hδ
    exact ⟨hm Ξ,(H Ξ ha hl).1,(H Ξ ha hl).2 hz⟩

end Conclude

end KineticRiesz.Pro.TC
end

namespace KineticRiesz.Impl.LaneF
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.LaneF KineticRiesz.Pro.TC KineticRiesz.Pro.ThMain

theorem th_class (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s)) :
    ∃ (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ),
      (0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
        ∃ m, IsGridFamily q β η lam nG m side) ∧
      (q = 0 → ∀ N, nG N = N) ∧
      ∀ μ : Phase d → ℝ, BumpForm q hq μ →
      ∀ T : ℝ, ENNReal.ofReal T < rieszTMax s μ →
        ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s μ T Φ,
          (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s μ T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
          ∃ δ : ℝ, 0 < δ ∧
            (∀ Ξ, AdmData hq θ nG side Ξ → LikeCond μ δ nG side Ξ →
              (∀ N, AEMeasurable (particlePathC (odeField s 1) T) (arrayLaw hq N (Ξ N))) ∧
              EqPaths (fun N => N) (fun _ => odeField s 1) T (fun N => arrayLaw hq N (Ξ N))
                (densMeas μ) (charPathOf hΦ.flow_continuous)) ∧
            (∀ Ξ, AdmData hq θ nG side Ξ →
              Tendsto (fun N => InformationTheory.klDiv ((Ξ N).map Prod.fst)
                  (Measure.pi fun _ : Fin (nG N) => densMeas μ) / ENNReal.ofReal (Real.log (nG N)))
                atTop (𝓝 0) →
              (∀ N, AEMeasurable (particlePathC (odeField s 1) T) (arrayLaw hq N (Ξ N))) ∧
              EqPaths (fun N => N) (fun _ => odeField s 1) T (fun N => arrayLaw hq N (Ξ N))
                (densMeas μ) (charPathOf hΦ.flow_continuous)) ∧
            (q = 0 → ∀ Ξ, AdmData hq θ nG side Ξ →
              (∀ N, (Ξ N).map Prod.fst = Measure.pi fun _ : Fin (nG N) => densMeas μ) →
              (∀ N, AEMeasurable (particlePathC (odeField s 1) T) (arrayLaw hq N (Ξ N))) ∧
              EqPaths (fun N => N) (fun _ => odeField s 1) T (fun N => arrayLaw hq N (Ξ N))
                (densMeas μ) (charPathOf hΦ.flow_continuous) ∧
              TVGrowing (fun N => N) (fun _ => odeField s 1) T (fun N => arrayLaw hq N (Ξ N))
                (fun t => pushDensity μ Φ t)) ∧
            (q = 0 → ∀ Ξ, AdmData hq θ nG side Ξ → LikeCond μ δ nG side Ξ →
              (∀ N, AEMeasurable (particlePathC (odeField s 1) T) (arrayLaw hq N (Ξ N))) ∧
              TVGrowing (fun N => N) (fun _ => odeField s 1) T (fun N => arrayLaw hq N (Ξ N))
                (fun t => pushDensity μ Φ t)) :=
  by
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · refine ⟨4,0,1/2,3,2,3/2,2/3,3/4,id,singleSide,fun h => by omega,fun _ _ => rfl,?_⟩
      exact conclude hd hs0 hs hq (3/4) id singleSide tendsto_natCast_atTop_atTop
        (fun _ _ _ hb _ hT hmax _ hΦ => singleton_choice hd hs0 hs horb hb hT hmax hΦ)
    · obtain ⟨β,η,lam,A,A',A'',R,θ,hP,nG,m,side,hG⟩ :=
        KineticRiesz.LaneF.lem_powers d q s hd hs0 hs hq0 hq hp horb (hextra hq0)
      refine ⟨β,η,lam,A,A',A'',R,θ,nG,side,fun _ => ⟨hP,m,hG⟩,fun hz => absurd hz hq0.ne',?_⟩
      exact conclude hd hs0 hs hq θ nG side
        (KineticRiesz.Impl.LaneA.ThClassFbGrowth.tendsto_nG hG hP.1 hP.2.2.2.1)
        (fun _ _ _ hb _ hT hmax _ hΦ =>
          grid_choice hd hs0 hs hp horb hq0 hextra hP hG hb hT hmax hΦ)

end KineticRiesz.Impl.LaneF
