module
public import KineticRiesz.Pro.PrManyProcedurePlanRow
public import KineticRiesz.Pro.ClassPrepared

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory Set Filter Topology InformationTheory
open KineticRiesz.LaneF KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneA.ThClassFbGrowth KineticRiesz.Impl.LaneA.ThClassFbAsym
open scoped ENNReal NNReal

variable {d q : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ} {c s θ β η lam A A' A'' R : ℝ}
  {nG m : ℕ → ℕ} {sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ}

structure FamilyPlan (hq : 2*q ≤ d) (μ : Phase d → ℝ) (θ s : ℝ)
    (nG : ℕ → ℕ) (sd : (N : ℕ) → Fin (nG N) → Fin q → ℕ) where
  row : (N : ℕ) → Option (ProcedureRow hq μ θ N (sd N))
  C : ℝ
  γ : ℝ
  W : ℝ
  C_nonneg : 0 ≤ C
  γ_pos : 0 < γ
  W_nonneg : 0 ≤ W
  grids : ∀ᶠ N in atTop, (row N).isSome ∧
    (∀ i j, sd N i j ≤ N) ∧ ∀ i, (nG N:ℝ)*gridWeight N (sd N) i ≤ W
  energyScale : Tendsto (fun N => match row N with | none => 1 | some v => v.scale) atTop atTop
  rare : ∀ᶠ N in atTop, ∀ v, row N = some v →
    ((prodLaw μ (nG N)).prod (configMeas v.f)) (v.bad s) ≤ ENNReal.ofReal (C*(nG N:ℝ)^(-γ))

/-- Construct all choices before introducing Rsel. The common correction width
depends only on the deterministic own-grid modulus and a polynomial light-tail rate. -/
theorem make_family_plan (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hsd : s < (d:ℝ)-1)
    (hq0 : 0 < q) (hp : 2 ≤ d-q) (hb : BumpWith q hq c h μ)
    (hP : PowersCond (d-q) q s (orbitExcess d q s) β η lam A A' A'' R θ)
    (hG : IsGridFamily q β η lam nG m sd) :
    Nonempty (FamilyPlan hq μ θ s nG sd) := by
  classical
  obtain ⟨δ,L,hδ,hL,hbR⟩ := bump_compact_radii hq0 hb
  have hRδ : ∀ z : Phase d, μ z ≠ 0 → ‖z‖ ≤ L ∧ ∀ j, δ ≤ planeRadius q hq j z.1 := hbR
  have hμ : IsProbDensity μ := ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
  let p := 1+(2+s)⁻¹
  have hp0 : 1 < p := by
    unfold p
    have : 0 < (2+s)⁻¹ := inv_pos.2 (by linarith)
    linarith
  have hp1 : p ≤ 3/2 := by
    unfold p
    linarith only [inv_anti₀ (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ 2+s by linarith)]
  let C₀ := ∫⁻ z : Phase d × Phase d, ENNReal.ofReal (|rieszPotential s (z.1.1-z.2.1)|^p)
    ∂((densMeas μ).prod (densMeas μ))
  let C := C₀.toReal
  let K := 2 * volume.real (tsupport μ)
  have hK : 0 ≤ K := by unfold K; positivity
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hfin : C₀ ≠ ⊤ :=
    physical_pair_moment hd hs0 hsd hμ (bump_contDiff hb (n := 0)).continuous (bump_hasCompactSupport hb)
  have heC : ENNReal.ofReal C = C₀ := ENNReal.ofReal_toReal hfin
  obtain ⟨a,b,γ,ha,hb',hγ,hvar,htail,hγ1,hab⟩ := energy_scales hp0 hp1
  let s' := if s=0 then (1/2:ℝ) else s
  have hsp : 0 < s' := by
    unfold s'
    split_ifs with h
    · norm_num
    · exact lt_of_le_of_ne hs0 (Ne.symm h)
  have hP' : PowersCond (d-q) q s' (orbitExcess d q s') β η lam A A' A'' R θ := by
    by_cases h : s = 0
    · subst s
      simpa only [s',if_pos rfl] using powers_half_of_zero hq0 hp hP
    · simpa only [s',if_neg h] using hP
  obtain ⟨e,he,hEval⟩ := KineticRiesz.Pro.ThMain.own_rate (hq := hq) hq0 hsp hδ hP' hG
  have hE := he.abs
  have hn := tendsto_nG hG hP.1 hP.2.2.2.1
  have hθ : 0 < θ := by
    obtain ⟨_,_,_,_,_,_,_,_,hRpos,hRθ,_⟩ := hP
    exact hRpos.trans hRθ
  obtain ⟨W₀,N₀,hW₀⟩ := nGridWeight_bound q β η lam hP.2.2.1 hP.2.2.2.2.1 nG m sd hG
  let W := max W₀ 0
  have hW : 0 ≤ W := le_max_right _ _
  let D := 4*K+W/2+C/2+1
  let ef := fun N => |e N|+(W/(nG N:ℝ))*(2*(L+1))
  let invScale := fun N => 3*(D*(nG N:ℝ)^(-b)) + ef N/2
  let Cbad := 1+64*W/D^2+2*C/D+K
  have hD : 0 < D := by unfold D; positivity
  have hMf := (tendsto_rpow_atTop ha).comp hn
  have hGeom : ∀ᶠ N in atTop, ∃ v : ProcedureRow hq μ θ N (sd N),
      v.scale = (invScale N)⁻¹ ∧ (∀ i j, sd N i j ≤ N) ∧
      (∀ i, (nG N:ℝ)*gridWeight N (sd N) i ≤ W) ∧
      ((prodLaw μ (nG N)).prod (configMeas v.f)) (v.bad s) ≤
        ENNReal.ofReal (Cbad*(nG N:ℝ)^(-γ)) := by
    filter_upwards [hG.2.choose_spec,eventually_ge_atTop N₀,eventually_gt_atTop 0,
      hn.eventually (eventually_gt_atTop 0), hEval,trim_margin hb hn hθ,
      (trim_limit hb hn).eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
      hMf.eventually_ge_atTop ((L+1)^2/2)] with N hG' hWN hNN hnN hEN hMN hκ hML
    obtain ⟨hSN,hSum,-⟩ := hG'
    obtain ⟨⟨eqv⟩,hSize⟩ := vertex_size hSN hSum
    have hWn (i) : (nG N:ℝ)*gridWeight N (sd N) i ≤ W :=
      (hW₀ N hWN i).2.trans (le_max_left _ _)
    obtain ⟨v,_,hv,hp⟩ := planned_size_energy eqv hd hs0 hsd (by exact_mod_cast hnN)
      hNN hSN hb hMN hκ hL.le (abs_nonneg (e N)) hW hC hK ha hb' hγ hp0.le
      hab.le hvar.le htail.le hγ1.le rfl (by rw [heC]) hML hRδ hWn (fun ξ hξ hrad i a =>
        (hEN ξ hξ hrad i a).trans (le_abs_self _))
    exact ⟨v,hv,hSize,hWn,hp⟩
  let ok (N : ℕ) : Prop := ∃ v : ProcedureRow hq μ θ N (sd N),
      v.scale = (invScale N)⁻¹ ∧ (∀ i j, sd N i j ≤ N) ∧
      (∀ i, (nG N:ℝ)*gridWeight N (sd N) i ≤ W) ∧
      ((prodLaw μ (nG N)).prod (configMeas v.f)) (v.bad s) ≤
        ENNReal.ofReal (Cbad*(nG N:ℝ)^(-γ))
  let row (N : ℕ) := if hok : ok N then some hok.choose else none
  have hrow : ∀ᶠ N in atTop, ∃ v : ProcedureRow hq μ θ N (sd N), row N = some v ∧
      v.scale = (invScale N)⁻¹ ∧
      (∀ i j, sd N i j ≤ N) ∧ (∀ i, (nG N:ℝ)*gridWeight N (sd N) i ≤ W) ∧
      ((prodLaw μ (nG N)).prod (configMeas v.f)) (v.bad s) ≤ ENNReal.ofReal (Cbad*(nG N:ℝ)^(-γ)) := by
    filter_upwards [hGeom] with N h
    exact ⟨h.choose,by simp only [row]; exact dif_pos h,h.choose_spec⟩
  have ht' := (tendsto_inv_atTop_zero.comp hn).const_mul W
  have he' : Tendsto ef atTop (𝓝 0) := by
    simpa only [ef,Function.comp_apply,div_eq_mul_inv,mul_zero,zero_mul,add_zero,abs_zero] using
      hE.add (ht'.mul_const (2*(L+1)))
  have hst := ((tendsto_rpow_neg_atTop hb').comp hn).const_mul (3*D)
  have hi : Tendsto invScale atTop (𝓝 0) := by
    simpa only [invScale,Function.comp_apply,mul_assoc,mul_zero,zero_div,add_zero] using
      hst.add (he'.div_const (2:ℝ))
  have hib : Tendsto invScale atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hi,?_⟩
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with N hN
    have h1 : 0 < (nG N:ℝ)^(-b) := Real.rpow_pos_of_pos hN _
    have h2 : 0 ≤ ef N := by unfold ef; positivity
    exact Set.mem_Ioi.2 (by unfold invScale; linarith [mul_pos hD h1])
  have hScale := tendsto_inv_nhdsGT_zero.comp hib
  refine ⟨⟨row,Cbad,γ,W,by unfold Cbad; positivity,hγ,hW,?_,?_,?_⟩⟩
  · filter_upwards [hrow] with N h
    obtain ⟨v,hv,_,hi,hW,_⟩ := h
    simp [hv,hi,hW]
  · refine hScale.congr' ?_
    filter_upwards [hrow] with N hN
    obtain ⟨v,hv,hvs,-⟩ := hN
    rw [Function.comp_apply,hv]
    exact hvs.symm
  · filter_upwards [hrow] with N hN v hv
    obtain ⟨v',hv',_,_,_,hh⟩ := hN
    have h : v=v' := Option.some.inj (hv.symm.trans hv')
    simpa only [h] using hh

end KineticRiesz.Pro.PrMany
