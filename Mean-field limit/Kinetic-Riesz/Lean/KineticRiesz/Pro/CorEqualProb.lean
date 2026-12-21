module
public import KineticRiesz.Pro.CorEqualFlowData
public import KineticRiesz.Pro.CorEqualLambda
public import KineticRiesz.Pro.CorEqualPaths
public import KineticRiesz.Pro.CorEqualTracking
public import KineticRiesz.Pro.ClassClose

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA
open KineticRiesz.Pro.Class KineticRiesz.Impl.LaneA.LemEstPicClass

variable {d q : ℕ} {hq : 2*q ≤ d} {s β A R θ T Tst c : ℝ} {f h : Phase d → ℝ}
variable {ζ : Pos d → ℝ} {Φ : ℝ → Phase d → Phase d}

theorem ordinary_bad_le_three {n : ℕ} {K : Set (Pos d)} {δ : ℝ}
    {Y : ℝ → Config d n → Config d n} {S : Set (Config d n)}
    {acc : ℝ → Config d n → Fin n → Pos d}
    (hS : survivors s hq 0 A A A K δ T 0 (count β q n) ⌈(n:ℝ)^β⌉₊
      (side β n q) Y S acc)
    (hacc : ∀ x ∈ S, ∀ t ∈ Icc (0:ℝ) T, acc t x = exactAcc s hq β (fun j => (Y t x j).1))
    (ν : Measure (Config d n)) (ε : ℝ≥0∞) :
    let a := ((d-q:ℕ):ℝ)/2+orbitExcess d q s
    ν {x | ¬ ordinaryGood s hq β A R K δ T Φ n ε x} ≤
      ν Sᶜ + (ν {x | x ∈ S ∧ ε ≤ repError (count β q n) (side β n q) T Φ (fun t => Y t x)} +
        ν {x | x ∈ S ∧ (n:ℝ)^(2*R) < ∫ t in (0:ℝ)..T, lambdaValue hq a (Y t x)}) := by
  intro a
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))
  intro x hx
  by_cases hs : x ∈ S
  · right
    by_contra he
    have hclose : repError (count β q n) (side β n q) T Φ (fun t => Y t x) < ε :=
      lt_of_not_ge fun h => he (Or.inl ⟨hs,h⟩)
    have hΛ : (∫ t in (0:ℝ)..T, lambdaValue hq a (Y t x)) ≤ (n:ℝ)^(2*R) :=
      le_of_not_gt fun hg => he (Or.inr ⟨hs,hg⟩)
    obtain ⟨_,_,_,_,_,_,hS⟩ := hS
    obtain ⟨h0,hder,_,hK,hA,_,_⟩ := hS x hs
    refine hx ⟨fun t => Y t x,h0,hclose,?_,hK,hA,hΛ⟩
    intro i t ht
    have hh := hder i t ht
    rw [hacc x hs t ht] at hh
    exact hh
  · exact Or.inl hs

theorem ordinary_residual_rate (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hp : 2 ≤ d-q) (hq0 : 0 < q) (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1)
    (hAβ : A < β) (hT : 0 < T) (hTT : T ≤ Tst) (hmax : ENNReal.ofReal Tst < rieszTMax s f)
    (hb : BumpWith q hq c h f) (hΦ : IsRieszCharSol s f T Φ)
    (hζ : IsCompCutoff s q hq f Tst ζ) {K : Set (Pos d)} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) (M V : ℝ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ (∀ n, 0 ≤ e n) ∧
      ∀ᶠ n : ℕ in atTop, ∀ Ψ, IsCompFlow s q hq f ζ (count β q n) (side β n q) Tst Ψ →
      ∀ t ∈ Icc (0:ℝ) T, (∀ j z, |compDens f Ψ j t z| ≤ M) →
      (∀ j z, compDens f Ψ j t z ≠ 0 → ‖z‖ ≤ V) →
      ∀ X : Config d n, (∀ i, (X i).1 ∈ K ∧ ∀ l, δ ≤ planeRadius q hq l (X i).1) →
      (∀ i j, i ≠ j → (n:ℝ)^(-A) < gridDist q hq (X i).1 (X j).1) → ∀ i,
        ‖exactAcc s hq β (fun j => (X j).1) i -
          rieszField s ((pushDensity f Φ t).map Prod.fst) (X i).1‖ ≤ e n +
          ‖fluct s hq (count β q n) (side β n q) f Ψ t i (X i) X‖ := by
  obtain ⟨_,_,_,_,Φr,hΦr,_⟩ := id hζ
  obtain ⟨eF,heF,heF0,hF⟩ := exact_close_compField hd hs0 hs hq0 hβ hrate (hT.le.trans hTT)
    hmax hb hΦr hζ V
  obtain ⟨eS,heS,heS0,hS⟩ := exact_self_force_rate hq0 hs0 hβ hrate hK hδ 0
  have hc : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hi := tendsto_inv_atTop_zero.comp hc
  refine ⟨fun n => (n:ℝ)⁻¹+eS n+eF n+(n:ℝ)⁻¹*|M*fieldConst d s V|,?_,
    fun n => by have := heS0 n; have := heF0 n; positivity,?_⟩
  · simpa only [Function.comp_def,zero_add,zero_mul] using
      ((hi.add heS).add heF).add (hi.mul_const |M*fieldConst d s V|)
  filter_upwards [ordinary_quadrature_residual hd hs0 hs hp hq0 hβ hAβ hK hδ 1,hF,hS,
    eventually_gt_atTop (0:ℕ)] with n hqN hFN hSN hn
  intro Ψ hΨ t ht hM hV X hX hA i
  have ht' : t ∈ Icc (0:ℝ) Tst := ⟨ht.1,ht.2.trans hTT⟩
  have hm (j) : Measurable (compDens f Ψ j t) := by
    obtain ⟨_,_,h⟩ := hΨ.regular
    exact (h j t ht').1.continuous.measurable
  have hs' : s+1 < (d:ℝ) := by linarith
  have hrot (j) := LemEstInv.compDens_rot_invariant (by omega : 1 ≤ d) hs0 hs' hb hζ hΨ j t ht'
  have hQ := hqN X hX hA Ψ t i M V hm hrot hM hV
  rw [Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_one] at hQ
  have hΦeq := KineticRiesz.LaneA.rieszCharSol_eqOn_of_bump hd hs0 hs hb hΦ
    (KineticRiesz.LaneA.rieszCharSol_mono hΦr hTT) t ht
  have hF' := hFN Ψ hΨ t ht' hV (X i).1
  unfold pushDensity at hF'
  rw [← hΦeq] at hF'
  have hI := norm_densMeas_field_le (by omega : 1 ≤ d) hs0 hs' (hm i) (hM i) (hV i) (X i).1
  have hS' := hSN i (X i).1 (hX i).1 (hX i).2
  rw [norm_iteratedFDeriv_zero] at hS'
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hw : (n:ℝ)*gridWeight (count β q n) (side β n q) i ≤ 1 := by
    rw [show count β q n = size β q n by rfl,side_gridWeight β q hn,mul_inv_cancel₀ hn'.ne']
  simpa only [pushDensity,densMeas,abs_one,mul_one] using residual_bound hQ hS' hF' hn'
    (ThClassFb.gridWeight_nonneg _ _ _) hw hI


theorem equal_control_full_of_stop (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4) (hq0 : 0 < q)
    (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1) (hAβ : A < β) (hA : 0 < A)
    (hR : 0 < R) (hRθ : R < θ)
    (h2 : d-q = 2 → (1+A*orbitExcess d q s)/2 < R)
    (h3 : 3 ≤ d-q → (1+orbitExcess d q s)/((d-q:ℕ):ℝ) < R)
    (hb : BumpWith q hq c h f) (hT : 0 < T) (hTT : T ≤ Tst)
    (hmax : ENNReal.ofReal Tst < rieszTMax s f) (hΦ : IsRieszCharSol s f T Φ)
    (hζ : IsCompCutoff s q hq f Tst ζ)
    {K : Set (Pos d)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ)
    (hStop : ∀ ρ : ℝ, 0 < ρ → ∃ l γ : ℝ, 0 < l ∧ 3*l < ρ ∧ 0 < γ ∧
      OrdinarySurvival s hq β A K δ T Tst f ζ l γ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ P : (n : ℕ) → Measure (DataSp d q n (side β n q)),
      AdmData hq θ id (fun n => side β n q) P → LikeCond f κ id (fun n => side β n q) P →
      (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => arrayLaw hq (count β q n) (P n)
        {Z | ε ≤ avgError s T Φ Z}) atTop (𝓝 0)) ∧
      EqPaths (count β q) (fun _ => odeField s 1) T (fun n => arrayLaw hq (count β q n) (P n))
        (densMeas f) (charPathOf hΦ.flow_continuous) := by
  obtain ⟨K',δ',V,M,hK',hδ',hV,hM,hdata⟩ := exact_flow_data hd hs0 hs hq0 hβ hrate hb hT.le hTT hmax hζ hA.le
  have htime := (ENNReal.ofReal_le_ofReal hTT).trans_lt hmax
  obtain ⟨γ₁,hγ₁,C₁,D,hC₁,hD,hmoment⟩ := tc15 hd hs0 hs hp horb hb hT.le htime hΦ
    (hK.union hK') (lt_min hδ hδ') hM V 1
  obtain ⟨γ₂,hγ₂,C₂,hC₂,hΛ⟩ := ordinary_lambda_tail hq hp horb hA hR h2 h3 hV.le hM V T hT.le
  let ρ := min γ₁ γ₂
  have hρ : 0 < ρ := lt_min hγ₁ hγ₂
  obtain ⟨l,γ,hl,hlρ,hγ,C,hC,hS⟩ := hStop ρ hρ
  obtain ⟨κ,hκ,hκlim⟩ := exists_between (lt_min (lt_min (sub_pos.mpr hlρ) hγ) zero_lt_one)
  obtain ⟨hκbound,hκ1⟩ := lt_min_iff.1 hκlim
  obtain ⟨hκρ,hκγ⟩ := lt_min_iff.1 hκbound
  have hκl : κ+3*l < ρ := lt_sub_iff_add_lt.mp hκρ
  obtain ⟨hκ₁,hκ₂⟩ := lt_min_iff.1 hκl
  obtain ⟨e,he,he0,hres⟩ := ordinary_residual_rate hd hs0 hs hp hq0 hβ hrate hAβ hT hTT hmax hb hΦ hζ hK hδ M V
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hrep : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n : ℕ => (n:ℝ≥0∞)^κ *
      prodLaw f n {x | ¬ordinaryGood s hq β A R K δ T Φ n ε x}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨τ,hτ,hτ',hgap⟩ := threshold hε hD he T
    have hI₁ := scaled_bound_small hcast (κ:=κ) (u:=3*l-γ₁)
      (by linarith) hC₁ (ENNReal.ofReal_ne_top (r:=T)) hτ
    have hI₂ := scaled_bound_small hcast (κ:=κ) (u:=3*l-γ₂)
      (by linarith) hC₂ ENNReal.one_ne_top one_ne_zero
    have hI₀ := scaled_bound_small hcast (κ:=κ) (u:= -γ)
      (by linarith) hC ENNReal.one_ne_top one_ne_zero
    have hlim := hI₀.add (hI₁.add hI₂)
    simp only [zero_add,one_mul,div_one] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hS,hdata,hres,hgap,eventually_gt_atTop (0:ℕ)]
      with n hsN hdataN hresN hgapN hn
    obtain ⟨Ψ,Y,S,acc,hΨ,hsu,ha,hSm,hYm,hsc,hmap⟩ := hsN
    obtain ⟨hDens,_⟩ := hdataN.2 Ψ hΨ
    have hts (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : t ∈ Icc (0:ℝ) Tst := ⟨ht.1,ht.2.trans hTT⟩
    have hm (t) (ht : t ∈ Icc (0:ℝ) T) (i) : Measurable (compDens f Ψ i t) := by
      obtain ⟨_,_,hreg⟩ := hΨ.regular
      exact (hreg i t (hts t ht)).1.continuous.measurable
    have hΨc (j) : ContinuousOn (fun p : ℝ × Phase d => h (Ψ j p.1 0 p.2)) (Icc (0:ℝ) T ×ˢ univ) := by
      intro p hp
      exact ((LemEstTransport.compFlow_transport (by omega : 1 ≤ d) hs0 (by linarith) hb hζ hΨ j
        (hts p.1 hp.1) p.2).continuousWithinAt).mono (prod_mono (Icc_subset_Icc_right hTT) subset_rfl)
    have hVv (t) (ht : t ∈ Icc (0:ℝ) T) (j z) (hz : compDens f Ψ j t z ≠ 0) : ‖z.2‖ ≤ V :=
      (norm_snd_le z).trans (hDens.norm_le t ht j z hz)
    have hMabs (t) (ht : t ∈ Icc (0:ℝ) T) (j z) : |compDens f Ψ j t z| ≤ M := by
      have h0 : 0 ≤ compDens f Ψ j t z := LaneA.bumpWith_nonneg hb _
      rw [abs_of_nonneg h0]
      exact hDens.density t ht j z
    have hKδ (t) (ht : t ∈ Icc (0:ℝ) T) (j z) (hz : compDens f Ψ j t z ≠ 0) :
        z.1 ∈ K ∪ K' ∧ ∀ k, min δ δ' ≤ planeRadius q hq k z.1 := by
      exact ⟨Or.inr (hDens.support t ht j z hz).1,fun k =>
        (min_le_right _ _).trans ((hDens.support t ht j z hz).2 k)⟩
    have hW (j : Fin n) : (n:ℝ)*gridWeight (count β q n) (side β n q) j ≤ 1 := by
      have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [show count β q n = size β q n by rfl,side_gridWeight β q hn,mul_inv_cancel₀ hn']
    have hcard : (∑ i : Fin n, ∏ k, side β n q i k) = count β q n :=
      (by simpa only [Fintype.card_sigma,ThClassAliasOp.card_gridIdx] using cardinality β n q)
    have hsu_data := hsu
    obtain ⟨_,_,_,_,_,_,hY⟩ := hsu_data
    have hacc (x) (hx : x ∈ S) (i) (t) (ht : t ∈ Icc (0:ℝ) T) :
        ‖acc t x i - rieszField s ((pushDensity f Φ t).map Prod.fst) (Y t x i).1‖ ≤
          e n + ‖fluct s hq (count β q n) (side β n q) f Ψ t i (Y t x i) (Y t x)‖ := by
      have hh := hresN Ψ hΨ t ht (hMabs t ht) (hDens.norm_le t ht) (Y t x)
        ((hY x hx).2.2.2.1 t ht) ((hY x hx).2.2.2.2.1 t ht) i
      rw [ha x hx t ht]
      exact hh
    have hf : IsProbDensity f := ⟨bump_nonneg hb, bump_integrable hb, bump_integral hb⟩
    have := restore_densMeas_isProb hf
    let : IsProbabilityMeasure (prodLaw f n) := by unfold prodLaw; infer_instance
    have hsmall := hmoment l n (count β q n) (side β n q) Ψ (prodLaw f n) Y S acc
      (e n) τ ε hn hcard (he0 n) hτ hτ' hgapN hΨc hYm hm hDens.prob hDens.density
      hVv hKδ hW hmap (fun x hx => (hY x hx).2.1) hacc
    have hlarge := hΛ l n (fun t j => compDens f Ψ j t) (prodLaw f n) Y S
      hn hSm hYm hm hDens.prob hDens.density hVv hDens.radius hmap (fun x hx => (hY x hx).2.2.2.2.1)
    have hup := (ordinary_bad_le_three (R:=R) (Φ:=Φ) hsu ha (prodLaw f n) ε).trans
      (add_le_add hsc (add_le_add hsmall hlarge))
    exact (mul_le_mul_right hup _).trans_eq (by rw [mul_add,mul_add])
  refine ⟨κ,hκ,?_⟩
  intro P hAdm hL
  have htrack := tracking_from_ordinary_prob hd hs0 hs hp hq0 hβ hrate hAβ (by linarith)
    hR hRθ hK hδ hT htime hb hΦ hAdm hL hrep
  exact ⟨htrack,paths_equal hd hs0 hs hb hT htime hΦ (hR.trans hRθ) hAdm hL hκ1 htrack⟩

theorem equal_control_of_stop (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d:ℝ)-1)
    (hp : 2 ≤ d-q) (horb : orbitExcess d q s < 1/4) (hq0 : 0 < q)
    (hβ : 0 < β) (hrate : β*max (s-q) 0 < 1) (hAβ : A < β) (hA : 0 < A)
    (hR : 0 < R) (hRθ : R < θ)
    (h2 : d-q = 2 → (1+A*orbitExcess d q s)/2 < R)
    (h3 : 3 ≤ d-q → (1+orbitExcess d q s)/((d-q:ℕ):ℝ) < R)
    (hb : BumpWith q hq c h f) (hT : 0 < T) (hTT : T ≤ Tst)
    (hmax : ENNReal.ofReal Tst < rieszTMax s f) (hΦ : IsRieszCharSol s f T Φ)
    (hζ : IsCompCutoff s q hq f Tst ζ)
    {K : Set (Pos d)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ)
    (hStop : ∀ ρ : ℝ, 0 < ρ → ∃ l γ : ℝ, 0 < l ∧ 3*l < ρ ∧ 0 < γ ∧
      OrdinarySurvival s hq β A K δ T Tst f ζ l γ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ P : (n : ℕ) → Measure (DataSp d q n (side β n q)),
      AdmData hq θ id (fun n => side β n q) P → LikeCond f κ id (fun n => side β n q) P →
      EqPaths (count β q) (fun _ => odeField s 1) T (fun n => arrayLaw hq (count β q n) (P n))
        (densMeas f) (charPathOf hΦ.flow_continuous) := by
  obtain ⟨κ,hκ,hl⟩ := equal_control_full_of_stop hd hs0 hs hp horb hq0 hβ hrate hAβ hA
    hR hRθ h2 h3 hb hT hTT hmax hΦ hζ hK hδ hStop
  exact ⟨κ,hκ,fun P ha hL => (hl P ha hL).2⟩

end KineticRiesz.Pro.EqualGrid
