module

public import KineticRiesz.Pro.MainCEqualWindow
public import KineticRiesz.Pro.MainCEqualDefect

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC.Equal


open Metric KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow
open KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ}
  {R u₀ t h u : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}

open KineticRiesz.Impl.LaneC.LemFieldderAux

variable {b r α : ℝ} {wt S g : Phase d → ℝ} {A B W : ℝ≥0∞}
    {D : Phase d × Phase d → ℝ≥0∞}

theorem lag_row_point (w z : Phase d) (hr : 0 < r) (hu : u ≤ t)
    (hb : 0 < b) (hb1 : b ≤ 1) (htu : t-u ≤ h)
    (hg : 0 ≤ g w) (hS : 0 ≤ S w)
    (h₁ : ENNReal.ofReal (g w * S w) ≤ W * ENNReal.ofReal (wt w))
    (h₂ : ENNReal.ofReal (g w * S w^2) ≤ W * ENNReal.ofReal (wt w) * ENNReal.ofReal b⁻¹) :
    ENNReal.ofReal (g w) * majorant P r t u S (w,z) ≤
      W * ENNReal.ofReal (b⁻¹+h/r) * (hitWt P z u r 0 wt w + hitWt P z u r 1 wt w) := by
  let Y := ‖relV P z u w‖ₑ⁻¹
  let X := (closedBall (0:Pos d) (3*r)).indicator (1 : Pos d → ℝ≥0∞) (relX P z u w)
  let E := ENNReal.ofReal (wt w)
  have hτ : 0 ≤ (t-u)/r := div_nonneg (sub_nonneg.mpr hu) hr.le
  have ht := div_le_div_of_nonneg_right htu hr.le
  have hh := hτ.trans ht
  have h1 : 1 ≤ ENNReal.ofReal (b⁻¹+h/r) := by
    rw [ENNReal.one_le_ofReal]
    exact le_add_of_le_of_nonneg ((one_le_inv₀ hb).mpr hb1) hh
  unfold hitWt
  rw [neg_zero,ENNReal.rpow_zero,mul_one,ENNReal.rpow_neg_one,majorant,
    ENNReal.ofReal_add (mul_nonneg hS hτ) (sq_nonneg _),ENNReal.ofReal_mul hS]
  change ENNReal.ofReal _ * (X * (_ + ENNReal.ofReal _ * Y)) ≤
    W * ENNReal.ofReal (b⁻¹+h/r) * (X*E + X*Y*E)
  calc
    _ = X * (ENNReal.ofReal (g w * S w^2) +
        ENNReal.ofReal (g w * S w) * ENNReal.ofReal ((t-u)/r) +
        ENNReal.ofReal (g w * S w)*Y) := by
      rw [ENNReal.ofReal_mul hg, ENNReal.ofReal_mul hg]
      ring
    _ ≤ X * (W*E*ENNReal.ofReal b⁻¹ + W*E*ENNReal.ofReal (h/r) +
        W*E*Y*ENNReal.ofReal (b⁻¹+h/r)) :=
      mul_le_mul' le_rfl (add_le_add (add_le_add h₂ (mul_le_mul' h₁
        (ENNReal.ofReal_le_ofReal ht))) ((mul_le_mul' h₁ le_rfl).trans
          (by simpa using mul_le_mul_right h1 (W*E*Y))))
    _ = _ := by rw [ENNReal.ofReal_add (by positivity) hh]; ring

theorem lag_row (z : Phase d) (hr : 0 < r) (hb : 0 < b) (hb1 : b ≤ 1)
    (htu : t-u₀ ≤ h) (hh : 0 < h) (hwt : Measurable wt)
    (hPc : ContinuousOn (fun p : (Phase d × Phase d) × ℝ => P p.1 p.2) (univ ×ˢ Icc u₀ t))
    (hg : ∀ w, 0 ≤ g w) (hgm : Measurable g) (hS : ∀ w, 0 ≤ S w)
    (h₁ : ∀ w, ENNReal.ofReal (g w * S w) ≤ W * ENNReal.ofReal (wt w))
    (h₂ : ∀ w, ENNReal.ofReal (g w * S w^2) ≤ W * ENNReal.ofReal (wt w) * ENNReal.ofReal b⁻¹)
    (hB : B ≠ ⊤) (hW : W ≠ ⊤)
    (hD : ∀ w, D (w,z) ≤ ENNReal.ofReal (r^(-α)) * B *
      ∫⁻ u in Icc u₀ t, majorant P r t u S (w,z))
    (hX : ∀ u ∈ Icc u₀ t, (∫⁻ w, hitWt P z u r 0 wt w) ≤ A * ENNReal.ofReal (r^d))
    (hV : ∀ u ∈ Icc u₀ t, (∫⁻ w, hitWt P z u r 1 wt w) ≤ A * ENNReal.ofReal (r^d)) :
    (∫⁻ w, D (w,z) ∂densMeas g) ≤
      W * (2*A*B) * ENNReal.ofReal (h * r^((d:ℝ)-α) * (b⁻¹+h/r)) := by
  let H := fun u w => hitWt P z u r 0 wt w + hitWt P z u r 1 wt w
  let J := ENNReal.ofReal (r^(-α))*B
  let Z := W * ENNReal.ofReal (b⁻¹+h/r)
  have hJ : J ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB
  have hZ : Z ≠ ⊤ := ENNReal.mul_ne_top hW ENNReal.ofReal_ne_top
  have hm : AEMeasurable (Function.uncurry H)
      ((volume.restrict (Icc u₀ t)).prod (volume : Measure (Phase d))) := by
    let ν := (volume.restrict (Icc u₀ t)).prod (volume : Measure (Phase d))
    have hQ : AEMeasurable (fun q : ℝ × Phase d => P (q.2,z) q.1) ν := by
      have hQc : ContinuousOn (fun q : ℝ × Phase d => P (q.2,z) q.1) (Icc u₀ t ×ˢ univ) :=
        hPc.comp ((continuous_snd.prodMk continuous_const).prodMk continuous_fst).continuousOn
          (fun q hq => ⟨mem_univ _, hq.1⟩)
      have hμ : ν = ((volume : Measure ℝ).prod (volume : Measure (Phase d))).restrict
          (Icc u₀ t ×ˢ univ) := by rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [hμ]
      exact hQc.aemeasurable (measurableSet_Icc.prod MeasurableSet.univ)
    have hv := (hQ.fst.snd.sub hQ.snd.snd).enorm
    have hx := ((show Measurable (1 : Pos d → ℝ≥0∞) from measurable_one).indicator (show MeasurableSet (closedBall
      (0:Pos d) (3*r)) from measurableSet_closedBall)).comp_aemeasurable (hQ.fst.fst.sub hQ.snd.fst)
    exact (((hx.mul (hv.pow_const (-(0:ℝ)))).mul
      (hwt.comp measurable_snd).ennreal_ofReal.aemeasurable)).add
        ((hx.mul (hv.pow_const (-(1:ℝ)))).mul (hwt.comp measurable_snd).ennreal_ofReal.aemeasurable)
  have hH : (∫⁻ w, ∫⁻ u in Icc u₀ t, H u w) ≤ 2*A*ENNReal.ofReal (r^d)*ENNReal.ofReal h := by
    rw [← lintegral_lintegral_swap hm]
    refine le_trans (lintegral_mono_ae (g:= fun _ => 2*A*ENNReal.ofReal (r^d)) ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have hP' : Measurable fun zz => P zz u :=
        (hPc.comp_continuous (continuous_id.prodMk continuous_const)
          (fun _ => ⟨mem_univ _,hu⟩)).measurable
      unfold H
      rw [lintegral_add_left (hitWt_meas hwt hP' z),two_mul,add_mul]
      exact add_le_add (hX u hu) (hV u hu)
    · rw [setLIntegral_const,Real.volume_Icc]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal htu) _
  rw [densMeas,lintegral_withDensity_eq_lintegral_mul_non_measurable _ hgm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine le_trans ?_ ((mul_le_mul_right hH (J*Z)).trans_eq ?_)
  · rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hJ hZ)]
    refine lintegral_mono fun w => ?_
    refine (mul_le_mul' le_rfl (hD w)).trans ?_
    rw [← lintegral_const_mul' _ _ hJ,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hJ hZ)]
    refine setLIntegral_mono' measurableSet_Icc fun u hu => ?_
    rw [mul_left_comm, mul_assoc J]
    exact mul_le_mul_right (lag_row_point w z hr hu.2 hb hb1
      ((sub_le_sub_left hu.1 t).trans htu) (hg w) (hS w) (h₁ w) (h₂ w)) _
  · rw [Real.rpow_sub hr,Real.rpow_natCast,div_eq_mul_inv,← Real.rpow_neg hr.le,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hh.le,
      ENNReal.ofReal_mul (by positivity)]
    unfold J Z
    ac_rfl

#print axioms lag_row
end KineticRiesz.Pro.MainC.Equal

namespace KineticRiesz.Pro.MainC.Equal


open Metric KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow
open KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ}
  {R u₀ t h u : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}

open KineticRiesz.Impl.LaneC.LemFieldderAux


/- Uniform occupation mass with either endpoint held fixed. The constants
are obtained directly from LemPairAux.occint_first and .occint_second. -/
theorem occupation (hd : 1 ≤ d) {p : ℝ} (hp : 0 ≤ p) (hpd : p < d) (M A : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {K : Pos d → Pos d} {χ : Pos d → ℝ}
    {f : ℝ → Phase d → ℝ} {N : ℕ} {R u₀ t h u r : ℝ} {L LR : ℝ≥0}
    {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ v ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f v)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) (htu : t - u₀ ≤ h)
    (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32)
    {wt : Phase d → ℝ} {m : Pos d → ℝ} {Pd : ℝ}
    (hw : Measurable wt) (hm : Measurable m) (hi : Integrable m)
    (hmM : ∀ v, 0 ≤ m v ∧ m v ≤ M) (hmI : ∫ v, m v ≤ A) 
    (henv : ∀ x v v' : Pos d, ‖v'-v‖ ≤ Pd → wt (x,v') ≤ m v)
    (hdrift : ∀ zz : Phase d × Phase d,
      ‖((P zz u).1.2 - (P zz u).2.2) - (zz.1.2 - zz.2.2)‖ ≤ Pd)

    (hu : u ∈ Icc u₀ t) (hr : 0 < r) (hh : 0 < h) (z : Phase d),
      (∫⁻ w, hitWt P z u r p wt w) ≤ C * ENNReal.ofReal (r^d) ∧
      (∫⁻ w, hitWt (fun q => P q.swap) z u r p wt w) ≤ C * ENNReal.ofReal (r^d) := by
  obtain ⟨B,hB⟩ := occint_first d hd
  let I := ∫⁻ W in ball (0: Pos d) 1, ENNReal.ofReal (‖W‖^(-p))
  have hI : I ≠ ⊤ := (lintegral_ball_rpow_lt_top hd hpd).ne
  let V := volume (ball (0: Pos d) 1)
  have hV : V ≠ ⊤ := measure_ball_lt_top.ne
  let D (B : ℝ≥0) := ((B*4:ℝ≥0) : ℝ≥0∞)^(d+d) * ENNReal.ofReal (3^d) * V *
    (ENNReal.ofReal M * I + ENNReal.ofReal A)
  have hD (B : ℝ≥0) : D B ≠ ⊤ := by unfold D; finiteness

  obtain ⟨B',hB'⟩ := occint_second d hd
  refine ⟨D B + D B',ENNReal.add_ne_top.mpr ⟨hD _,hD _⟩,?_⟩
  intro K χ f N R u₀ t h u r LF LR P hP hF hKR hN htu hsmall wt m Pd
    _hw hm hi hmM hmI henv hdrift hu hr hh z
  constructor
  · have hbound := hB hP hF hKR hN hh (hu.1.trans hu.2) htu hsmall hu z hp hm hi hmM hmI
      henv hdrift (3*r/2)
    rw [show 2*(3*r/2) = 3*r by ring,Measure.addHaar_closedBall _ _ (by positivity),
      finrank_euclideanSpace_fin,mul_pow,ENNReal.ofReal_mul (by positivity)] at hbound
    refine le_trans ?_ (mul_le_mul' (le_add_right le_rfl) le_rfl)
    refine hbound.trans_eq ?_
    unfold D I V
    ac_rfl
  · have hbound := hB' hP hF hKR hN hh (hu.1.trans hu.2) htu hsmall hu z hp hm hi hmM hmI
      henv hdrift (3*r/2)
    rw [show 2*(3*r/2) = 3*r by ring,Measure.addHaar_closedBall _ _ (by positivity),
      finrank_euclideanSpace_fin,mul_pow,ENNReal.ofReal_mul (by positivity)] at hbound
    refine le_trans ?_ (mul_le_mul' (le_add_left le_rfl) le_rfl)
    refine hbound.trans_eq ?_
    unfold D I V
    ac_rfl

#print axioms occupation
end KineticRiesz.Pro.MainC.Equal

namespace KineticRiesz.Pro.MainC


open Metric KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow
open KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ}
  {R u₀ t h u : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}

open KineticRiesz.Impl.LaneC.LemFieldderAux
variable {r α δ : ℝ} {wt S g : Phase d → ℝ} {C A B W V : ℝ≥0∞}
  {D : Phase d × Phase d → ℝ≥0∞}

open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Exponents
variable {w f₀ a₀ : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d} {ψ : ℝ → ℝ}

theorem Equal.row_window (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hB : B ≠ ⊤) :
    ∃ CF : ℝ≥0, ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧
    ∀ {N : ℕ} {R u₀ t h r b E : ℝ} {LR : ℝ≥0} {χ : Pos d → ℝ}
      {P : Phase d × Phase d → ℝ → Phase d × Phase d}
      {D : Phase d × Phase d → ℝ≥0∞},
      IsPairPath K χ f N R u₀ t P → LipschitzWith LR (KR K χ R) → 2 ≤ N → t-u₀ ≤ h →
      ((CF:ℝ) + 2 * (((N:ℝ)-1)⁻¹ * LR))*h^2 ≤ 1/32 →
      (∀ y, ‖((N:ℝ)-1)⁻¹ • KR K χ R y‖ ≤ E) → E*h ≤ b →
      0 < r → r ≤ 1 → 0 ≤ u₀ → u₀ ≤ t → t ≤ T → 0 < h → h ≤ 1 → 0 < b → b ≤ 1 →
      SameMajorized D P u₀ t r α (fun w => (aAt a₀ Zf t w+b)⁻¹) B →

      ∀ z : Phase d,
      let M := C' * ENNReal.ofReal (h * r^((d:ℝ)-α) * (b⁻¹+h/r))
      (∫⁻ y, D (y,z) ∂densMeas (f t)) ≤ M ∧
      (∫⁻ y, D (z,y) ∂densMeas (f t)) ≤ ENNReal.ofReal (aAt a₀ Zf t z+b)⁻¹ * M := by
  obtain ⟨CF,hCF⟩ := KineticRiesz.Impl.LaneA.ForceC1.forceC1 hd hK2 hs hKb hr hw hsol
  obtain ⟨Cg,_,hG⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨Cm,M,_,_,hEnv⟩ := envelope_L1_Linfty hw
  let Pd : ℝ := 2*((CF:ℝ)+1)
  have hPd : 0 ≤ Pd := by unfold Pd; positivity
  obtain ⟨m,hmm,hmi,hmM,hmI,hEnv'⟩ := hEnv Pd hPd

  have hd' : 1 ≤ d := by omega
  have hd'' : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  obtain ⟨X,hX,hx⟩ := Equal.occupation hd' (p:=0) le_rfl (by linarith) M (Cm*(1+Pd)^d)
  obtain ⟨Y,hY,hy⟩ := Equal.occupation hd' (p:=1) zero_le_one hd'' M (Cm*(1+Pd)^d)
  refine ⟨CF,ENNReal.ofReal |Cg| * (2*(X+Y)*B),by finiteness,?_⟩
  intro N R u₀ t H r b E LR χ P D hP hKR hN htu hsmall hE hEb hr0 hr1 hu₀ hut htT hh hh1 hb hb1 hD z M'
  have hsub : ∀ u ∈ Icc u₀ t, u ∈ Icc (0:ℝ) T := fun u hu => ⟨hu₀.trans hu.1,hu.2.trans htT⟩
  have ht := hsub t ⟨hut,le_rfl⟩
  have hF : ∀ u ∈ Icc u₀ t, LipschitzWith CF (vlasovForce K (f u)) := fun u hu =>
    lipschitzWith_of_nnnorm_fderiv_le ((hCF u (hsub u hu)).1.differentiable one_ne_zero) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]; exact ((hCF u (hsub u hu)).2.1 x).2
  have hFB : ∀ u ∈ Icc u₀ t, ∀ x, ‖vlasovForce K (f u) x‖ ≤ CF := fun u hu x =>
    ((hCF u (hsub u hu)).2.1 x).1
  have hwt : Measurable (shearWeight w t) := by
    unfold shearWeight; exact (hw.2.1.continuous.comp (by fun_prop)).measurable
  have hS := weight_sigma_bounds hb (fun z => (hw.1 _).le) (hsol.nonneg t ht) (hG t ht).2.1

  have hPc := pairPath_continuousOn (fun u hu => hF u (Ioc_subset_Icc_self hu)) hKR hN hP
  have hX' (u) (hu : u ∈ Icc u₀ t) := hx hP hF hKR hN htu hsmall hwt hmm hmi hmM hmI
    (hEnv' t) (pair_drift_bound hP hFB hE hh1 htu hEb le_rfl hb1 u hu) hu hr0 hh z
  have hY' (u) (hu : u ∈ Icc u₀ t) := hy hP hF hKR hN htu hsmall hwt hmm hmi hmM hmI
    (hEnv' t) (pair_drift_bound hP hFB hE hh1 htu hEb le_rfl hb1 u hu) hu hr0 hh z
  let σ := fun v => (aAt a₀ Zf t v + b)⁻¹
  have hs0 (v) : 0 ≤ σ v := inv_nonneg.mpr (add_nonneg ((hG t ht).2.1.2.1 v).1 hb.le)
  have hs1 : σ z ≤ b⁻¹ := inv_anti₀ hb
    (le_add_of_nonneg_left ((hG t ht).2.1.2.1 z).1)
  have hinv : 1 ≤ ENNReal.ofReal b⁻¹ :=
    ENNReal.one_le_ofReal.mpr ((one_le_inv₀ hb).mpr hb1)
  have hXle := mul_le_mul_left (show X ≤ X+Y from le_add_right le_rfl) (ENNReal.ofReal (r^d))
  have hYle := mul_le_mul_left (show Y ≤ X+Y from le_add_left le_rfl) (ENNReal.ofReal (r^d))
  constructor
  · exact Equal.lag_row (S:=σ) (A:=X+Y) z hr0 hb hb1 htu hh hwt hPc (hsol.nonneg t ht)
      (hsol.regular t ht).1.continuous.measurable hs0 (fun v => (hS v).1)
      (fun v => ((hS v).2.trans (by simpa only [mul_one,shearWeight] using mul_le_mul_right hinv (ENNReal.ofReal |Cg| * ENNReal.ofReal (shearWeight w t v)))))
      hB ENNReal.ofReal_ne_top (fun v => hD (v,z))
      (fun u hu => (hX' u hu).1.trans hXle) (fun u hu => (hY' u hu).1.trans hYle)
  · let P' := fun q : Phase d × Phase d => P q.swap
    have hPc' : ContinuousOn (fun p : (Phase d × Phase d) × ℝ => P' p.1 p.2)
        (univ ×ˢ Icc u₀ t) := hPc.comp
      ((continuous_swap.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun _ hp => ⟨mem_univ _,hp.2⟩)
    have hfw (v) : f t v ≤ |Cg| * shearWeight w t v := by
      have hn : 0 ≤ shearWeight w t v := (hw.1 _).le
      have ha := (hG t ht).2.1
      rcases (hsol.nonneg t ht v).eq_or_lt with e|e
      · rw [← e]; positivity
      have hsq : aAt a₀ Zf t v ^ 2 ≤ 1 := by
        obtain ⟨hx,hx'⟩ := ha.2.1 v
        nlinarith
      exact (ha.2.2.2.1 v e).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) hn) (sq_nonneg _)).trans
        (mul_le_of_le_one_right (by positivity) hsq))
    let W := ENNReal.ofReal (σ z) * ENNReal.ofReal |Cg|
    have h₁ (v) : ENNReal.ofReal (f t v * σ z) ≤ W * ENNReal.ofReal (shearWeight w t v) := by
      unfold W
      rw [mul_assoc,← ENNReal.ofReal_mul (abs_nonneg _),← ENNReal.ofReal_mul (hs0 z),mul_comm]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hfw v) (hs0 z))
    have h₂ (v) : ENNReal.ofReal (f t v * σ z ^ 2) ≤
        W * ENNReal.ofReal (shearWeight w t v) * ENNReal.ofReal b⁻¹ := by
      rw [sq,← mul_assoc,ENNReal.ofReal_mul (mul_nonneg (hsol.nonneg t ht v) (hs0 z))]
      exact mul_le_mul' (h₁ v) (ENNReal.ofReal_le_ofReal hs1)
    have hs' := Equal.lag_row (S:=fun _ => σ z) (A:=X+Y) (P:=P') (D:=fun q => D q.swap)
      (α:=α) z hr0 hb hb1 htu hh hwt hPc' (hsol.nonneg t ht)
      (hsol.regular t ht).1.continuous.measurable (fun _ => hs0 z) h₁ h₂ hB
      (by unfold W; finiteness)
      (fun v => hD (z,v)) (fun u hu => (hX' u hu).2.trans hXle)
      (fun u hu => (hY' u hu).2.trans hYle)
    exact hs'.trans_eq (by unfold W M' σ; ac_rfl)

#print axioms Equal.row_window
end KineticRiesz.Pro.MainC

namespace KineticRiesz.Pro.MainC


open Metric KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow
open KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ}
  {R u₀ t h u : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}

open KineticRiesz.Impl.LaneC.LemFieldderAux
variable {r α δ : ℝ} {wt S g : Phase d → ℝ} {C A B W V : ℝ≥0∞}
  {D : Phase d × Phase d → ℝ≥0∞}

open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Exponents
variable {w f₀ a₀ : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d} {ψ : ℝ → ℝ}

open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneE.Criterion

variable {xs e₂ ε e a c₀ c₁ c₂ κ p ξ γ : ℝ}

open KineticRiesz.Impl.LaneD.PairParams

/- Reuse the same velocity majorant and the same window restrictions
as in weighted_power for both conditional derivative estimates. -/
theorem Equal.derivative_rows (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    (hp : AllPowers d s xs e a c₀ c₁ c₂ κ p ξ γ) (hκ : 0 ≤ κ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∃ H > 0, ∀ h₀ ∈ Ioc (0:ℝ) H,
    ∀ {N : ℕ} {r C : ℝ} {Cp : ℝ → ℝ}
      {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d},
    2 ≤ N → (N:ℝ)^(-c₁) ≤ r →
    WindowBounds K χ ψ f (aAt a₀ Zf) T N e c₀ r (r ^ (0.46:ℝ))
      (bb d e κ N r) (lam d e κ N r) (h₀ * r^a) C Cp Q →
    ∀ t ∈ Icc (0:ℝ) T, ∀ z : Phase d,
    let h := h₀ * r^a
    let W := pairBVelDeriv K χ ψ f (aAt a₀ Zf) r (bb d e κ N r)
      (lam d e κ N r) h (max (t-h) 0) t (inRange1 N c₀ r) (Q t)

    let b := bb d e κ N r
    let M := D * ENNReal.ofReal (h * r^(rho d e) * (b⁻¹+h/r))
    (∫⁻ y, ‖W (y,z)‖ₑ ∂densMeas (f t)) ≤ M ∧
    (∫⁻ y, ‖W (z,y)‖ₑ ∂densMeas (f t)) ≤ ENNReal.ofReal (aAt a₀ Zf t z+b)⁻¹ * M := by
  have hc2 : d = 2 → c₁ = c₀ := by
    intro hd2
    rcases hrow with ⟨-, -, -, -, h, -⟩ | ⟨h3, -⟩ | ⟨h4, -⟩ | ⟨h5', -⟩ | ⟨h6, -⟩
    · exact h
    all_goals omega
  have hd2f : d = 2 → 0.46 * (alpha 2 e + 1) - 2 * a < 1 / c₀ ∧
      0 < a - 0.46 * alpha 2 e + alpha 2 e - 1 := by
    intro h2
    have h0 := (hp.htwo h2).1 0
    have h1 := (hp.htwo h2).1 1
    change 0.46 * (alpha 2 e + 1) - 2 * a - 1 / c₀ < 0 at h0
    change 0.46 * alpha 2 e - a - (alpha 2 e - 1) < 0 at h1
    constructor <;> linarith
  have hCK := kernelBounds_nonneg hd hKb
  obtain ⟨CKR,hCKR,hLipKR⟩ := lipschitz_KR hd hs hK2 hKb hχ
  obtain ⟨CF,B,hB,hM⟩ := Equal.velocity_majorant hd K s hs hK2 CK hKb hr w f₀ hw hf₀
    a₀ Ca ha₀ T hT χ hχ ψ hψ f Φ hsol Zf hZ
  obtain ⟨CF',D,hD,hw'⟩ := Equal.row_window (α:=alpha d e) hd hK2 hs hKb hr hw hf₀
    ha₀ hT hsol hZ hB
  let Cm : ℝ := (CF : ℝ) + CF' + 4 * CKR + 2 * CK + 1
  have hCm : 0 < Cm := by unfold Cm; positivity
  refine ⟨D,hD,1 / (64 * Cm),by positivity,?_⟩
  intro h₀ hh₀ N r C₀ Cp Q hN hNr hQ t ht z h W b M
  have hr1 : r ≤ 1 := by linarith [hQ.hr1]
  have hCmh : Cm * h₀ ≤ 1/64 := by
    have := hh₀.2
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨LR,E,hKRl,hsC,hsR,hE,hEh⟩ := kr_window (CF := CF) (CF' := CF') hd hs hKb hχ hCK
    hCKR hLipKR hN hQ.hr hr1 (by linarith [hp.hα]) hκ hp.hc hc2 hNr hd2f hh₀.1 hCmh
    (Real.rpow_le_one hQ.hr.le hr1 hp.ha.le) (Real.rpow_nonneg hQ.hr.le _) hQ.hl
  have hh : 0 < h := hQ.hh
  have hh1 : h ≤ 1 := hQ.hh1.trans (by norm_num)
  have hu₀ : 0 ≤ max (t-h) 0 := le_max_right _ _
  have hut : max (t-h) 0 ≤ t := max_le (by linarith) ht.1
  have hth : t - max (t-h) 0 ≤ h := by linarith [le_max_left (t-h) 0]
  have hm' := hM (cutoff := inRange1 N c₀ r) hp.hα hN hQ.hr hQ.hr1 hh hh1 hu₀ hut hth
    ht.2 hQ.hl hQ.hlb hQ.hb1 hKRl hsC hE hEh (hQ.path t ht)

  exact hw' (hQ.path t ht) hKRl hN hth hsR hE (hEh.trans hQ.hlb) hQ.hr hr1 hu₀ hut
    ht.2 hh hh1 (hQ.hl.trans_le hQ.hlb) hQ.hb1 hm' z

#print axioms Equal.derivative_rows
end KineticRiesz.Pro.MainC
