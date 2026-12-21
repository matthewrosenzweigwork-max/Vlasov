module
public import KineticRiesz.Pro.MainCSameRegular
public import KineticRiesz.Pro.MainCRemBound
public import KineticRiesz.Pro.MainCFixedPath
public import KineticRiesz.Impl.LaneC.ShiftsJ
public import KineticRiesz.Impl.LaneC.LemFieldderVelJacU

/-! The supplementary SameUncoupled chain declared a second MainC.freePair.
Reuse the one from MainCFixedPath, with the same definition. This file
includes the downstream lemmas in their original order, with no duplicate
imports of the two definitions. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

-- MainCSameUncoupled.lean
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

theorem free_pair_path (hd : 3 ≤ d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (ht : t ∈ Icc (0:ℝ) T) (hu₀ : 0 ≤ u₀) :
    IsPairPath K χ f 2 1 u₀ t (freePair Zf t) := by
  have hd2 : d ≠ 2 := by omega
  intro z
  refine ⟨by simp [freePair,flowAt_self hZ],?_⟩
  intro u hu
  have hsub := Icc_subset_Icc hu₀ ht.2
  have hx := flowAt_hasDerivWithinAt hZ ht z.1 (hsub hu)
  have hy := flowAt_hasDerivWithinAt hZ ht z.2 (hsub hu)
  simp only [KR,if_neg hd2,smul_zero,add_zero]
  exact (hx.prodMk hy).mono hsub

def fastLag (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (u₀ t r α : ℝ) (S : Phase d → ℝ) (z : Phase d × Phase d) :=
  ENNReal.ofReal (r^(-α)) *
    ∫⁻ u in Icc u₀ t, (closedBall (0:Pos d) (3*r)).indicator 1
      ((flowAt Zf u t z.1).1 - (flowAt Zf u t z.2).1) * ENNReal.ofReal (S z.1 * ((t-u)/r))

theorem fastLag_majorized :
    SameMajorized (fastLag Zf u₀ t r α S) (freePair Zf t) u₀ t r α S 1 := by
  intro z
  rw [mul_one]
  refine mul_le_mul' le_rfl (lintegral_mono fun u => ?_)
  exact mul_le_mul' le_rfl (le_add_right (ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_right (sq_nonneg _))))

theorem fastLag_measurable
    (hct : Continuous (fun q : ℝ × ℝ × Phase d => flowAt Zf q.1 q.2.1 q.2.2))
    (hS : Measurable S) : Measurable (fastLag Zf u₀ t r α S) := by
  have h1 : Measurable (fun q : (Phase d × Phase d) × ℝ => flowAt Zf q.2 t q.1.1) :=
    hct.measurable.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst.fst))
  have h2 : Measurable (fun q : (Phase d × Phase d) × ℝ => flowAt Zf q.2 t q.1.2) :=
    hct.measurable.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst.snd))
  have hm : Measurable (fun q : (Phase d × Phase d) × ℝ =>
      (closedBall (0:Pos d) (3*r)).indicator (1 : Pos d → ℝ≥0∞)
        ((flowAt Zf q.2 t q.1.1).1 - (flowAt Zf q.2 t q.1.2).1) *
      ENNReal.ofReal (S q.1.1 * ((t-q.2)/r))) :=
    ((measurable_one.indicator measurableSet_closedBall).comp
      (h1.fst.sub h2.fst)).mul (by fun_prop)
  exact measurable_const.mul hm.lintegral_prod_right'

#print axioms free_pair_path
end KineticRiesz.Pro.MainC

-- MainCSameFree.lean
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

theorem fastLag_one (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hd3 : 3 ≤ d) (hgap : SameGap d α δ)
    (hC : C ≠ ⊤) :
    ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧ ∃ hbar > 0,
    ∀ r ∈ Ioc (0:ℝ) (1/2), ∀ b ∈ Ioc (0:ℝ) 1, ∀ h ∈ Ioc (0:ℝ) hbar,
      ∀ t ∈ Icc (0:ℝ) T, ∀ (z : Phase d) {kernel : Pos d → ℝ≥0∞},
      PairDecay kernel z.1 C α → (∀ x, kernel x ≠ ⊤) →
      ∫⁻ v, kernel v.1 *
        fastLag Zf (max (t-h) 0) t r α (fun x => (aAt a₀ Zf t x+b)⁻¹) (v,z)
        ∂densMeas (f t) ≤ C' * ENNReal.ofReal (r^δ) := by
  obtain ⟨CF,C',hC',hwin⟩ := weighted_window hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hgap hC ENNReal.one_ne_top
  let H : ℝ := 1 / (32*((CF:ℝ)+1))
  have hH : 0 < H := by unfold H; positivity
  have hH' : H ≤ 1 := by
    unfold H
    rw [div_le_iff₀ (by positivity)]
    linarith [CF.2]
  refine ⟨C',hC',H,hH,?_⟩
  intro r hr b hb h hh t ht z kernel hK hfin
  have hh1 := hh.2.trans hH'
  have hsmall : ((CF:ℝ) + 2 * ((((2:ℕ):ℝ)-1)⁻¹ * (0:ℝ≥0))) * h^2 ≤ 1/32 := by
    simp only [NNReal.coe_zero,mul_zero,add_zero]
    have he : h ≤ 1 / (32*((CF:ℝ)+1)) := hh.2
    rw [le_div_iff₀ (by positivity)] at he
    have he' : h^2 ≤ h := pow_le_of_le_one hh.1.le hh1 (by decide)
    nlinarith [mul_le_mul_of_nonneg_left he' CF.2,hh.1]
  have hχ : LipschitzWith 0 (KR K (fun _ => 0) 1) := by
    have he : KR K (fun _ => 0) 1 = fun _ => 0 := by
      funext x
      simp [KR,show d ≠ 2 by omega]
    rw [he]; exact LipschitzWith.const _
  exact hwin (free_pair_path hd3 hZ ht (le_max_right _ _)) hχ (by omega)
    (sub_le_comm.mpr (le_max_left _ _)) hsmall (E:=0)
    (by intro y; simp [KR,show d ≠ 2 by omega]) (by simpa using hb.1.le)
    hr.1 (by linarith [hr.2]) (le_max_right _ _) (max_le (by linarith [hh.1]) ht.1)
    ht.2 hh1 hb.1 hb.2 fastLag_majorized z hK (by intro he; omega) hfin

#print axioms fastLag_one
end KineticRiesz.Pro.MainC

-- MainCSameLagSplit.lean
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

def radialCap (A α : ℝ) (y x : Pos d) :=
  ENNReal.ofReal A * (1+ENNReal.ofReal (‖x-y‖^(-α)))

theorem lag_split (x y : Phase d) (ht : Continuous (fun q : ℝ × ℝ × Phase d =>
    flowAt Zf q.1 q.2.1 q.2.2))
    {A c : ℝ}
    (hk : ‖(kick K g x y).2‖ₑ ≤ radialCap c α y.1 x.1) :
    ENNReal.ofReal A * ENNReal.ofReal (r^(-α)) * ‖(kick K g x y).2‖ₑ *
      (∫⁻ u in Icc u₀ t, (closedBall (0:Pos d) (3*r)).indicator 1
          ((flowAt Zf u t x).1 - (flowAt Zf u t y).1) *
          ENNReal.ofReal ((S x+S y)*((t-u)/r))) ≤
    ENNReal.ofReal A * (radialCap c α y.1 x.1 * fastLag Zf u₀ t r α S (x,y) +
      radialCap c α x.1 y.1 * fastLag Zf u₀ t r α S (y,x)) := by
  let J := fun (x y : Phase d) u => (closedBall (0:Pos d) (3*r)).indicator (1 : Pos d → ℝ≥0∞)
    ((flowAt Zf u t x).1 - (flowAt Zf u t y).1)
  let F := fun (x y : Phase d) u => J x y u * ENNReal.ofReal (S x*((t-u)/r))
  have hm (v : Phase d) : Measurable (fun u => flowAt Zf u t v) :=
    ht.measurable.comp (show Measurable (fun u : ℝ => (u,t,v)) by fun_prop)
  have hm' : Measurable (F x y) :=
    ((measurable_one.indicator measurableSet_closedBall).comp ((hm x).fst.sub (hm y).fst)).mul
      (by fun_prop)

  have he (u) : J x y u = J y x u := by
    unfold J
    simp only [indicator, Pi.one_apply, mem_closedBall_zero_iff,norm_sub_rev (flowAt Zf u t x).1]
  have hf (u) : J x y u * ENNReal.ofReal ((S x+S y)*((t-u)/r)) ≤ F x y u + F y x u := by
    unfold F
    rw [← he u, ← mul_add, add_mul]
    exact mul_le_mul' le_rfl ENNReal.ofReal_add_le
  refine le_trans (mul_le_mul' (mul_le_mul' le_rfl hk) (lintegral_mono hf)) ?_
  rw [lintegral_add_left hm']
  have hrev : radialCap c α x.1 y.1 = radialCap c α y.1 x.1 := by
    unfold radialCap; rw [norm_sub_rev]
  rw [hrev]
  change _ ≤ ENNReal.ofReal A * (radialCap c α y.1 x.1 *
        (ENNReal.ofReal (r^(-α)) * ∫⁻ u in Icc u₀ t, F x y u) +
      radialCap c α y.1 x.1 * (ENNReal.ofReal (r^(-α)) * ∫⁻ u in Icc u₀ t, F y x u))
  exact le_of_eq (by ring)

theorem radial_bound {s CK : ℝ} (hd : 2 ≤ d) (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hα : 1+s ≤ α) {CF : ℝ≥0} (hF : ∀ x, ‖vlasovForce K g x‖ ≤ CF) (x y : Phase d) :
    ‖(kick K g x y).2‖ₑ ≤ radialCap (|CK|+‖K 0‖+CF) α y.1 x.1 := by
  unfold radialCap
  rw [← ofReal_norm,← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
  have hx := kernel_envelope hd hs hKb hα (x.1-y.1)
  rw [add_mul (|CK|+‖K 0‖)]
  exact add_le_add hx ((hF x.1).trans (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (by positivity))))

#print axioms lag_split
end KineticRiesz.Pro.MainC

-- MainCSameOrderBound.lean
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

theorem fastLag_both {μ : Measure (Phase d)} [IsProbabilityMeasure μ]
    {G : Phase d × Phase d → ℝ≥0∞} {F : Phase d × Phase d → ℝ≥0∞}
    {A : ℝ} (hF : Measurable F) (h : ∀ z, (∫⁻ v, F (v,z) ∂μ) ≤ C)
    (hG : ∀ z, G z ≤ ENNReal.ofReal A * (F z + F z.swap)) :
    ∫⁻ z, G z ∂μ.prod μ ≤ ENNReal.ofReal A * (C+C) := by
  refine (lintegral_mono hG).trans ?_
  have hF' : Measurable (fun p : Phase d × Phase d => F p.swap) := hF.comp measurable_swap
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left hF,
    lintegral_prod_symm _ hF.aemeasurable,lintegral_prod _ hF'.aemeasurable]
  have hi := (lintegral_mono h (μ:=μ)).trans_eq (by simp : ∫⁻ _ : Phase d, C ∂μ = C)
  exact mul_le_mul' le_rfl (add_le_add hi hi)

theorem pos_diag_of_point (hd3 : 3 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {e δ : ℝ} (hα : 1+s ≤ alpha d e) (hg : SameGap d (alpha d e) δ)
    (hpoint : ∃ A : ℝ, 0 ≤ A ∧ ∀ r ∈ Ioc (0:ℝ) (1/2), ∀ b ∈ Ioc (0:ℝ) 1, ∀ h > 0,
      ∀ t ∈ Icc (0:ℝ) T,
      Measurable (fun z : Phase d × Phase d => posAccel K χ ψ r b h f a₀ Zf t z.1 z.2 z.2) ∧
      ∀ x y, ‖posAccel K χ ψ r b h f a₀ Zf t x y y‖ₑ ≤
        ENNReal.ofReal A * ENNReal.ofReal (r^(-alpha d e)) * ‖(kick K (f t) x y).2‖ₑ *
        ∫⁻ u in Icc (max (t-h) 0) t, (closedBall (0:Pos d) (3*r)).indicator 1
          ((flowAt Zf u t x).1 - (flowAt Zf u t y).1) *
          ENNReal.ofReal (((aAt a₀ Zf t x+b)⁻¹+(aAt a₀ Zf t y+b)⁻¹)*((t-u)/r))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ hbar > 0, ∀ r ∈ Ioc (0:ℝ) (1/2), ∀ b ∈ Ioc (0:ℝ) 1, ∀ h ∈ Ioc (0:ℝ) hbar,
      ∀ t ∈ Icc (0:ℝ) T, ∫⁻ z, ‖posAccel K χ ψ r b h f a₀ Zf t z.1 z.2 z.2‖ₑ
        ∂(densMeas (f t)).prod (densMeas (f t)) ≤ ENNReal.ofReal (C*r^δ) := by
  have hd : 2 ≤ d := by omega
  obtain ⟨A,hA,hbound⟩ := hpoint
  obtain ⟨CF,hCF⟩ := KineticRiesz.Impl.LaneA.ForceC1.forceC1 hd hK2 hs hKb hr hw hsol
  obtain ⟨_,_,hG⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  have hct := (flowAt_regular hd hK2 hs hKb hr hw hsol hZ).2.1
  let c := |CK|+‖K 0‖+CF
  have hαd : alpha d e < d := by linarith [hg.long hd3,hg.pos]
  obtain ⟨C,hC,hk⟩ := decay_of_envelope (by omega : 1 ≤ d) (by linarith : 0 ≤ alpha d e)
    hαd (ENNReal.ofReal_ne_top (r:=c))
  obtain ⟨C',hC',H,hH,hfree⟩ := fastLag_one hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hd3 hg hC
  refine ⟨A*(C'+C').toReal,by positivity,H,hH,?_⟩
  intro r hr' b hb h hh t ht
  have hfb (x) : ‖vlasovForce K (f t) x‖ ≤ CF := ((hCF t ht).2.1 x).1
  have hprob := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  let S := fun x => (aAt a₀ Zf t x+b)⁻¹
  let F := fun z : Phase d × Phase d => radialCap c (alpha d e) z.2.1 z.1.1 *
    fastLag Zf (max (t-h) 0) t r (alpha d e) S z
  have hS : Measurable S := ((hG t ht).1.continuous.measurable.add_const _).inv
  have hF : Measurable F := by
    unfold F radialCap
    exact Measurable.mul (by fun_prop) (fastLag_measurable hct hS)
  have hi (z : Phase d) : (∫⁻ v, F (v,z) ∂densMeas (f t)) ≤ C' * ENNReal.ofReal (r^δ) := by
    refine hfree r hr' b hb h hh t ht z (kernel:=radialCap c (alpha d e) z.1)
      (hk _ _ ?_ fun x => le_rfl) ?_
    · unfold radialCap; fun_prop
    · intro x
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ENNReal.ofReal_ne_top⟩)
  refine le_trans (fastLag_both (A:=A) hF hi ?_) ?_
  · intro z
    exact ((hbound r hr' b hb h hh.1 t ht).2 z.1 z.2).trans
      (lag_split (S:=S) z.1 z.2 hct (radial_bound hd hs hKb hα hfb z.1 z.2))
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hA,
    ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hC',hC'⟩)]
  exact le_of_eq (by ring)

#print axioms pos_diag_of_point
end KineticRiesz.Pro.MainC

-- MainCSameOrder.lean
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

theorem pos_diag (hd3 : 3 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    {e δ : ℝ} (hα : 1+s ≤ alpha d e) (hg : SameGap d (alpha d e) δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ hbar > 0, ∀ r ∈ Ioc (0:ℝ) (1/2), ∀ b ∈ Ioc (0:ℝ) 1, ∀ h ∈ Ioc (0:ℝ) hbar,
      ∀ t ∈ Icc (0:ℝ) T, ∫⁻ z, ‖posAccel K χ ψ r b h f a₀ Zf t z.1 z.2 z.2‖ₑ
        ∂(densMeas (f t)).prod (densMeas (f t)) ≤ ENNReal.ofReal (C*r^δ) := by
  have hd : 2 ≤ d := by omega
  exact pos_diag_of_point hd3 hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hα hg
    (pos_diag_point hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hα)

#print axioms pos_diag
end KineticRiesz.Pro.MainC
