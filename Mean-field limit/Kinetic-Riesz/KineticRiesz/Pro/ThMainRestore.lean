module

public import KineticRiesz.Pro.ThMainFirst
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

variable {a : ℝ} {u w : Phase d → ℝ}

theorem le_from_dom (ha : 0 < a) (hum : Measurable u)
    (hf : IsProbDensity f) (hd : ENNReal.ofReal a • densMeas u ≤ densMeas f) :
    ∀ᵐ z ∂volume, a * u z ≤ f z := by
  have h : (fun z => ENNReal.ofReal (a * u z)) ≤ᵐ[volume] fun z => ENNReal.ofReal (f z) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_const.mul hum).ennreal_ofReal
    intro U hU _
    have h := hd U
    simp only [Measure.smul_apply,smul_eq_mul,densMeas,withDensity_apply _ hU] at h
    change (∫⁻ z in U, ENNReal.ofReal (a * u z)) ≤ _
    simp only [ENNReal.ofReal_mul ha.le,lintegral_const_mul _ hum.ennreal_ofReal]
    exact h
  filter_upwards [h] with z hz
  exact (ENNReal.ofReal_le_ofReal_iff (hf.1 z)).mp hz

theorem restored_entropy {P : Measure (Config d k)} [IsProbabilityMeasure P]
    (hf : IsProbDensity f) (hw : IsProbDensity w) (ha : 0 < a) (ha1 : a < 1)
    (hr : ENNReal.ofReal (1-a) • densMeas w ≤ densMeas f) :
    klDiv (blend a P (prodLaw w k)) (prodLaw f k) ≤
      klDiv P (prodLaw f k) + ENNReal.ofReal (k * Real.binEntropy a) := by
  have := restore_densMeas_isProb hw
  have := restore_densMeas_isProb hf
  have hb : 0 < 1-a := sub_pos.2 ha1
  have hb1 : 1-a < 1 := sub_lt_self _ ha
  have h0 : ((ENNReal.ofReal (1-a))⁻¹)^k ≠ 0 :=
    pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
  have hfin : ((ENNReal.ofReal (1-a))⁻¹)^k ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hb).ne')
  unfold prodLaw
  by_cases htop : klDiv P (Measure.pi fun _ => densMeas f) = ⊤
  · simp [htop]
  have hac := (klDiv_ne_top_iff.1 htop).1
  have hkm := restore_klDiv_mix_upper P (Measure.pi fun _ : Fin k => densMeas w)
    (Measure.pi fun _ => densMeas f) hac h0 hfin (pi_dom hb hr k) hb hb1
  rw [sub_sub_cancel,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofReal hb.le,Real.log_pow] at hkm
  refine hkm.trans (add_le_add (mul_le_of_le_one_left zero_le (by simpa using ha1.le)) ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← restore_binEntropy_eq, Real.log_inv]
  have h: 0 ≤ a * (k * (-Real.log a)) := by
    have := Real.log_nonpos ha.le ha1.le
    exact mul_nonneg ha.le (mul_nonneg (Nat.cast_nonneg _) (neg_nonneg.mpr this))
  linarith


theorem one_marginal {P : Measure (Config d N)} (hN : 1 ≤ N) (hf : IsProbDensity f)
    (h1 : P.map (fun Z => Z ⟨0,hN⟩) = densMeas f) :
    margLE 1 hN P = prodLaw f 1 := by
  have := restore_densMeas_isProb hf
  unfold prodLaw
  refine (Measure.pi_eq fun U hU => ?_).symm
  have he : (fun Z : Config d N => fun i : Fin 1 => Z (Fin.castLE hN i)) ⁻¹' univ.pi U =
      (fun Z => Z ⟨0,hN⟩) ⁻¹' U 0 := by
    ext Z
    simp only [Set.mem_preimage, mem_univ_pi]
    exact ⟨fun h => h 0,fun h i => by fin_cases i; exact h⟩
  have hm : Measurable fun Z : Config d N => fun i : Fin 1 => Z (Fin.castLE hN i) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  rw [margLE,Measure.map_apply hm (MeasurableSet.univ_pi hU),he,Fintype.prod_unique,← h1,
    Measure.map_apply (measurable_pi_apply (X:=fun _ : Fin N => Phase d) ⟨0,hN⟩) (hU default)]
  try rfl

def niceQ (Q : Config d N → ℝ) : Prop :=
  (∀ Z, 0 ≤ Q Z) ∧ IsProbabilityMeasure (configMeas Q) ∧
    IsSymmetric (configMeas Q) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Q ∧ HasCompactSupport Q

def rawQ (f : Phase d → ℝ) (a : ℝ) (P : Measure (Config d N)) : Prop :=
    ∃ hN : 1 ≤ N, ∃ A : Config d N → ℝ, IsProbabilityMeasure (configMeas A) ∧
      IsSymmetric (configMeas A) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A ∧ HasCompactSupport A ∧
      (∀ Z, 0 ≤ A Z) ∧ configMeas A = P ∧
      ENNReal.ofReal a • (configMeas A).map (fun x => x ⟨0,hN⟩) ≤ densMeas f


open KineticRiesz.Impl.LaneG.Failure

theorem correct (hf : IsRotationAdmissible s q hq f)
    (hfs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfc : HasCompactSupport f)
    (ha : 0 < a) (ha1 : a < 1) (P : Measure (Config d N)) :
    ∃ (Q : Config d N → ℝ) (w : Phase d → ℝ), niceQ Q ∧ IsProbDensity w ∧
      ENNReal.ofReal (1-a) • densMeas w ≤ densMeas f ∧
      (∀ hN : 1 ≤ N, margLE 1 hN (configMeas Q) = prodLaw f 1) ∧
      (rawQ f a P → configMeas Q = blend a P (prodLaw w N)) := by
  by_cases h : rawQ f a P
  · obtain ⟨hN,A,hp,hy,hs,hc,ha0,rfl,h1⟩ := h
    cases N with
    | zero => omega
    | succ N =>
      obtain ⟨hu,huc⟩ := marginal0_prob hc hs ha0
      have hus := marginal0_smooth hc hs
      have he := marginal0_law hc hs ha0
      change ENNReal.ofReal a • (configMeas A).map (fun x => x 0) ≤ densMeas f at h1
      rw [he] at h1
      obtain ⟨w,hw,hwm,hmix,hreg⟩ := restored_regular hf hu hus huc ha ha1
        (le_from_dom ha hus.continuous.measurable hf.1 h1)
      have hQp := mix_props ha ha1 hs.continuous.measurable ha0 hy hw hwm
      have hQr := (hreg _ A ha0 hs hc).2.2.2.2.2
      have hQ := mix_eq ha ha1 hs.continuous.measurable ha0 hw
      have hb : blend a (densMeas (marginal0 A)) (densMeas w) = densMeas f :=
        (blend_dens ha ha1 hus.continuous.measurable hu.1 hw.1 hmix).symm

      refine ⟨mix a A w,w,⟨hQp.2.1,hQp.2.2.1,hQp.2.2.2,hQr.1 hfs,hQr.2 hfc⟩,hw,?_,?_,fun _ => hQ⟩
      · rw [← hb]
        exact fun U => le_add_self
      · intro hn
        rw [hQ,blend_marg _ hw,one_marginal hn hu he]
        exact prod_one_blend hu hw hf.1 hb
  have := restore_densMeas_isProb hf.1
  have he : configMeas (prodDensity (N:=N) f) = prodLaw f N :=
    (Impl.LaneE.Criterion.prodLaw_eq_withDensity hf.1 N).symm
  have hh := isCcProbDensity_prodDens hf.1 hfs hfc N
  refine ⟨prodDensity f,f,?_,hf.1,?_,?_,fun h' => (h h').elim⟩
  · unfold niceQ
    rw [he]
    exact ⟨hh.2.2.1, by unfold prodLaw; infer_instance, prod_symm _ hf.1, hh.1, hh.2.1⟩
  · intro U
    rw [Measure.smul_apply,smul_eq_mul]
    exact mul_le_of_le_one_left zero_le (by simpa using sub_le_self (1:ℝ) ha.le)
  · intro hN
    rw [he]
    exact restore_margLE_pi (densMeas f) hN

#print axioms correct

theorem correctAll (hf : IsRotationAdmissible s q hq f)
    (hfs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfc : HasCompactSupport f)
    {b : ℕ → ℝ} {P : (n : ℕ) → Measure (Config d n)}
    (hb : ∀ n, 0 < b n) (hb1 : ∀ n, b n < 1) (ht : Tendsto b atTop (𝓝 0))
    (hP : ∀ᶠ n in atTop, rawQ f (1-b n) (P n))
    (hi : ∀ k, 1 ≤ k → Tendsto (fun n => klDiv (marg k n (P (k+n))) (prodLaw f k))
      atTop (𝓝 0)) :
    ∃ (Q : (n : ℕ) → Config d n → ℝ) (w : ℕ → Measure (Phase d)),
      (∀ n, niceQ (Q n)) ∧ InitCond f (fun n => configMeas (Q n)) ∧
      (∀ n, IsProbabilityMeasure (w n)) ∧ (∀ n, ENNReal.ofReal (b n) • w n ≤ densMeas f) ∧
      ∀ᶠ n in atTop, configMeas (Q n) ≤ (1 : ℝ≥0∞) • P n +
        ENNReal.ofReal (b n) • Measure.pi (fun _ : Fin n => w n) := by
  let a := fun n => 1-b n
  have ha (n) : 0 < a n := sub_pos.2 (hb1 _)
  have ha1 (n) : a n < 1 := sub_lt_self _ (hb _)
  have hae (n) : 1-a n = b n := sub_sub_cancel _ _
  choose Q w hQ hw hwle hQ1 hQe using fun n =>
    correct hf hfs hfc (ha n) (ha1 n) (P n)
  refine ⟨Q,fun n => densMeas (w n),hQ,?_,fun n => restore_densMeas_isProb (hw n),
    fun n => hae n ▸ hwle n,?_⟩

  · refine ⟨fun n => hQ1 _ (Nat.le_add_right 1 n),?_⟩
    intro k hk
    have hkn : Tendsto (fun n => k+n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_left n k) tendsto_id
    have hat : Tendsto a atTop (𝓝 1) := by simpa [a] using ht.const_sub 1
    have hb' : Tendsto (fun n => ENNReal.ofReal (k * Real.binEntropy (a (k+n)))) atTop (𝓝 0) := by
      simp_rw [ENNReal.ofReal_mul (Nat.cast_nonneg k)]
      simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal k)
        (entropy_tendsto _ (hat.comp hkn)) (Or.inr ENNReal.ofReal_ne_top)
    have hsum := (hi k hk).add hb'
    rw [zero_add] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hkn.eventually hP] with n hn
    have hp : IsProbabilityMeasure (P (k+n)) := by
      obtain ⟨_,A,hp,_,_,_,_,e,_⟩ := hn
      exact e ▸ hp
    have : IsProbabilityMeasure (marg k n (P (k+n))) := by unfold marg; infer_instance
    rw [hQe _ hn]
    have h := restored_entropy (P:=marg k n (P (k+n))) hf.1 (hw (k+n)) (ha (k+n)) (ha1 (k+n)) (hwle (k+n))
    exact (congrArg (fun L => klDiv L (prodLaw f k))
      (blend_marg (a:=a (k+n)) (P (k+n)) (hw (k+n)) (Nat.le_add_right k n))).le.trans h
  filter_upwards [hP] with n hn
  rw [hQe _ hn,blend,hae,one_smul]
  refine add_le_add ?_ le_rfl
  intro U
  rw [Measure.smul_apply,smul_eq_mul]
  exact mul_le_of_le_one_left zero_le (by simpa using (ha1 n).le)

#print axioms correctAll
