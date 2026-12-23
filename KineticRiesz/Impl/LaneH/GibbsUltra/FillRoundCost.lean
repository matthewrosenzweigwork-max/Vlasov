module
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillRoundSplit
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillRoundBlock
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillPairStage
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory ProbabilityTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH KineticRiesz.LaneG
open KineticRiesz.Pro.Round KineticRiesz.Pro.Round.Recovery KineticRiesz.LaneG.Scaling
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneG.Perturb
open KineticRiesz.Impl.LaneG.Round KineticRiesz.Impl.LaneC.FailIII InformationTheory
open scoped ENNReal
variable {d : ℕ}
variable {s lam a b c η u V W₀ R r K U : ℝ}
variable {D : FailData d} {E : ℕ → ℕ → ℝ}
variable {Y : ℕ → (n : ℕ) → (Fin n → Param d) → Config d (2*n)}

def Vpair (s : ℝ) (Z : Config d 2) : ℝ :=
  rieszPotential s ((Z 0).1-(Z 1).1)

theorem Vpair_measurable (s : ℝ) : Measurable (Vpair (d := d) s) :=
  (Impl.LaneF.restore_measurable_rieszPotential s).comp
    ((measurable_pi_apply 0).fst.sub (measurable_pi_apply 1).fst)

theorem Vpair_nonneg (hs : 0 < s) (Z : Config d 2) : 0 ≤ Vpair s Z := by
  rw [Vpair,rieszPotential,ite_eq_right hs.ne']
  positivity

private theorem partner_term_real_small {s a C : ℝ} (hC : 0 < C) (hs : 0 < s)
    (has : a*s < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ _hen : 2 ≤ 2*n,
      let b : ℝ≥0∞ := (↑(2*n-1 : ℕ) : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal ((C*stepH a (2*n))^(-s)/s)
      b ≠ ∞ ∧ b.toReal ≤ ε := by
  have ht := (partner_rate_tendsto hC hs has).comp (tendsto_atTop_mono (fun n : ℕ => by omega :
    ∀ n : ℕ, n ≤ 2*n) tendsto_id)
  have ht' := ht.eventually (eventually_lt_nhds (show 0 < ε/2 by linarith))
  filter_upwards [ht'] with n hn hn2
  dsimp only
  have h2n : 1 ≤ 2*n-1 := by omega
  have hpos : 0 < ((2*n-1:ℕ):ℝ) := by exact_mod_cast h2n
  have hreal : ((2*n-1:ℕ):ℝ) = (2*n:ℕ)-1 := by
    simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ 2*n))
  have hx : 0 ≤ (C*stepH a (2*n))^(-s)/s :=
    div_nonneg (Real.rpow_nonneg (mul_nonneg hC.le (by unfold stepH; positivity)) _) hs.le
  refine ⟨ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast (by omega :
    2*n-1 ≠ 0))) ENNReal.ofReal_ne_top,?_⟩
  rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_ofReal hx]
  have hn0 : 0 < ((2*n:ℕ):ℝ) := by exact_mod_cast (show 0 < 2*n by omega)
  have hinv : (((2*n-1:ℕ):ℝ))⁻¹ ≤ 2*(((2*n:ℕ):ℝ))⁻¹ := by
    rw [inv_eq_one_div,inv_eq_one_div,mul_one_div,div_le_div_iff₀ hpos hn0,hreal]
    have hnn : (2:ℝ) ≤ ((2*n:ℕ):ℝ) := by exact_mod_cast hn2
    linarith
  have hn' : (((2*n:ℕ):ℝ))⁻¹ * ((C*stepH a (2*n))^(-s)/s) < ε/2 := hn
  calc
    _ ≤ (2*(((2*n:ℕ):ℝ))⁻¹) * (((C*stepH a (2*n))^(-s))/s) :=
      mul_le_mul_of_nonneg_right hinv hx
    _ ≤ ε := by linarith [hn']

theorem setup_fill_round_pair_cost (T : Setup D s lam a b c η u E V W₀ R r K U Y)
    (hg : GoodDom (failF D s) (fun j n => mixed D s lam (stepH a (2*n)) j
      (event D j a b c u (E j) V W₀ n) (Y j n)))
    {A : ℝ} (hA : 0 < A) (I : Finset (Fin d)) (q : ℕ → ℝ)
    (hWP : Integrable (Vpair s)
      (prodLaw (pushDens (phaseScale d hA.ne' hA.ne') (failF D s)) 2))
    (ε : ℝ) (hε : 0 < ε) :
    let F := pushDens (phaseScale d hA.ne' hA.ne') (failF D s)
    let H := fun j n => fillLaw (prodLaw F (2*n)) (fun Z i => roundX I (q n) (Z i))
      ((raw D s lam a b c u E V W₀ Y j n).map (scaleMap A A))
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ h : 2 ≤ 2*n,
      Integrable (Vpair s) (margLE 2 h (H j n)) ∧
      (∫ Z, Vpair s Z ∂margLE 2 h (H j n)) ≤ (∫ Z, Vpair s Z ∂prodLaw F 2) + ε := by
  intro F H
  classical
  let P := prodLaw F 2
  have hfc := isCcProbDensity_failF T.H.hd T.hD
  have hF := isProbDensity_of_isCcProbDensity (isCcProbDensity_f₀ hA hfc)
  have : IsProbabilityMeasure P := LaneE.prodLaw_isProbabilityMeasure hF _
  obtain ⟨pmin,hpm,hS⟩ := setup_fill_round_split T hg hA I q
  let Z := fun j n => if h : 2 ≤ 2*n then margLE 2 h (H j n) else P
  let b := fun n : ℕ => (↑(2*n-1 : ℕ) : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal ((A*(3*pmin*stepH a (2*n)/8))^(-s)/s)
  let ok := fun j n => ∃ G J : Measure (Config d 2),
    Z j n = G+J ∧ G ≤ (2:ℝ≥0∞) • P ∧ ∫⁻ W, ENNReal.ofReal (Vpair s W) ∂J ≤ b n
  let G := fun j n => if h : ok j n then h.choose else 0
  let J := fun j n => if h : ok j n then h.choose_spec.choose else 0
  have hS' : ∀ᶠ j in atTop, ∀ᶠ n in atTop, IsProbabilityMeasure (Z j n) ∧
      Z j n = G j n+J j n ∧ G j n ≤ (2:ℝ≥0∞) • P ∧
      (∫⁻ W, ENNReal.ofReal (Vpair s W) ∂J j n) ≤ b n := by
    filter_upwards [hS] with j hj
    filter_upwards [hj,eventually_ge_atTop (1:ℕ)] with n h hn
    have hn' : 2 ≤ 2*n := by omega
    obtain ⟨hprob,hG⟩ := h hn'
    have hok : ok j n := by
      simpa only [ok,Z,dite_eq_left hn',P,b,Vpair,H,F] using hG
    have hm : IsProbabilityMeasure (Z j n) := by
      simp only [Z,dite_eq_left hn']
      unfold margLE
      infer_instance
    simpa only [G,J,dite_eq_left hok] using And.intro hm hok.choose_spec.choose_spec
  have has : a*s < 1 := by
    have hd : (0:ℝ) < d := T.H.hs.trans T.H.hsd
    have ha : a*d < 1 := (lt_div_iff₀ hd).mp T.H.had
    exact (mul_lt_mul_of_pos_left T.H.hsd T.H.ha).trans ha
  have hrate (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, b n ≠ ∞ ∧ (b n).toReal ≤ δ := by
    have hh := partner_term_real_small (C := A*(3*pmin/8)) (by positivity) T.H.hs has δ hδ
    filter_upwards [hh,eventually_ge_atTop (1:ℕ)] with n hn hn1
    simpa only [b,show A*(3*pmin*stepH a (2*n)/8) =
      (A*(3*pmin/8))*stepH a (2*n) by ring] using hn (by omega)
  have hI (j n : ℕ) (h : ∫⁻ W, ENNReal.ofReal (Vpair s W) ∂J j n ≤ b n)
      (hb : b n ≠ ∞) :
      Integrable (Vpair s) (J j n) ∧ (∫ W, Vpair s W ∂J j n) ≤ (b n).toReal := by
    let i := ∫⁻ W, ENNReal.ofReal (Vpair s W) ∂J j n
    have hi : i ≠ ∞ := ne_top_of_le_ne_top hb h
    have hh := integrable_and_integral_of_lintegral (Vpair_measurable s).aestronglyMeasurable
      (Vpair_nonneg T.H.hs) (ENNReal.toReal_nonneg (a := i)) (ENNReal.ofReal_toReal hi).symm
    exact ⟨hh.1,hh.2.trans_le (ENNReal.toReal_mono hb h)⟩
  have hSplit : ∀ᶠ j in atTop, ∀ᶠ n in atTop, IsProbabilityMeasure (Z j n) ∧
      Z j n = G j n+J j n ∧ G j n ≤ (2:ℝ≥0∞) • P ∧ Integrable (Vpair s) (J j n) := by
    filter_upwards [hS'] with j hj
    filter_upwards [hj,hrate 1 zero_lt_one] with n hn hr
    exact ⟨hn.1,hn.2.1,hn.2.2.1,(hI j n hn.2.2.2 hr.1).1⟩
  have hTail (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∫ W, Vpair s W ∂J j n ≤ δ := by
    filter_upwards [hS'] with j hj
    filter_upwards [hj,hrate δ hδ] with n hn hr
    exact (hI j n hn.2.2.2 hr.1).2.trans hr.2
  have hKL (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      klDiv (Z j n) P ≤ ENNReal.ofReal δ := by
    have hh := setup_fill_round_block T hg hA (fun n => roundX I (q n)) (fun n => measurable_roundX I _)
      (by decide : 1 ≤ 2) δ hδ
    filter_upwards [hh] with j hj
    filter_upwards [hj,eventually_ge_atTop (1:ℕ)] with n hn hN
    have hN' : 2 ≤ 2*n := by omega
    simpa only [Z,dite_eq_left hN',P,F,H] using hn hN'
  have hh := twoStage_mean_upper P Z G J (Vpair_measurable s) (Vpair_nonneg T.H.hs) hWP
    (by norm_num : (2:ℝ≥0∞) ≠ ∞) hSplit hTail hKL ε hε
  filter_upwards [hh] with j hj
  filter_upwards [hj] with n hn h
  simpa only [Z,dite_eq_left h,P] using hn

end KineticRiesz.Impl.LaneH.GibbsUltra
