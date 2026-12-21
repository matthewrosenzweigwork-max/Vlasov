module

public import KineticRiesz.Pro.MainCSameWindow
public import KineticRiesz.Impl.LaneC.LemPairRow8

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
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

theorem weight_sigma_bounds {wt g a : Phase d → ℝ} {c b : ℝ} (hb : 0 < b)
    (hw : ∀ z, 0 ≤ wt z) (hg : ∀ z, 0 ≤ g z) (ha : IsLengthWitness wt g a c)
    (z : Phase d) :
    let σ := (a z+b)⁻¹
    ENNReal.ofReal (g z * σ) ≤ ENNReal.ofReal |c| * ENNReal.ofReal (wt z) ∧
    ENNReal.ofReal (g z * σ^2) ≤ ENNReal.ofReal |c| * ENNReal.ofReal (wt z) := by
  intro σ
  have hw' := hw z
  have ha' := ha.2.1 z
  have hp : 0 < a z+b := add_pos_of_nonneg_of_pos ha'.1 hb
  have hg' : g z ≤ |c| * wt z * a z^2 := by
    rcases (hg z).eq_or_lt with he | h
    · rw [← he]; positivity
    · exact (ha.2.2.2.1 z h).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) hw') (sq_nonneg _))
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  constructor <;> apply ENNReal.ofReal_le_ofReal <;> unfold σ
  · rw [← div_eq_mul_inv, div_le_iff₀ hp]
    exact hg'.trans (mul_le_mul_of_nonneg_left (by nlinarith [ha'.1,ha'.2]) (by positivity))
  · rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact hg'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha'.1 (le_add_of_nonneg_right hb.le) 2) (by positivity))

theorem weighted_window (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hgap : SameGap d α δ) (hC : C ≠ ⊤) (hB : B ≠ ⊤) :
    ∃ CF : ℝ≥0, ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧
    ∀ {N : ℕ} {R u₀ t h r b E : ℝ} {LR : ℝ≥0} {χ : Pos d → ℝ}
      {P : Phase d × Phase d → ℝ → Phase d × Phase d}
      {D : Phase d × Phase d → ℝ≥0∞},
      IsPairPath K χ f N R u₀ t P → LipschitzWith LR (KR K χ R) → 2 ≤ N → t-u₀ ≤ h →
      ((CF:ℝ) + 2 * (((N:ℝ)-1)⁻¹ * LR))*h^2 ≤ 1/32 →
      (∀ y, ‖((N:ℝ)-1)⁻¹ • KR K χ R y‖ ≤ E) → E*h ≤ b →
      0 < r → r ≤ 1 → 0 ≤ u₀ → u₀ ≤ t → t ≤ T → h ≤ 1 → 0 < b → b ≤ 1 →
      SameMajorized D P u₀ t r α (fun w => (aAt a₀ Zf t w+b)⁻¹) B →
      ∀ (z : Phase d) {kernel : Pos d → ℝ≥0∞}, PairDecay kernel z.1 C α →
      (d = 2 → ∀ x, 2*r^(0.46:ℝ) < ‖x-z.1‖ → kernel x = 0) → (∀ x, kernel x ≠ ⊤) →
      ∫⁻ w, kernel w.1 * D (w,z) ∂densMeas (f t) ≤ C' * ENNReal.ofReal (r^δ) := by
  obtain ⟨CF,hCF⟩ := KineticRiesz.Impl.LaneA.ForceC1.forceC1 hd hK2 hs hKb hr hw hsol
  obtain ⟨Cg,_,hG⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨Cm,M,_,_,hEnv⟩ := envelope_L1_Linfty hw
  let Pd : ℝ := 2*((CF:ℝ)+1)
  have hPd : 0 ≤ Pd := by unfold Pd; positivity
  obtain ⟨m,hmm,hmi,hmM,hmI,hEnv'⟩ := hEnv Pd hPd
  obtain ⟨C',hC',h⟩ := current_deriv_window hd hgap (M:=M) (A:=Cm*(1+Pd)^d) hC hB
    (ENNReal.ofReal_ne_top (r:=|Cg|))
  refine ⟨CF,C',hC',?_⟩
  intro N R u₀ t H r b E LR χ P D hP hKR hN htu hsmall hE hEb hr0 hr1 hu₀ hut htT hh1 hb hb1 hD z
    kernel hK hcut hfin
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
  exact h hP hF hKR hN htu hsmall hwt hmm hmi hmM hmI hPd (hEnv' t)
    (pair_drift_bound hP hFB hE hh1 htu hEb le_rfl hb1) hr0 hr1 hut hh1 (hsol.nonneg t ht)
    (hsol.regular t ht).1.continuous.measurable (fun z =>
      inv_nonneg.mpr (add_nonneg ((hG t ht).2.1.2.1 z).1 hb.le))
    (fun z => (hS z).1) (fun z => (hS z).2) hD z hK hcut hfin

#print axioms weighted_window

end KineticRiesz.Pro.MainC
