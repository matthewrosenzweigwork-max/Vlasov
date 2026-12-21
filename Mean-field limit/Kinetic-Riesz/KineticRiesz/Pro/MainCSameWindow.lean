module

public import KineticRiesz.Pro.MainCSameWeighted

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

theorem current_deriv_window (hd : 2 ≤ d) (hgap : SameGap d α δ)
    {M A : ℝ} (hC : C ≠ ⊤) (hB : B ≠ ⊤) (hW : W ≠ ⊤) :
    ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧ ∀ {K : Pos d → Pos d} {χ : Pos d → ℝ}
    {f : ℝ → Phase d → ℝ} {N : ℕ} {R u₀ t h r : ℝ} {L LR : ℝ≥0}
    {P : Phase d × Phase d → ℝ → Phase d × Phase d}
    {S : Phase d → ℝ} {D : Phase d × Phase d → ℝ≥0∞}
    (hP : IsPairPath K χ f N R u₀ t P)
    (hF : ∀ v ∈ Icc u₀ t, LipschitzWith L (vlasovForce K (f v)))
    (hKR : LipschitzWith LR (KR K χ R)) (hN : 2 ≤ N) (htu : t - u₀ ≤ h)
    (hsmall : ((L : ℝ) + 2 * (((N : ℝ) - 1)⁻¹ * LR)) * h ^ 2 ≤ 1 / 32)
    {wt : Phase d → ℝ} {m : Pos d → ℝ} {Pd : ℝ}
    (hw : Measurable wt) (hm : Measurable m) (hi : Integrable m)
    (hmM : ∀ v, 0 ≤ m v ∧ m v ≤ M) (hmI : ∫ v, m v ≤ A) (hPd : 0 ≤ Pd)
    (henv : ∀ x v v' : Pos d, ‖v'-v‖ ≤ Pd → wt (x,v') ≤ m v)
    (hdrift : ∀ u ∈ Icc u₀ t, ∀ zz : Phase d × Phase d,
      ‖((P zz u).1.2 - (P zz u).2.2) - (zz.1.2 - zz.2.2)‖ ≤ Pd)
    (hr : 0 < r) (hr1 : r ≤ 1) (hut : u₀ ≤ t) (hh1 : h ≤ 1)
    (hg : ∀ w, 0 ≤ f t w) (hgm : Measurable (f t)) (hS : ∀ w, 0 ≤ S w)
    (h₁ : ∀ w, ENNReal.ofReal (f t w * S w) ≤ W * ENNReal.ofReal (wt w))
    (h₂ : ∀ w, ENNReal.ofReal (f t w * S w^2) ≤ W * ENNReal.ofReal (wt w))
    (hD : SameMajorized D P u₀ t r α S B)
    (z : Phase d) {kernel : Pos d → ℝ≥0∞} (hK : PairDecay kernel z.1 C α)
    (hsupp : d = 2 → ∀ x, 2*r^(0.46:ℝ) < ‖x-z.1‖ → kernel x = 0)
    (hfin : ∀ x, kernel x ≠ ⊤),
    ∫⁻ w, kernel w.1 * D (w,z) ∂densMeas (f t) ≤ C' * ENNReal.ofReal (r^δ) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨U,hU,hU'⟩ := hit_mass hd1 (p:=0) le_rfl (by linarith) M A
  obtain ⟨V,hV,hV'⟩ := hit_mass hd1 (p:=2-δ) (by linarith [hgap.small])
    (by linarith [hgap.pos]) M A
  have hcU := ENNReal.mul_ne_top hC hU
  have hcV := ENNReal.mul_ne_top hC hV
  refine ⟨B*W*((3 * diagConst C U + diagConst C V) * ENNReal.ofReal (1/δ)),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hB hW)
      (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hcU,hcU⟩),
         ENNReal.add_ne_top.mpr ⟨hcV,hcV⟩⟩) ENNReal.ofReal_ne_top),?_⟩
  intro K χ f N R u₀ t h r L LR P S D hP hF hKR hN htu hsmall wt m Pd
    hw hm hi hmM hmI hPd henv hdrift hr hr1 hut hh1 hg hgm hS h₁ h₂ hD z kernel hK hsupp hfin
  have hPc := pairPath_continuousOn (fun u hu => hF u (Ioc_subset_Icc_self hu)) hKR hN hP
  exact deriv_force_l1 z hD hK hsupp
    (fun u hu hu' => hU' hP hF hKR hN htu hsmall hw hm hi hmM hmI hPd henv (hdrift u hu)
      hu hu' hr z)
    (fun u hu hu' => hV' hP hF hKR hN htu hsmall hw hm hi hmM hmI hPd henv (hdrift u hu)
      hu hu' hr z)
    hd hgap hr hr1 hut (htu.trans hh1) hw hPc hg hgm hS h₁ h₂ hB hW hfin

#print axioms current_deriv_window

end KineticRiesz.Pro.MainC
