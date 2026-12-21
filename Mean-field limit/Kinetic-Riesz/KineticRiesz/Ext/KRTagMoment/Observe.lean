module
public import KineticRiesz.Ext.KRTagMoment.Aggregate
public import KineticRiesz.Ext.SMean.Tail
public import KineticRiesz.Ext.KRTight.TransferJN
public import KineticRiesz.Ext.KRTagged.Along
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct

variable {d k : ℕ} {T : ℝ≥0} {K : Pos d → Pos d} {f : ℝ → Phase d → ℝ}
    {χ : Pos d → ℝ} {β : ℝ}
    {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
    {Kl : ℕ → Pos d → Pos d}

def totalCost (K : Pos d → Pos d) (χ : Pos d → ℝ) (Kl : ℕ → Pos d → Pos d)
    (f : ℝ → Phase d → ℝ)
    (Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d) (β : ℝ)
    (a m : ℕ → ℕ) (i : Fin k) (n : ℕ) (Z : Config d (k+n)) :=
  (∫⁻ u in Icc (0:ℝ) T, retainedObservation K χ f Zf β (a n) (m n) (Fin.castAdd n i) Z (clampT T u)) +
    ((∫⁻ u in Icc (0:ℝ) T, ENNReal.ofReal (smoothCost K χ Kl f T a i n (clampT T u)
        (particlePath (newtonField K) T Z (clampT T u)))) +
      (∫⁻ u in Icc (0:ℝ) T, ENNReal.ofReal (shortCost K χ f T m i n (clampT T u)
        (particlePath (newtonField K) T Z (clampT T u)))))

theorem observe_transfer {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ)
    {α β ε p γ : ℝ} (hp : TaggedPowers d s α β ε p γ)
    {Kl : ℕ → Pos d → Pos d} (hKl : IsSmoothTruncation K χ Kl)
    (a m : ℕ → ℕ) (i : Fin k) (ha : Tendsto a atTop atTop)
    (hm : Tendsto (fun n => Real.sqrt (k+n:ℕ) * ((1/2:ℝ)^(m n))^((d:ℝ)-α)) atTop (𝓝 0))
    {r : ℕ → ℝ≥0∞} (hr0 : Tendsto r atTop (𝓝 0))
    (hcost : ∀ᶠ n in atTop, ∀ (t : Icc (0:ℝ) T) (i : Fin (k+n)),
        eLpNorm (cost K χ f Zf β (a n) (m n) i t) 1 (prodLaw (f t) (k+n)) ≤ r n) :
    let H := fun n => retainedObservation K χ f Zf β (a n) (m n) (Fin.castAdd n i)
    (∀ δ : ℝ≥0∞, 0 < δ → Tendsto (fun n => prodLaw f₀ (k+n)
      {Z | δ ≤ totalCost K χ Kl f Zf β a m i n Z}) atTop (𝓝 0)) ∧
    (∀ t : Icc (0:ℝ) T, ∀ δ : ℝ≥0∞, 0 < δ → Tendsto (fun n => prodLaw f₀ (k+n)
      {Z | δ ≤ H n Z t}) atTop (𝓝 0)) ∧
    (∀ δ : ℝ≥0∞, 0 < δ → Tendsto (fun n => prodLaw f₀ (k+n)
      {Z | δ ≤ ∫⁻ u in Icc (0:ℝ) T, H n Z (clampT T u)}) atTop (𝓝 0)) := by
  intro H
  let G := fun n => cost K χ f Zf β (a n) (m n) (Fin.castAdd n i)
  have hmG (n) : Measurable (Function.uncurry (G n)) := by
    unfold G Function.uncurry cost
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    have hc := Material.center_cont hd hK2 hs hKb hr hw hf hsol hZ hχ
      (by positivity : 0 < (1/2:ℝ)^j) (by positivity : 0 < ((1/2:ℝ)^j)^β)
    exact fee_meas (measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn)
      (continuous_actual_force hd hK2 hs hKb hr hw hsol)
      (b:=Bpair K χ f Zf β j) (a:=Apair K χ f Zf β j) hc.2 hc.1 _
  have hpG (n t Z) : 0 ≤ G n t Z := Finset.sum_nonneg fun _ _ => by unfold fee; positivity
  have hG : ∀ᶠ n in atTop, ∀ t, eLpNorm (G n t) 1 (prodLaw (f t) (k+n)) ≤ r n :=
    hcost.mono fun n h t => h t _
  have htot := cost_transfer hd hK2 hs hKb hr hw hf hT0 hT hsol k G hmG hpG hr0 hG
  have hpt := cost_transfer_point hd hK2 hs hKb hr hw hf hT0 hT hsol k G hmG hpG hr0 hG
  have hsm := smooth_transfer hd hK2 hs hKb hr hw hf hT0 hT hsol hχ hKl a i ha
  have hsh := short_transfer hd hK2 hs hKb hr hw hf hT0 hT hsol hχ hp.hs hp.hα m i hm
  exact ⟨prob_add htot (prob_add hsm hsh),hpt,htot⟩

#print axioms observe_transfer
end KineticRiesz.Pro.Tagged
