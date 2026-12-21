module
public import KineticRiesz.Ext.KRTagged.Weighted

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric Topology
open scoped Interval NNReal ENNReal
namespace KineticRiesz.Pro.Tagged.Material
open KineticRiesz.Pro.SF KineticRiesz.Fluct KineticRiesz.Pro.Fluct

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
    {L : ℝ≥0} {χ : Pos d → ℝ} {r h : ℝ}


def B (K : Pos d → Pos d) (χ : Pos d → ℝ) (f : ℝ → Phase d → ℝ)
    (Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d) (r h t : ℝ) :=
  Function.uncurry (centerSecond (f (clampT T t)) (scoreFreeB K χ Zf r h (clampT T t)))

def A (K : Pos d → Pos d) (χ : Pos d → ℝ) (f : ℝ → Phase d → ℝ)
    (Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d) (r h t : ℝ) :=
  Function.uncurry (centerSecond (f (clampT T t)) (scoreFreeA K χ Zf r h (clampT T t)))

def g (K : Pos d → Pos d) (χ : Pos d → ℝ) (f : ℝ → Phase d → ℝ)
    (Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d) (r t : ℝ)
    (p : Phase d × Phase d) (u : ℝ) :=
  source K χ f T r u (travel Zf u t p)

variable {M : ℝ} {D P : ℝ≥0}
    (H : Regular K χ f₀ f Zf r M D P)

include H

theorem Regular.wform (hh : 0 < h) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T)
    (p : Phase d × Phase d) :
    B K χ f Zf r h t p = win (g K χ f Zf r t p) h t ∧
    A K χ f Zf r h t p = avg (g K χ f Zf r t p) h t := by
  have ht' : (clampT T t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem T.2 ht)
  have h0 : max (t-h) 0 ≤ t := max_le (by linarith) ht.1
  have he : scoreFreeB K χ Zf r h (clampT T t) =
      weighted K χ Zf r (fun u => 1 - (t-u)/h) (max (t-h) 0) t := by
    funext x y
    rw [scoreFreeB,ht']; rfl
  have he' : scoreFreeA K χ Zf r h (clampT T t) =
      weighted K χ Zf r (fun _ => 1/h) (max (t-h) 0) t := by
    funext x y
    rw [scoreFreeA,ht',← intervalIntegral.integral_smul]; rfl
  unfold B A
  rw [he,he']
  constructor
  · exact H.center_weight h0 ht (q := fun u => 1 - (t-u)/h) (by fun_prop) p
  · unfold avg
    rw [← intervalIntegral.integral_smul]
    exact H.center_weight h0 ht (q := fun _ => 1/h) continuous_const p

theorem Regular.gcont : Continuous (fun p : (ℝ × Phase d × Phase d) × ℝ =>
    g K χ f Zf r p.1.1 p.1.2 p.2) :=
  by
    have h₁ : Continuous (fun p : (ℝ × Phase d × Phase d) × ℝ =>
        flow Zf p.2 p.1.1 p.1.2.1) :=
      H.zcont.comp (continuous_snd.prodMk (continuous_fst.fst.prodMk continuous_fst.snd.fst))
    have h₂ : Continuous (fun p : (ℝ × Phase d × Phase d) × ℝ =>
        flow Zf p.2 p.1.1 p.1.2.2) :=
      H.zcont.comp (continuous_snd.prodMk (continuous_fst.fst.prodMk continuous_fst.snd.snd))
    let U := fun p : (ℝ × Phase d × Phase d) × ℝ =>
      (p.2,flow Zf p.2 p.1.1 p.1.2.1,flow Zf p.2 p.1.1 p.1.2.2)
    have hu : Continuous U := continuous_snd.prodMk (h₁.prodMk h₂)
    have he := H.source.comp hu
    simpa only [U,Function.comp_def,Function.uncurry,g,travel] using he

theorem Regular.Acont (hh : 0 < h) :
    Continuous (Function.uncurry (A K χ f Zf r h)) := by
  let ι := fun p : ℝ × Phase d × Phase d => ((clampT T p.1 : ℝ),p.2)
  have hi : Continuous ι :=
    (continuous_subtype_val.comp ((continuous_projIcc (h := T.2)).comp continuous_fst)).prodMk
      continuous_snd
  have hg : Continuous (fun p : ℝ × Phase d × Phase d => avg (g K χ f Zf r p.1 p.2) h p.1) :=
    (continuous_const (y := (1:ℝ)/h)).smul (continuous_moving
      (g := fun (p : ℝ × Phase d × Phase d) => g K χ f Zf r p.1 p.2)
      H.gcont ((continuous_fst.sub (continuous_const (y := h))).sup (continuous_const (y := (0:ℝ)))) continuous_fst)
  refine (hg.comp hi).congr fun p => ?_
  have ht : clampT T (clampT T p.1) = clampT T p.1 := projIcc_val _ _
  simpa only [A,ht] using! (H.wform hh (clampT T p.1).2 p.2).2.symm

omit H in
theorem center_cont (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ}
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun a => f a) Zf)
    (hχ : KineticRiesz.Fluct.IsRadialCutoff χ) (hr₀ : 0 < r) (hh : 0 < h) :
    Continuous (fun p : Icc (0:ℝ) T × Phase d × Phase d =>
      centerSecond (f p.1) (scoreFreeA K χ Zf r h p.1) p.2.1 p.2.2) ∧
    Continuous (fun p : Icc (0:ℝ) T × Phase d × Phase d =>
      centerSecond (f p.1) (scoreFreeB K χ Zf r h p.1) p.2.1 p.2.2) := by
  obtain ⟨L,_,hL,_⟩ := LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (by linarith only [LaneA.one_add_lt_of_eqRange hr]) hw hsol
  have hv : ∀ a ∈ Icc (0:ℝ) T, LipschitzWith (max 1 L) (phaseFieldAt K f a) :=
    fun a ha => LaneA.phaseField_lipschitz (F := fun u => vlasovForce K (f u)) (t := a) (hL a ha)
  obtain ⟨_,_,_,H⟩ := regular hd hK2 hs hKb hr hw hf hsol hZ hv hχ hr₀
  have hg : Continuous (fun p : ℝ × Phase d × Phase d => win (g K χ f Zf r p.1 p.2) h p.1) :=
    continuous_moving (g := fun (p : ℝ × Phase d × Phase d) u =>
      (1 - (p.1-u)/h) • g K χ f Zf r p.1 p.2 u)
      ((show Continuous (fun q : (ℝ × Phase d × Phase d) × ℝ =>
        1 - (q.1.1-q.2)/h) by fun_prop).smul H.gcont)
      ((continuous_fst.sub (continuous_const (y := h))).sup (continuous_const (y := (0:ℝ)))) continuous_fst
  have hi : Continuous fun p : Icc (0:ℝ) T × Phase d × Phase d => ((p.1 : ℝ),p.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  constructor
  · refine ((H.Acont hh).comp hi).congr fun p => ?_
    have ht : clampT T (p.1:ℝ) = p.1 := projIcc_val _ _
    simp [Function.uncurry,A,ht]
  · refine (hg.comp hi).congr fun p => ?_
    have ht : clampT T (p.1:ℝ) = p.1 := projIcc_val _ _
    simpa only [B,ht] using! (H.wform hh p.1.2 p.2).1.symm

#print axioms center_cont
end KineticRiesz.Pro.Tagged.Material
