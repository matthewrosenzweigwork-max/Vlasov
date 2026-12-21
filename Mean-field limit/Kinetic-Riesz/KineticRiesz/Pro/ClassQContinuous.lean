module

public import KineticRiesz.Pro.ClassChainTri
public import KineticRiesz.Pro.ClassRetainedData
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst

variable {d n q : ℕ} {hq : 2*q ≤ d} {Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}

open KineticRiesz.Impl.LaneA.LemEstPicClass

theorem traj_both_joint (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
    (hb : BumpWith q hq c₀ h f₀) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (hTst : 0 ≤ Tst) (i : Fin n)
    {X : Type*} [TopologicalSpace X] {t u : X → ℝ} {z : X → Phase d}
    (ht : Continuous t) (hu : Continuous u) (hz : Continuous z) :
    Continuous (fun x => Ψ i (clampT Tst (t x)) (clampT Tst (u x)) (z x)) := by
  obtain ⟨K,_,hL⟩ := flow_dist_bound hd hs hsd hb hζ hΨ
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let y := clampT Tst (t x)
  have hy := clampT_mem hTst (t x)
  let g := fun p => Ψ i y (clampT Tst (t p)) (z x)
  let f := fun p => Ψ i y (clampT Tst (u p)) (z x)
  have hg : Continuous g := (traj_clamp_cont hΨ i hy (z x)).comp ht
  have hf : Continuous f := (traj_clamp_cont hΨ i hy (z x)).comp hu
  have early : g x = z x := congrFun (hΨ.flow_id i _ hy) (z x)
  have hc : Continuous (fun p => K * ‖z p - g p‖ + ‖f p - f x‖) := by fun_prop
  have hh := hc.tendsto x
  simp only [early, sub_self, norm_zero,mul_zero,add_zero] at hh
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) hh
  have ht' := clampT_mem hTst (t p)
  have hu' := clampT_mem hTst (u p)
  have h1 := hL i _ ht' _ hu' (z p) (g p)
  have he : Ψ i (clampT Tst (t p)) (clampT Tst (u p)) (g p) = f p :=
    congrFun (hΨ.flow_comp i _ hy _ ht' _ hu') (z x)
  rw [he] at h1
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f p) _).trans (add_le_add h1 le_rfl)

theorem continuous_avgU (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
    (hb : BumpWith q hq c₀ h f₀) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i j : Fin n)
    (hg : ∀ l, Continuous (fun p : ℝ × Phase d => h (Ψ l (clampT Tst p.1) 0 p.2)))
    {χ φ : ℝ → ℝ} {H b T : ℝ}
    (hχ : Continuous χ) (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0)
    (hH : 0 ≤ H) (hb' : 0 < b) (hφ : Continuous φ) (hsupp : ∀ r, φ r ≠ 0 → r ∈ Icc (1/2 : ℝ) 2)
    (hT : 0 ≤ T) (hwin : T + Real.sqrt b ≤ Tst) :
    ContinuousOn (fun x : ℝ × Phase d × Phase d =>
      avgU s hq f₀ h χ H φ N side Ψ b i j x.1 x.2.1 x.2.2) (Icc 0 T ×ˢ univ) := by
  let τ := Real.sqrt b
  have hτ := Real.sqrt_nonneg b
  have hTst : 0 ≤ Tst := by linarith
  let G := fun (x : ℝ × Phase d × Phase d) u => (1-u/τ) *
    pairKernel s hq f₀ h χ H φ N side Ψ b i j (clampT Tst (x.1+u))
      (Ψ i (clampT Tst x.1) (clampT Tst (x.1+u)) x.2.1)
      (Ψ j (clampT Tst x.1) (clampT Tst (x.1+u)) x.2.2)
  have hG : Continuous (Function.uncurry G) := by
    have htime : Continuous (fun x : (ℝ × Phase d × Phase d) × ℝ => x.1.1 + x.2) := by fun_prop
    exact (continuous_const.sub (continuous_snd.div_const τ)).mul
      ((pair_continuous hΨ hb hTst i j hg hχ hχ0 hH hb' hφ hsupp).comp
        (htime.prodMk ((traj_both_joint hd hs hsd hb hζ hΨ hTst i
          continuous_fst.fst htime continuous_fst.snd.fst).prodMk
          (traj_both_joint hd hs hsd hb hζ hΨ hTst j continuous_fst.fst htime continuous_fst.snd.snd))))
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hG 0 τ
  refine hi.continuousOn.congr ?_
  intro x hx
  have hxt : x.1 ∈ Icc (0 : ℝ) T := hx.1
  have hx' : x.1 ∈ Icc (0 : ℝ) Tst := ⟨hxt.1,by linarith [hxt.2]⟩
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hτ] at hu
  have hu' : x.1 + u ∈ Icc (0 : ℝ) Tst := ⟨add_nonneg hx'.1 hu.1, by linarith [hxt.2,hu.2]⟩
  simp only [G, τ, transKernel, clampT_of_mem hx',clampT_of_mem hu']

end KineticRiesz.Pro.Class
