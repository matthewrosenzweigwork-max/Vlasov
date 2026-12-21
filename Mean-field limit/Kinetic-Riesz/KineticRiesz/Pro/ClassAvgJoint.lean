module
public import KineticRiesz.Pro.ClassPairDBound
public import KineticRiesz.Pro.ClassChainTri

/-! Joint differentiability of the triangular average at every pair of positive phases. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst
open KineticRiesz.Impl.LaneA.LemEstPicClass
variable {d n q : ℕ} {hq : 2*q ≤ d} {T Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
  {χ φ : ℝ → ℝ} {H b : ℝ}

theorem avgU_joint (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
    (hb : BumpWith q hq c₀ h f₀) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) (i j : Fin n)
    (hg : ∀ l, Continuous (fun p : ℝ × Phase d => h (Ψ l (clampT Tst p.1) 0 p.2)))
    (hχ : Continuous χ) (hχ0 : ∀ u : ℝ, u ≤ 1/2 → χ u = 0) (hH : 0 ≤ H)
    (hp : 2 ≤ d - q) {K : Set (Pos d)} (hK : IsCompact K) {δ R M W G G' : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hW : ∀ i, (n : ℝ) * gridWeight N side i ≤ W)
    (hS : ∀ τ ∈ Icc (0:ℝ) Tst, ∀ i z, compDens f₀ Ψ i τ z ≠ 0 →
      z.1 ∈ K ∧ (∀ l, δ ≤ planeRadius q hq l z.1) ∧ ‖z.2‖ ≤ R)
    (hB : ∀ τ ∈ Icc (0:ℝ) Tst, ∀ i z, compDens f₀ Ψ i τ z ≤ M)
    (hA : ∀ τ ∈ Icc (0:ℝ) Tst, ∀ i z, 0 < compDens f₀ Ψ i τ z →
      ‖scoreCLM f₀ h χ H Ψ i τ z‖ ≤ G ∧ DBound (scoreCLM f₀ h χ H Ψ i τ) z G')
    (hb' : 0 < b) (hb2 : b ≤ 1/2)
    (hφ : ContDiff ℝ 1 φ) (hsupp : ∀ r, φ r ≠ 0 → r ∈ Icc (1/2 : ℝ) 2)
    {t : ℝ} (ht : 0 ≤ t) (htt : t + Real.sqrt b ≤ Tst)
    {z y : Phase d} (hz : 0 < compDens f₀ Ψ i t z) (hy : 0 < compDens f₀ Ψ j t y) :
    DifferentiableAt ℝ (fun p : Phase d × Phase d =>
        avgU s hq f₀ h χ H φ N side Ψ b i j t p.1 p.2) (z,y) := by
  letI : NormedSpace ℝ (Phase d × Phase d) := Prod.normedSpace
  letI : NormedAddCommGroup ((Phase d × Phase d) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : MeasurableSpace ((Phase d × Phase d) →L[ℝ] ℝ) :=
    ContinuousLinearMap.instMeasurableSpace
  letI : BorelSpace ((Phase d × Phase d) →L[ℝ] ℝ) := ContinuousLinearMap.instBorelSpace
  let τ := Real.sqrt b
  have hτ : 0 < τ := Real.sqrt_pos.mpr hb'
  have ht' : t ∈ Icc (0:ℝ) Tst := ⟨ht,(le_add_of_nonneg_right hτ.le).trans htt⟩
  let F := fun u (p : Phase d × Phase d) =>
    pairKernel s hq f₀ h χ H φ N side Ψ b i j (clampT Tst (t+u))
      (Ψ i t (clampT Tst (t+u)) p.1) (Ψ j t (clampT Tst (t+u)) p.2)
  have htime : Continuous (fun x : ℝ × (Phase d × Phase d) => t+x.1) :=
    continuous_const.add continuous_fst
  have htr (k : Fin n) : Continuous (fun p : ℝ × Phase d =>
      Ψ k t (clampT Tst p.1) p.2) :=
    traj_clamp_joint hd hs hsd hb hζ hΨ k ht'
  have hp1 : Continuous (fun x : ℝ × (Phase d × Phase d) =>
      Ψ i t (clampT Tst (t+x.1)) x.2.1) :=
    (htr i).comp (htime.prodMk continuous_snd.fst)
  have hp2 : Continuous (fun x : ℝ × (Phase d × Phase d) =>
      Ψ j t (clampT Tst (t+x.1)) x.2.2) :=
    (htr j).comp (htime.prodMk continuous_snd.snd)
  have hpair : Continuous (fun p : ℝ × Phase d × Phase d =>
      pairKernel s hq f₀ h χ H φ N side Ψ b i j (clampT Tst p.1) p.2.1 p.2.2) :=
    pair_continuous hΨ hb (ht'.1.trans ht'.2) i j hg hχ hχ0 hH hb' hφ.continuous hsupp
  have hF : Continuous (Function.uncurry F) := hpair.comp (htime.prodMk (hp1.prodMk hp2))
  have hsum (u) (hu : u ∈ Icc (0:ℝ) τ) : t+u ∈ Icc (0:ℝ) Tst :=
    ⟨add_nonneg ht hu.1, (add_le_add le_rfl hu.2).trans htt⟩
  have he : (fun p : Phase d × Phase d => avgU s hq f₀ h χ H φ N side Ψ b i j t p.1 p.2) =
      fun p => ∫ u in (0:ℝ)..τ, (1-u/τ)*F u p := by
    funext p
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hτ.le] at hu
    unfold transKernel F
    rw [clampT_of_mem (hsum u hu)]
  rw [he]
  obtain ⟨_,_,hreg⟩ := hΨ.regular
  have h1 : Continuous (fun p : Phase d × Phase d => compDens f₀ Ψ i t p.1) :=
    (hreg i t ht').1.continuous.comp continuous_fst
  have h2 : Continuous (fun p : Phase d × Phase d => compDens f₀ Ψ j t p.2) :=
    (hreg j t ht').1.continuous.comp continuous_snd
  obtain ⟨ε,hε,hne⟩ := Metric.mem_nhds_iff.mp
    (inter_mem ((h1.continuousAt (x := (z,y))).eventually (lt_mem_nhds hz))
      ((h2.continuousAt (x := (z,y))).eventually (lt_mem_nhds hy)))
  obtain ⟨C,hC⟩ := pair_dbound hs hΨ hp hK hδ hM hW hS hB hA hb' hb2 hφ hsupp
  obtain ⟨D,_,hD⟩ := Impl.LaneA.LemEstFlowC1.compFlow_C1 hd hs hsd (LaneA.bumpWith_nonneg hb) hζ hΨ
  have hdb (u) (hu : u ∈ Ioc (0:ℝ) τ) (p) (hp : p ∈ ball (z,y) ε) :
      DBound (F u) p (C * max (D*1) (D*1)) := by
    have htU := hsum u ⟨hu.1.le,hu.2⟩
    have hDi (k) (x) : DBound (Ψ k t (t+u)) x D :=
      ⟨(hD k t ht' _ htU).1.differentiable one_ne_zero x, (hD k t ht' _ htU).2.1 x⟩
    have hz' := (hC (t+u) htU i j (Ψ i t (t+u) p.1) (Ψ j t (t+u) p.2)
      (by rw [compDens_transport hΨ i ht' htU]; exact (hne hp).1)
      (by rw [compDens_transport hΨ j ht' htU]; exact (hne hp).2))
    unfold F
    rw [clampT_of_mem htU]
    exact hz'.comp (f := fun p : Phase d × Phase d => (Ψ i t (t+u) p.1, Ψ j t (t+u) p.2)) (((hDi i p.1).comp (f := Prod.fst) (dbfst p)).pair ((hDi j p.2).comp (f := Prod.snd) (dbsnd p)))
  have hfu (p) : Continuous (fun u => F u p) := hF.comp (continuous_id.prodMk continuous_const)
  have hm : Measurable (fun u => fderiv ℝ (F u) (z,y)) :=
    (measurable_fderiv_with_param ℝ hF).comp (measurable_id.prodMk measurable_const)
  exact (hasFDerivAt_wavg (E := Phase d × Phase d) F hτ (z,y) hε (fun p _ => (hfu p).aestronglyMeasurable)
    ((hfu _).intervalIntegrable _ _) (fun u hu p hp => (hdb u hu p hp).1)
    (fun u hu p hp => (hdb u hu p hp).2) hm.aestronglyMeasurable).differentiableAt

#print axioms avgU_joint
