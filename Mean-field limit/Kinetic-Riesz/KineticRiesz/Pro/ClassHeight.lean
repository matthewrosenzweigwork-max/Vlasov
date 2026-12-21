module
public import KineticRiesz.Pro.ClassChain
public import KineticRiesz.Pro.ClassMesh
public import KineticRiesz.Impl.LaneA.LemEstHessEv
public import KineticRiesz.Impl.LaneA.LemEstTransport
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
variable {d n q N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}

open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.ThClass
variable {T Tst s c₀ b r L : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} {Q : ℝ → Config d n → ℝ}


theorem height_deriv (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s+1 < d)
    (hb : BumpWith q hq c₀ h f₀) (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ)
    (hTT : T ≤ Tst) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) T)
    {i : Fin n} {Y : ℝ → Phase d} {a : Pos d}
    (hY : HasDerivWithinAt Y ((Y t).2,a) (Icc (0:ℝ) T) t)
    (hn : 0 < (n:ℝ)) (hH : ‖fderiv ℝ (fun z => h (Ψ i t 0 z)) (Y t)‖ ≤ (n : ℝ))
    (ha : ‖a - refAcc s hq f₀ ζ N side Ψ i t (Y t).1‖ ≤ (n:ℝ)^L) :
    ∃ v, HasDerivAt (fun u => h (Ψ i u 0 (Y u))) v t ∧ |v| ≤ (n:ℝ)^(L+1) := by
  let f := (fderiv ℝ (fun z => h (Ψ i t 0 z)) (Y t))
  let w := refAcc s hq f₀ ζ N side Ψ i t (Y t).1
  have hst : t ∈ Icc (0:ℝ) Tst := ⟨ht.1.le,ht.2.le.trans hTT⟩
  have hf := (Impl.LaneA.LemEstTransport.compFlow_transport hd hs hsd hb hζ hΨ i hst (Y t)).hasFDerivAt
    (prod_mem_nhds (Icc_mem_nhds ht.1 (ht.2.trans_le hTT)) univ_mem)
  have hdy := hY.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hv := hf.comp_hasDerivAt t (f := fun u => (u,Y u)) ((hasDerivAt_id' t).prodMk hdy)
  refine ⟨f (0,a-w),?_,?_⟩
  · change HasDerivAt _ (f ((Y t).2,a) - (1:ℝ) • f ((Y t).2,w)) t at hv
    rw [one_smul,← map_sub,Prod.mk_sub_mk,sub_self] at hv
    exact hv
  · rw [← Real.norm_eq_abs,Real.rpow_add hn,Real.rpow_one,mul_comm]
    refine (f.le_opNorm _).trans (mul_le_mul hH ?_ (norm_nonneg _) hn.le)
    exact norm_prod_le_iff.2 ⟨by simp only [norm_zero]; positivity,ha⟩

#print axioms height_deriv
end KineticRiesz.Pro.Class
