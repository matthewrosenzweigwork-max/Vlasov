module
public import KineticRiesz.Pro.TopCoeff
public import KineticRiesz.Pro.TailBoundary

/-! ## Terminal position held fixed

Use the same inverse W as in the density split. At fixed final y the phase
map U is independent of u. Its first two derivatives have the same bound as
W since K ≥ 1 and Phase has the maximum norm. The endpoint Green problem
is obtained by evaluating the actual ODE along this graph.
-/
set_option autoImplicit false
public section
namespace KineticRiesz.Pro.Top
open Set MeasureTheory KineticRiesz
open KineticRiesz.Impl.LaneSF.Packet KineticRiesz.Impl.LaneM.Packet
open scoped ContDiff

variable {d m : ℕ} {K s τ κ : ℝ} {Y : ℝ → Phase d → Pos d}
  {E : ℝ → Pos d → Pos d} {W : Phase d → Pos d} {G : Phase d → ℝ}

theorem Low.phase_smooth (h : Low m K (Y τ) W G) (y : Pos d) :
    ContDiff ℝ ∞ (fun ξ => (ξ,W (ξ,y))) :=
  contDiff_id.prodMk (h.inv.comp (contDiff_id.prodMk contDiff_const))

theorem Low.phase_bounds (h : Low m K (Y τ) W G) (y : Pos d) :
    ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ∀ ξ,
      ‖iteratedFDeriv ℝ i (fun x => (x,W (x,y))) ξ‖ ≤ K := by
  intro i hi hi' ξ
  refine norm_iteratedFDeriv_prodMk_le contDiff_id
    (h.inv.comp (contDiff_id.prodMk contDiff_const)) i ξ ?_ (h.w2 y i hi hi' ξ)
  rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
  · simpa using (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Pos d)).trans h.one
  · have he : iteratedFDeriv ℝ 2 (id : Pos d → Pos d) ξ = 0 := by
      change iteratedFDeriv ℝ (0+2) (fun q : Pos d => q) ξ = 0
      simpa only [one_smul,add_zero] using bd_affine_iter 1 0 0 ξ
    rw [he, norm_zero]
    exact zero_le_one.trans h.one

theorem Low.boundary_regular (h : Low m K (Y τ) W G) (y : Pos d)
    (hY : ContDiffOn ℝ 3 (fun p : ℝ × Phase d => Y p.1 p.2) (Icc 0 τ ×ˢ univ)) :
    ContDiffOn ℝ 3 (fun p : ℝ × Pos d => Y p.1 (p.2,W (p.2,y))) (Icc 0 τ ×ˢ univ) := by
  have hu : ContDiff ℝ 3 (fun ξ => (ξ,W (ξ,y))) := (h.phase_smooth y).of_le (by simp)
  exact hY.comp (contDiffOn_fst.prodMk (hu.comp contDiff_snd).contDiffOn)
    (fun _ hp => ⟨hp.1,mem_univ _⟩)

theorem Low.boundary_data (h : Low m K (Y τ) W G) (y : Pos d)
    (hode : ∀ p : Phase d, ContDiffOn ℝ 2 (fun u => Y u p) (Icc 0 τ) ∧ Y 0 p = p.1 ∧
      derivWithin (fun u => Y u p) (Icc 0 τ) 0 = p.2 ∧
      ∀ u ∈ Icc (0 : ℝ) τ, derivWithin (derivWithin (fun u => Y u p) (Icc 0 τ)) (Icc 0 τ) u =
        κ • ((1 - u) ^ (s - 2) • E u (Y u p))) :
    (∀ ξ : Pos d, ∀ u ∈ Icc (0 : ℝ) τ,
      derivWithin (derivWithin (fun w => Y w (ξ,W (ξ,y))) (Icc 0 τ)) (Icc 0 τ) u =
        (κ * (1 - u) ^ (s - 2)) • E u (Y u (ξ,W (ξ,y)))) ∧
    (∀ ξ, Y 0 (ξ,W (ξ,y)) = ξ) ∧ (∀ ξ, Y τ (ξ,W (ξ,y)) = y) := by
  refine ⟨fun ξ u hu => ?_, fun ξ => (hode (ξ,W (ξ,y))).2.1, fun ξ => h.right ξ y⟩
  rw [← smul_smul]
  exact (hode (ξ,W (ξ,y))).2.2.2 u hu

#print axioms Low.phase_bounds
#print axioms Low.boundary_regular
#print axioms Low.boundary_data
end KineticRiesz.Pro.Top
end
