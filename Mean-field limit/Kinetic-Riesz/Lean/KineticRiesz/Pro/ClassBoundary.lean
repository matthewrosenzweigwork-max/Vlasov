module
public import KineticRiesz.Pro.ClassStop
public import KineticRiesz.Pro.ClassRepAcc
public import KineticRiesz.Impl.LaneF.DyadicBounds
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
variable {d n q N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}
open KineticRiesz.Impl.LaneA.LemEstPicClass
variable {J : Type*} [Fintype J] {Pairs : J → Finset (Fin n × Fin n)}
    {Y : ℝ → Config d n → Config d n} {H : ℝ → Fin n → Config d n → ℝ}
    {Q : ℝ → Config d n → ℝ} {T b r l L : ℝ} {ρ : J → ℝ}

def onGrid (hq : 2*q ≤ d) (Pairs : J → Finset (Fin n × Fin n)) (ρ : J → ℝ)
    (x : Config d n) : Prop :=
  ∀ j, ∀ p ∈ Pairs j, ρ j < gridDist q hq (x p.1).1 (x p.2).1

def pathRegion (hq : 2*q ≤ d) (Pairs : J → Finset (Fin n × Fin n)) (ρ : J → ℝ)
    (H : ℝ → Fin n → Config d n → ℝ) (Q : ℝ → Config d n → ℝ)
    (b r t : ℝ) (x : Config d n) : Prop :=
  onGrid hq Pairs ρ x ∧ (∀ i, b < H t i x) ∧ |Q t x| < r

theorem open_region (hq : 2*q ≤ d) (Pairs : J → Finset (Fin n × Fin n)) (ρ : J → ℝ)
    (hY : Continuous (fun p : ℝ × Config d n => Y p.1 p.2))
    (hH : ∀ i, Continuous (fun p : ℝ × Config d n => H p.1 i p.2))
    (hQ : Continuous (Function.uncurry Q)) (b r : ℝ) :
    IsOpen {p : ℝ × Config d n | pathRegion hq Pairs ρ H Q b r p.1 (Y p.1 p.2)} := by
  let Z := fun p : ℝ × Config d n => Y p.1 p.2
  have hc : Continuous (fun p => (p.1,Z p)) := continuous_fst.prodMk hY
  have hX (i : Fin n) : Continuous (fun p => (Z p i).1) :=
    ((continuous_apply i).comp hY).fst
  have hsep : IsOpen {p | onGrid hq Pairs ρ (Z p)} := by
    unfold onGrid
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite (fun j => isOpen_iInter_of_finite (fun a =>
      isOpen_iInter_of_finite (fun _ => isOpen_lt continuous_const
        ((lipschitzWith_gridDist q hq).continuous.comp ((hX a.1).prodMk (hX a.2))))))
  have hh : IsOpen {p | ∀ i, b < H p.1 i (Z p)} := by
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((hH i).comp hc)
  exact hsep.inter (hh.inter (isOpen_lt (hQ.comp hc).abs continuous_const))

theorem pathLip {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} (h : 0 < T) (hc : Continuous f)
    (hd : ∀ t ∈ Ioo 0 T, ∃ v, HasDerivAt f v t ∧ ‖v‖ ≤ L)
    {a u : ℝ} (ha : a ∈ Icc 0 T) (hu : u ∈ Icc 0 T) :
    ‖f a - f u‖ ≤ L * |a - u| := by
  have hF : DifferentiableOn ℝ f (Ioo 0 T) := fun t ht =>
    (hd t ht).choose_spec.1.differentiableAt.differentiableWithinAt
  have he : ∀ t ∈ Ioo 0 T, ‖deriv f t‖ ≤ L := by
    intro t ht
    obtain ⟨v,hv,hb⟩ := hd t ht
    rwa [hv.deriv]
  let S := {p : ℝ × ℝ | ‖f p.1 - f p.2‖ ≤ L * |p.1 - p.2|}
  have hs : IsClosed S := isClosed_le ((hc.comp continuous_fst).sub (hc.comp continuous_snd)).norm
    (continuous_const.mul (continuous_fst.sub continuous_snd).abs)
  have hsub : Ioo (0:ℝ) T ×ˢ Ioo (0:ℝ) T ⊆ S := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact (convex_Ioo (0:ℝ) T).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hd t ht).choose_spec.1.differentiableAt) he hy hx
  have hsub' := closure_minimal hsub hs
  rw [closure_prod_eq,closure_Ioo h.ne] at hsub'
  exact hsub' (a := (a,u)) ⟨ha,hu⟩

end KineticRiesz.Pro.Class
