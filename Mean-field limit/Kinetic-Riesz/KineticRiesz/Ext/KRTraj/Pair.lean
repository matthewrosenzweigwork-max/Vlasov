module
public import KineticRiesz.Ext.KRTraj.ArcVar
public import KineticRiesz.Ext.KRTraj.Radius
public import KineticRiesz.Ext.KRLaw.Admit
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Traj
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb
variable {d n : ℕ} {s lam h B R η c K ℓ A L : ℝ} {τ : Fin n → ℝ} {g : ℝ → Config d (2*n)}
local notation "J" => Fin (2*n)
local notation "P" => Pos d
local notation "Z" => Config d (2*n)
local notation "χ" => lam / (2*n : ℕ)

variable (H : Params d n s lam h B R η c K ℓ A L)
    (G : Free s lam h B R c ℓ τ g)
    {t u : ℝ} {X Y : Config d (2*n)}

open KineticRiesz.Impl.LaneG.Failure

variable {U V : ℝ} {q q' : Param d} {w w' : ℝ → Config d 2}

def sp (q : Param d) (o : Bool) : P := q.2.1.1 • (if o then q.2.1.2.2.1 else q.2.1.2.1)

def pm (i : Fin 2) : ℝ := if i = 0 then 1 else -1

theorem abs_pm (i : Fin 2) : |pm i| = 1 := by unfold pm; split <;> simp

structure Pair (s lam c ℓ U : ℝ) (N : ℕ) (q : Param d) (w : ℝ → Config d 2) : Prop where
  horb : IsGroupOrbit s (lam/N) w
  h0 : w 0 = pairCentral s lam N q.2.1
  hasym : ∀ t i, (w t i).1 = pm i • (w t 0).1 ∧ (w t i).2 = pm i • (w t 0).2
  hr : ∀ t, c*(ℓ+|t|) ≤ ‖(w t 0).1‖
  hu : ‖(w 0 0).1‖ ≤ ℓ*U
  hv : ∀ t, ‖(w t 0).2‖ ≤ U
  ap : Arc s lam c ℓ (fun t => (w t 0).1) (fun t => (w t 0).2) (sp q true)
  am : Arc s lam c ℓ (fun t => (w (-t) 0).1) (fun t => -(w (-t) 0).2) (-sp q false)

theorem pair_mk {N : ℕ} (hs : 0 < s) (hlam : 0 < lam) (hc : 0 < c) (hl : 0 < ℓ)
    (hl' : ℓ^s = (N : ℝ)⁻¹) (hN : 0 < N) {k : PairParam d}
    (hk : IsPairParamDomain s k) (hk1 : k.1 = q.2.1.1) (hm : pairNMinus s k = q.2.1.2.1)
    (hp : pairNPlus s k = q.2.1.2.2.1)
    (hw : IsPairOrbit s lam N k w) (hw0 : w 0 = pairCentral s lam N q.2.1)
    (hr : ∀ t, c*(ℓ+|t|) ≤ ‖(w t 0).1‖) (hu : ‖(w 0 0).1‖ ≤ ℓ*U) (hpU : k.1 ≤ U) :
    Pair s lam c ℓ U N q w := by
  obtain ⟨a,b⟩ := arc_pos hs hlam hc hl hl' hN hk hw hr
  rw [hk1,hp] at a
  rw [hk1,hm] at b
  refine ⟨hw.1,hw0,?_,hr,hu,?_,a,b⟩
  · intro t i
    rcases fin_two_cases i with rfl|rfl
    · simp [pm]
    · simpa [pm] using pair_antisymm hw t
  · intro t
    obtain ⟨z,z',hPr,hy,hv⟩ := orbit_planar_pos hs hlam hN hk hw
    obtain ⟨_,_,_,hA,hB,hAB⟩ := hk
    rw [hv t,norm_planeMap hA hB hAB]
    exact (hPr.norm_deriv_le _).trans hpU

variable {N : ℕ} {D : ℝ}


