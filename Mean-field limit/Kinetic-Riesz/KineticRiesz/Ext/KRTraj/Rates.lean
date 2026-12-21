module
public import KineticRiesz.Ext.KRTraj.Diff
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

variable {Q Q' : Fin n → Param d} {W W' : Fin n → ℝ → Config d 2}
  {x x' : ℝ → Config d (2*n)} {D C M : ℝ}
variable (F : Admissible s lam h B R c ℓ U V Q W)
    (F' : Admissible s lam h B R c ℓ U V Q' W')
    (I : Motion s lam h B R c K ℓ A (shift h Q) (reference h Q W) x)
    (I' : Motion s lam h B R c K ℓ A (shift h Q') (reference h Q' W') x')

variable (Jd : Delta h ℓ D Q Q' W W')

def other (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0
theorem other_ne (a : Fin 2) : a ≠ other a := by fin_cases a <;> decide

def da (s lam h : ℝ) (Q : Fin n → Param d) (W : Fin n → ℝ → Config d 2) (x : ℝ → Z)
    (i : Fin n) (a : Fin 2) (u : ℝ) : P :=
  (lam / (2*n : ℕ)) • (dev s (rel W i a (other a) u) (dex h Q W x i a (other a) u) +
    extForce s (x (elapsed h Q i u)) (finProdFinEquiv (a,i)))

theorem rel_add (i : Fin n) (a b : Fin 2) :
    rel W i a b u + dex h Q W x i a b u =
    (x (elapsed h Q i u) (finProdFinEquiv (a,i))).1 -
      (x (elapsed h Q i u) (finProdFinEquiv (b,i))).1 := by
  unfold rel dex dx fb
  abel

theorem accel (i : Fin n) (a : Fin 2) :
    (odeField s lam X (finProdFinEquiv (a,i))).2 =
    (lam / (2*n : ℕ)) •
      (rieszForce s ((X (finProdFinEquiv (a,i))).1 - (X (finProdFinEquiv (other a,i))).1) +
        extForce s X (finProdFinEquiv (a,i))) := by
  have hfil : Finset.univ.filter (· ≠ a) = ({other a} : Finset (Fin 2)) := by
    fin_cases a <;> decide
  rw [odeField_snd, intForce, sum_grp_eq, hfil, Finset.sum_singleton]

include F I in
theorem dex_der (i : Fin n) (a : Fin 2) (hu : Good h Q i u) :
    HasDerivAt (dx h Q W x i a) (dv h Q W x i a u) u ∧
    HasDerivAt (dv h Q W x i a) (da s lam h Q W x i a u) u := by
  let j := finProdFinEquiv (a,i)
  have hd : HasDerivAt (fun t => x (elapsed h Q i t) j)
      (odeField s lam (x (elapsed h Q i u)) j) u := by
    have hh : HasDerivAt (elapsed h Q i) 1 u := (hasDerivAt_id' u).add_const (shift h Q i)
    exact ((hasDerivAt_pi.mp (I.hode _ hu) j).scomp u hh).congr_deriv (one_smul ℝ _)
  obtain ⟨hx,hv⟩ := pair_hasDerivAt (F.hw i).horb a (other a) (other_ne a) u
  have h1 := (ContinuousLinearMap.fst ℝ P P).hasFDerivAt.comp_hasDerivAt u hd
  have h2 := (ContinuousLinearMap.snd ℝ P P).hasFDerivAt.comp_hasDerivAt u hd
  have h3 : HasDerivAt (fun t : ℝ => origin Q i + t • boost Q i) (boost Q i) u := by
    simpa using (((hasDerivAt_id' u).smul_const (boost Q i)).const_add (origin Q i))
  constructor
  · refine (h1.sub (h3.add hx)).congr_deriv ?_
    exact congrArg (· - (boost Q i + (W i u a).2)) (odeField_fst s lam _ j)
  · refine (h2.sub (hv.const_add (boost Q i))).congr_deriv ?_
    change (odeField s lam (x (elapsed h Q i u)) (finProdFinEquiv (a,i))).2 - _ = _
    rw [accel,da,dev,rel_add,←smul_sub,rel]
    congr 1
    abel

