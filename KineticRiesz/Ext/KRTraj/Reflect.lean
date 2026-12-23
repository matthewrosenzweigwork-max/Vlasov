module
public import KineticRiesz.Ext.KRTraj.Rates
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

include H in
theorem oriented {e v a : ℝ → E} {ζ : ℝ} (hz : |ζ| = 1)
    (hD : 0 ≤ D) (he0 : e 0 = 0) (hv0 : v 0 = 0)
    (hder : ∀ t ∈ Icc 0 u, HasDerivAt e (v (ζ*t)) (ζ*t) ∧ HasDerivAt v (a (ζ*t)) (ζ*t))
    (hacc : ∀ t ∈ Icc 0 u, ‖a (ζ*t)‖ ≤ D + Mint s lam 2 (2*n) (2*c*(ℓ+|ζ*t|)) * ‖e (ζ*t)‖)
    (hu : 0 ≤ u) :
    ‖e (ζ*u)‖ ≤ amp D K * u^2 ∧ ‖v (ζ*u)‖ ≤ amp D K * u := by
  let e₀ : Unit → ℝ → E := fun _ t => e (ζ*t)
  let ε : Unit → ℝ → E := fun _ t => ζ • v (ζ*t)
  let ε' : Unit → ℝ → E := fun _ t => a (ζ*t)
  let g : Unit → ℝ → ℝ := fun _ t => Mint s lam 2 (2*n) (2*c*(ℓ+|ζ*t|))
  have hc := H.hc
  have hl := H.hl
  have hh (t : ℝ) : HasDerivAt (fun t => ζ*t) ζ t := by
    simpa using (hasDerivAt_id' t).const_mul ζ
  have he (i : Unit) (t : ℝ) (ht : t ∈ Icc 0 u) :
      HasDerivWithinAt (e₀ i) (ε i t) (Icc 0 u) t :=
    ((hder t ht).1.scomp t (hh t)).hasDerivWithinAt
  have hv (i : Unit) (t : ℝ) (ht : t ∈ Icc 0 u) :
      HasDerivWithinAt (ε i) (ε' i t) (Icc 0 u) t := by
    refine (HasDerivAt.congr_deriv (((hder t ht).2.scomp t (hh t)).const_smul ζ) ?_).hasDerivWithinAt
    rw [smul_smul,←sq,←sq_abs ζ,hz,one_pow,one_smul]

  have hs := H.hs
  have hl' := H.hlam
  have hm (i : Unit) (t : ℝ) : 0 ≤ g i t := Mint_nonneg hl'.le _ _ (by positivity) hs.le
  have hb (i : Unit) (t : ℝ) : g i t ≤ Mint s lam 2 (2*n) (2*c*ℓ) := by
    unfold g
    refine Mint_anti hl'.le hs.le _ _ (by positivity) ?_
    gcongr; exact le_add_of_nonneg_right (abs_nonneg _)
  have hn (i : Unit) (t : ℝ) :
      t^2*g i t ≤ 1 / 4 + K*t^2*ℓ^2/(ℓ^2+t^2)^2 := by
    have h1 := H.barrier (ζ*t)
    have heq : (ζ*t)^2 = t^2 := by rw [mul_pow,←sq_abs ζ,hz,one_pow,one_mul]
    rw [heq] at h1
    change 2 * g i t * t^2 ≤ _ at h1
    exact le_trans (by linarith only [mul_nonneg (hm i t) (sq_nonneg t)]) h1
  have hr := second_order_family (L := 0) (M := g) (τ := fun _ => ℓ) hD H.hK le_rfl
    (fun _ => hl) zero_lt_one he hv (fun _ => by simp [e₀,he0]) (fun _ => by simp [ε,hv0])
    (fun i t _ => hm i t) (fun i t _ => hb i t) (fun i t _ => hn i t) (by norm_num)
    (fun t ht _ i R _ => by rw [zero_mul,add_zero]; exact hacc t (Ico_subset_Icc_self ht))
    () u ⟨hu,le_rfl⟩
  simpa only [e₀,ε,norm_smul,Real.norm_eq_abs,hz,one_mul,amp] using hr

