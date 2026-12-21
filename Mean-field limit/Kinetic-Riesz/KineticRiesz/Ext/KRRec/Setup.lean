module
public import KineticRiesz.Ext.KRRec.Admissible
public import KineticRiesz.Ext.KRLaw.Vary
public import KineticRiesz.Ext.KRLaw.Delete
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Recovery
variable {d N : ℕ}

open KineticRiesz.Impl.LaneG.Perturb KineticRiesz.LaneG
variable {s h ℓ c S δ lam : ℝ} {n : ℕ}

open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.Round
open InformationTheory ProbabilityTheory Real
variable {a b η R r : ℝ} {D : FailData d}
variable {B K F L U V : ℝ} {Q : Fin n → Param d} {W : Fin n → ℝ → Config d 2}
    {x : ℝ → Config d (2*n)}
    {X : (Fin n → Param d) → Config d (2*n)}
    {j : ℕ}


variable {u W₀ : ℝ} {E : ℕ → ℕ → ℝ}
    {Y : ℕ → (n : ℕ) → (Fin n → Param d) → Config d (2*n)}
    {P : ℕ → (n : ℕ) → Measure (Config d (2*n))}

@[expose] def raw (D : FailData d) (s lam a b c u : ℝ) (E : ℕ → ℕ → ℝ) (V W₀ : ℝ)
    (Y : ℕ → (n : ℕ) → (Fin n → Param d) → Config d (2*n)) (j n : ℕ) :=
  roundLawGen s lam a (params D j) (fun w => w ∈ event D j a b c u (E j) V W₀ n) (Y j n)

structure Setup (D : FailData d) (s lam a b c η u : ℝ) (E : ℕ → ℕ → ℝ) (V W₀ R r K U : ℝ)
    (Y : ℕ → (n : ℕ) → (Fin n → Param d) → Config d (2*n)) : Prop where
  H : Powers d s a b c η
  hD : IsFailData d s D
  hlam : 0 < lam
  hu : 0 < u
  hV : 0 < V
  hW : 0 < W₀
  hR : 0 < R
  hr : 0 < r
  hE : ∀ j, ∀ᶠ N in atTop, 0 ≤ E j N
  hz : ∀ j, Tendsto (E j) atTop (𝓝 0)
  he : ∀ j, Tendsto (fun N => stepH a N * E j N / sepB c N) atTop (𝓝 0)
  ht : ∀ᶠ n in atTop, Traj.Params d n s lam (stepH a (2*n)) (sepB c (2*n)) R η r K
      (stepH (1/s) (2*n)) (acc d s η lam R c (2*n)) (grad d s η lam R c (2*n))
  hm : ∀ᶠ j in atTop, ∀ᶠ n in atTop, Measurable (Y j n)
  hx : ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ᵐ w ∂iid D j n, w ∈ event D j a b c u (E j) V W₀ n →
      Realized D j s lam (stepH a (2*n)) (sepB c (2*n)) R r K (stepH (1/s) (2*n))
        (acc d s η lam R c (2*n)) U V (Y j n) w

lemma Setup.insert (T : Setup D s lam a b c η u E V W₀ R r K U Y) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      CanInsert (params D j) (stepH a (2*n)) (sepB c (2*n)) V
        (screen D j a b u (E j) W₀ (2*n)) n ((2:ℝ≥0∞)⁻¹) :=
  T.H.evt_at T.hD T.hu T.hV T.hW T.hE T.hz T.he (by norm_num)

theorem Setup.results (T : Setup D s lam a b c η u E V W₀ R r K U Y) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
    IsProbabilityMeasure (mixed D s lam (stepH a (2*n)) j (event D j a b c u (E j) V W₀ n) (Y j n)) ∧
    (∃ g : Config d (2*n) → ℝ, Measurable g ∧ (∃ C : ℝ, ∀ Z, g Z ∈ Icc 0 C) ∧
      raw D s lam a b c u E V W₀ Y j n =
        (prodLaw (failF D s) (2*n)).withDensity fun Z => ENNReal.ofReal (g Z)) ∧
    klDiv (raw D s lam a b c u E V W₀ Y j n) (prodLaw (failF D s) (2*n)) ≤
      ENNReal.ofReal (growth d s lam r * ((2*n:ℕ):ℝ) * log (2*n:ℕ)) ∧
    klDiv (mixed D s lam (stepH a (2*n)) j (event D j a b c u (E j) V W₀ n) (Y j n)) (prodLaw (failF D s) (2*n)) ≤
      ENNReal.ofReal (growth d s lam r * ((2*n:ℕ):ℝ) * log (2*n:ℕ)) := by
  filter_upwards [T.insert,T.hm,T.hx] with j hp hm hx
  filter_upwards [hp,hm,hx,T.ht,admissible_KL T.H T.hlam T.hr T.hR T.hD j K U V]
    with n hi hm' hx' ht h
  exact h _ _ ht (event_meas T.H.hd T.hD _ _) (mass_ge T.H.hd T.hD hi) hm' hx'

theorem Setup.mixed_prob (T : Setup D s lam a b c η u E V W₀ R r K U Y) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
    IsProbabilityMeasure (mixed D s lam (stepH a (2*n)) j (event D j a b c u (E j) V W₀ n) (Y j n)) :=
  T.results.mono fun _ h => h.mono fun _ h' => h'.1

theorem Setup.hS (T : Setup D s lam a b c η u E V W₀ R r K U Y) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
    (∃ g : Config d (2*n) → ℝ, Measurable g ∧ (∃ C : ℝ, ∀ Z, g Z ∈ Icc 0 C) ∧
      raw D s lam a b c u E V W₀ Y j n =
        (prodLaw (failF D s) (2*n)).withDensity fun Z => ENNReal.ofReal (g Z)) :=
  T.results.mono fun _ h => h.mono fun _ h' => h'.2.1

theorem Setup.hfull (T : Setup D s lam a b c η u E V W₀ R r K U Y) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
    klDiv (raw D s lam a b c u E V W₀ Y j n) (prodLaw (failF D s) (2*n)) ≤
      ENNReal.ofReal (growth d s lam r * ((2*n:ℕ):ℝ) * log (2*n:ℕ)) :=
  T.results.mono fun _ h => h.mono fun _ h' => h'.2.2.1

theorem Setup.mixed_KL (T : Setup D s lam a b c η u E V W₀ R r K U Y) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
    klDiv (mixed D s lam (stepH a (2*n)) j (event D j a b c u (E j) V W₀ n) (Y j n)) (prodLaw (failF D s) (2*n)) ≤
      ENNReal.ofReal (growth d s lam r * ((2*n:ℕ):ℝ) * log (2*n:ℕ)) :=
  T.results.mono fun _ h => h.mono fun _ h' => h'.2.2.2

theorem Setup.hprob (T : Setup D s lam a b c η u E V W₀ R r K U Y) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, IsProbabilityMeasure (raw D s lam a b c u E V W₀ Y j n) := by
  filter_upwards [T.mixed_prob] with j hj
  filter_upwards [hj] with n hn
  exact isProbabilityMeasure_symmLaw (mixed D s lam (stepH a (2*n)) j (event D j a b c u (E j) V W₀ n) (Y j n))

#print axioms Setup.results

end KineticRiesz.Pro.Round.Recovery
