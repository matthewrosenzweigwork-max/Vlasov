module
public import KineticRiesz.Frozen.LaneH.RoundX
public import KineticRiesz.Frozen.LaneH.RoundV
public import Mathlib.Analysis.Calculus.ContDiff.Operations
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal
namespace KRObs
open KineticRiesz KineticRiesz.LaneH
variable {d : ℕ}

abbrev Active (d : ℕ) := Pos d × Pos d × Pos d × ℝ
abbrev Duo (d : ℕ) := Phase d × Phase d

def broken (h : ℝ) (p : Active d) : Duo d :=
  ((p.1 + (h * p.2.2.2) • (p.2.1 + p.2.2.1), p.2.1 + p.2.2.1),
   (p.1 + (h * p.2.2.2) • (p.2.1 - p.2.2.1), p.2.1 - p.2.2.1))

@[fun_prop] theorem continuous_broken (h : ℝ) :
    Continuous (broken (d := d) h) := by unfold broken; fun_prop

@[fun_prop] theorem measurable_broken (h : ℝ) :
    Measurable (broken (d := d) h) := (continuous_broken h).measurable

def obs (V : Bool) (I : Finset (Fin d)) (u : ℝ) : Phase d → Phase d :=
  if V then roundV I u else roundX I u

def observe (V : Bool) (I : Finset (Fin d)) (u : ℝ) : Duo d → Duo d :=
  Prod.map (obs V I u) (obs V I u)

def mix (I : Finset (Fin d)) (x y : Pos d) : Pos d :=
  WithLp.toLp 2 (fun j => if j ∈ I then y j else x j)

def tau (z : Duo d) : ℝ :=
  (lastCoord z.1.1 - lastCoord z.2.1) / (lastCoord z.1.2 - lastCoord z.2.2)

def half (a b : Pos d) : Pos d := (2 : ℝ)⁻¹ • (a + b)
def diff (a b : Pos d) : Pos d := (2 : ℝ)⁻¹ • (a - b)

def recover (V : Bool) (I : Finset (Fin d)) (z : Duo d) : Active d :=
  let t := tau z
  if V then
    let w := t⁻¹ • diff z.1.1 z.2.1
    let P := mix I (z.1.2 - w) (z.2.2 + w)
    (half z.1.1 z.2.1 - t • P, P, w, t)
  else
    (mix I (z.1.1 - t • z.1.2) (z.2.1 - t • z.2.2),
      half z.1.2 z.2.2, diff z.1.2 z.2.2, t)

end KRObs
