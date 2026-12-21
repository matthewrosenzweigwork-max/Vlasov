module

public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Impl.LaneN.Packet.Section0c
public import KineticRiesz.Impl.LaneN.Packet.Section0b
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Topology.Algebra.Module.Determinant

/-! # lem:packet S-F0 carrier: the shared DEFINITIONS (no statements, no theorems)
Author of this file: lane O (Claude Sonnet 5.5), 2026-12-16, as a byte copy of lane H's accepted S-F0 carrier definitions.
Provenance: Workers/H/probes/SF0_Carrier_v4.lean sha256 f6601dac88dc08226d9260da60e6c517be9f30177b26aecc99161f4fa85af1c7, lines 25-120
(`namespace KineticRiesz.Impl.LaneH.Packet.TopCarrier` through `topVar`), accepted by X (Workers/X/REVIEW_SF0.md 43b0e66f..., Amendment 9).
The namespace is KEPT (it is the namespace of the accepted statement texts), so the kept Iff.rfl ties of S-F1/S-F2/S-F3 read against the same names.
The `...Stmt : Prop` texts and the proved feasibility lemmas of the probe are NOT here (rule C3). Byte check: Workers/O/scratch/carrier_bytecheck.py.
Section-0 notions (`eV`, `pd`, `pdList`, `Bent`, `CkBOn`) come from the staged LaneN.Packet.Section0/0b/0c and are not redefined. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.Packet.TopCarrier

open MvPolynomial KineticRiesz KineticRiesz.Impl.LaneN.Packet

/-- Generators of the carrier (`d` = dimension).  `pv a L _` stands for `∂^L Φ_a` with `|L| ≥ 2` (first derivatives are never generators:
`J = D_wΦ` enters only through `B` and `1/det J`). -/
inductive TVar (d : ℕ) : Type
  | bv (l i : Fin d)
  | dv
  | gv (L : List (Fin d))
  | pv (a : Fin d) (L : List (Fin d)) (hL : 2 ≤ L.length)
  deriving DecidableEq

/-- The carrier ring. -/
abbrev TPoly (d : ℕ) := MvPolynomial (TVar d) ℝ

variable {d : ℕ}

/-- Weight: number of `D`'s needed (`B`, `1/det J`: 0; `∂^L G`: `|L|`; `∂^L Φ_a`: `|L| - 1`). -/
@[expose] def twt : TVar d → ℕ
  | .bv _ _ => 0
  | .dv => 0
  | .gv L => L.length
  | .pv _ L _ => L.length - 1

/-- Degree in the `G`-generators. -/
@[expose] def tgdeg : TVar d → ℕ
  | .gv _ => 1
  | _ => 0

/-- The top generators: `Φ`-derivatives of order `m` and `m+1`. -/
@[expose] def IsTop (m : ℕ) : TVar d → Prop
  | .pv _ L _ => L.length = m ∨ L.length = m + 1
  | _ => False

/-- The derivation rules on generators (`l` = direction of `∂_{w_l}`; `J_{ce} = ∂_{w_e}Φ_c`, `∂_{w_l}J_{ce} = ∂_l∂_eΦ_c`). -/
@[expose] noncomputable def Dgen (l : Fin d) : TVar d → TPoly d
  | .bv a b => -∑ c : Fin d, ∑ e : Fin d,
      X (TVar.bv a c) * X (TVar.pv c [l, e] (by simp)) * X (TVar.bv e b)
  | .dv => -(X TVar.dv * ∑ e : Fin d, ∑ c : Fin d, X (TVar.bv e c) * X (TVar.pv c [l, e] (by simp)))
  | .gv L => X (TVar.gv (l :: L))
  | .pv a L h => X (TVar.pv a (l :: L) (by simp; omega))

/-- `∂_{w_l}` on the carrier. -/
@[expose] noncomputable def Dpol (l : Fin d) : Derivation ℝ (TPoly d) (TPoly d) :=
  MvPolynomial.mkDerivation ℝ (Dgen l)

/-- `D_i = Σ_l B_{li} ∂_{w_l}` on the carrier. -/
@[expose] noncomputable def Dop (i : Fin d) (p : TPoly d) : TPoly d :=
  ∑ l : Fin d, X (TVar.bv l i) * Dpol l p

/-- `D_{i_1} ⋯ D_{i_k}` for the list `[i_1, …, i_k]` (same convention as `pdList`). -/
@[expose] noncomputable def DopList : List (Fin d) → TPoly d → TPoly d
  | [], p => p
  | i :: L, p => Dop i (DopList L p)

/-- `H_0 = G / det J`. -/
@[expose] noncomputable def H0pol : TPoly d := X (TVar.gv []) * X TVar.dv

/-! ### Evaluation on a slice -/

/-- `B = J⁻¹`, `J = D_wΦ`. -/
@[expose] noncomputable def Jinv (Φ : Pos d → Pos d) : Pos d → (Pos d →L[ℝ] Pos d) :=
  fun w => Ring.inverse (fderiv ℝ Φ w)

/-- The coordinate `Φ_a`. -/
@[expose] noncomputable def coordFn (a : Fin d) (Φ : Pos d → Pos d) : Pos d → ℝ :=
  fun w => inner ℝ (eV a) (Φ w)

/-- Value of each generator at `w`. -/
@[expose] noncomputable def genVal (Φ : Pos d → Pos d) (G : Pos d → ℝ) (w : Pos d) : TVar d → ℝ
  | .bv l i => Bent (Jinv Φ) l i w
  | .dv => ((fderiv ℝ Φ w).det)⁻¹
  | .gv L => pdList L G w
  | .pv a L _ => pdList L (coordFn a Φ) w

/-- Evaluation of a carrier polynomial at `w`. -/
@[expose] noncomputable def evalAt (Φ : Pos d → Pos d) (G : Pos d → ℝ) (w : Pos d) (p : TPoly d) : ℝ :=
  MvPolynomial.eval (genVal Φ G w) p

/-- The operator `D_i` on functions of `w`: `(D_i F)(w) = Σ_l B_{li}(w) ∂_{w_l} F(w)`. -/
@[expose] noncomputable def Dfun (Φ : Pos d → Pos d) (i : Fin d) (F : Pos d → ℝ) : Pos d → ℝ :=
  fun w => ∑ l : Fin d, Bent (Jinv Φ) l i w * pd l F w

/-- Iterated `D_i` (same convention as `pdList`). -/
@[expose] noncomputable def DfunList (Φ : Pos d → Pos d) : List (Fin d) → (Pos d → ℝ) → Pos d → ℝ
  | [], F => F
  | i :: L, F => Dfun Φ i (DfunList Φ L F)

/-- Phase-space generator values at `p = (ξ, w)`: the slice `w' ↦ Φ(ξ, w')`, `w' ↦ G(ξ, w')` evaluated at `w`. -/
@[expose] noncomputable def genValPh (Φ : Phase d → Pos d) (G : Phase d → ℝ) (p : Phase d) : TVar d → ℝ :=
  genVal (fun w => Φ (p.1, w)) (fun w => G (p.1, w)) p.2

/-- The `Φ`-coordinate-sum index: `topVar a σ = ∂_{σ(0)}⋯∂_{σ(n-1)} Φ_a`. -/
@[expose] def topVar {n : ℕ} (hn : 2 ≤ n) (a : Fin d) (σ : Fin n → Fin d) : TVar d :=
  TVar.pv a (List.ofFn σ) (by simpa using hn)

end KineticRiesz.Impl.LaneH.Packet.TopCarrier

end
