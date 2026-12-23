module

public import KineticRiesz.Impl.LaneG.I1C2Psi
public import KineticRiesz.LaneG.FailureLawGen
public import KineticRiesz.Frozen.Shared.odeField
public import KineticRiesz.Frozen.LaneG.StepH
public import KineticRiesz.Frozen.LaneG.SepB
public import KineticRiesz.Frozen.LaneG.GrpConfig
public import KineticRiesz.LaneG.PairOrbit

/-!
# th:failure (iv), Fiv5 chart layer (FIV5_IFACES v2): the chart of eq:vars and the output map (lane F)

Source: sec:logpair, l.6510-6528 (eq:vars), l.6646-6650 (outputs), l.6594-6597 (eq:anglelog), l.6700-6712 (map `F`).

* Groups: `0` is the complete pair `i`; `1, …, k-2` are the other observed groups (member `0` observed,
  as in `onePairIdx`); `l` (with `k - 1 ≤ l`) is the unobserved pair whose tide is used.
* Chart input `Fiv5In d k = (Fin (k-1) → Pos d × Pos d) × Pos d × Pos d`: `((C_j, P_j)_{j < k-1}, w, C_l)`.
  Here `w = p n_σ`: `n_+` at the outgoing endpoint `σ = 1` (cap about `e_1`), `n_-` at the incoming one
  `σ = -1` (cap about `e_d`).
* Remaining parameters: `ρ j = (C_j, P_j, k_j)` for the other groups (the entries that the chart overwrites
  are ignored). The internal phase of group `j ≠ 0` is `Ψ (2n) k_j 0`. For pair `0` they are `pr = (b, u₀, c)`:
  `b` fixes `θ`, and `c ⊥ e_σ` with `‖c‖ = 1` gives the coordinates of `ω` in the Householder frame of
  `n_σ^⊥` (`hhFrame`).
  So `n_∓ = -cos 2θ n_± + sin 2θ ω` (l.6516-6517).
* Member pattern `pat`: the observed single of group `j + 1` is member `pat j` (FIV5_IFACES v3, LANES 69).
* Output `Fiv5Out d k = (Pos d × Pos d) × (Fin (k-2) → Pos d × Pos d) × Pos d × Pos d`. It consists of the
  phase of the centre of pair `0`, the phases of the observed single members, `Y'(σh)` and `Y(σh)`
  (half differences), all of the exact motion `exactFlowAt (odeField 0 lam) (-h) h (σh)` with `h = stepH H (2n)`.
* `fiv5F` is the same map in coordinates `Fin (2dk) → ℝ` (fixed linear isomorphisms), for the cube lemma of 5g.
* `fiv5SIn` / `fiv5S` is the restricted set of the source: bounded centres and boosts, `8B` separation
  (`B = sepB 3 (2n)`), pair parameters in a compact `K`, the cap, and eq:anglelog for `D = C_0 - C_l` and `w`.

Definitions only. Author F; reviewer B. Consumers: 5e-tide and 5g (D), 5f/PKG instance (F), 5h (G).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open Set KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure

variable {d : ℕ}

/-- Cap centre: `e_1` for the outgoing endpoint (`σ = 1`) and `e_d` otherwise (the incoming endpoint `σ = -1`). -/
def capRef (d : ℕ) (σ : ℝ) : Pos d :=
  if h : 2 ≤ d then
    (if σ = 1 then EuclideanSpace.single (⟨0, by omega⟩ : Fin d) 1
      else EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1)
  else 0

/-- Householder reflection in `(n + e)^⊥`. For unit `n, e` with `n ≠ -e` it maps `e ↦ -n`, hence `e^⊥` isometrically
onto `n^⊥` (the smooth orthonormal frame of `n^⊥` on the cap, l.6518-6519). -/
def hhFrame (e n c : Pos d) : Pos d :=
  c - ((2 * inner ℝ (n + e) c) / ‖n + e‖ ^ 2) • (n + e)

/-- The pair parameter in the chart: `p = ‖w‖`, `n_σ = w / ‖w‖`, `ω = hhFrame e n_σ c`, `θ = pairTheta 0 b`,
`A = σ (cos θ n_σ - sin θ ω)`, `B = sin θ n_σ + cos θ ω`. Then `pairNPlus 0 = n_σ` for `σ = 1`, and
`pairNMinus 0 = n_σ` for `σ = -1`. -/
def chartK (σ : ℝ) (e : Pos d) (b u₀ : ℝ) (c w : Pos d) : PairParam d :=
  (‖w‖, b,
    σ • (Real.cos (pairTheta 0 b) • (‖w‖⁻¹ • w) - Real.sin (pairTheta 0 b) • hhFrame e (‖w‖⁻¹ • w) c),
    Real.sin (pairTheta 0 b) • (‖w‖⁻¹ • w) + Real.cos (pairTheta 0 b) • hhFrame e (‖w‖⁻¹ • w) c, u₀)

/-- The chart realises `n_+ = w/‖w‖` at the outgoing endpoint. -/
theorem pairNPlus_chartK (e : Pos d) (b u₀ : ℝ) (c w : Pos d) :
    pairNPlus 0 (chartK 1 e b u₀ c w) = ‖w‖⁻¹ • w := by
  simp only [pairNPlus, chartK, smul_sub, smul_add, smul_smul]
  have h := Real.cos_sq_add_sin_sq (pairTheta 0 b)
  rw [show ‖w‖⁻¹ • w = (Real.cos (pairTheta 0 b) ^ 2 + Real.sin (pairTheta 0 b) ^ 2) • (‖w‖⁻¹ • w) by
    rw [h, one_smul]]
  module

/-- The chart realises `n_- = w/‖w‖` at the incoming endpoint. -/
theorem pairNMinus_chartK (e : Pos d) (b u₀ : ℝ) (c w : Pos d) :
    pairNMinus 0 (chartK (-1) e b u₀ c w) = ‖w‖⁻¹ • w := by
  simp only [pairNMinus, chartK, smul_sub, smul_add, smul_smul]
  have h := Real.cos_sq_add_sin_sq (pairTheta 0 b)
  rw [show ‖w‖⁻¹ • w = (Real.cos (pairTheta 0 b) ^ 2 + Real.sin (pairTheta 0 b) ^ 2) • (‖w‖⁻¹ • w) by
    rw [h, one_smul]]
  module

/-- Chart input: `((C_j, P_j)_{j < k-1}, w, C_l)` (eq:vars). -/
abbrev Fiv5In (d k : ℕ) := (Fin (k - 1) → Pos d × Pos d) × Pos d × Pos d

/-- Chart output: centre phase of pair `0`, observed single phases, `Y'`, `Y` (l.6646-6647). -/
abbrev Fiv5Out (d k : ℕ) := (Pos d × Pos d) × (Fin (k - 2) → Pos d × Pos d) × Pos d × Pos d

/-- Centres of all groups. -/
def chartC {n k : ℕ} (l : Fin n) (ρ : Fin n → Pos d × Pos d × PairParam d) (z : Fiv5In d k) (j : Fin n) :
    Pos d :=
  if h : j.val < k - 1 then (z.1 ⟨j.val, h⟩).1 else if j = l then z.2.2 else (ρ j).1

/-- Boosts of all groups. -/
def chartP {n k : ℕ} (ρ : Fin n → Pos d × Pos d × PairParam d) (z : Fiv5In d k) (j : Fin n) : Pos d :=
  if h : j.val < k - 1 then (z.1 ⟨j.val, h⟩).2 else (ρ j).2.1

/-- Internal central phases of all groups (`2n` particles). -/
def chartX (lam : ℝ) {n k : ℕ} (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d)
    (z : Fiv5In d k) (j : Fin n) : Config d 2 :=
  if j.val = 0 then I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1) 0
  else I1C2.Psi lam (2 * n) (ρ j).2.2 0

/-- The central configuration at time `0`. -/
def chartZ (lam : ℝ) {n k : ℕ} (l : Fin n) (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (pr : ℝ × ℝ × Pos d) (z : Fiv5In d k) : Config d (2 * n) :=
  grpConfig (chartC l ρ z) (chartP ρ z) (fun j _ => chartX lam σ ρ pr z j) 0

/-- The exact motion at the endpoint `σh`, `h = stepH H (2n)`. -/
def chartEnd (lam H : ℝ) {n k : ℕ} (l : Fin n) (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (pr : ℝ × ℝ × Pos d) (z : Fiv5In d k) : Config d (2 * n) :=
  exactFlowAt (odeField (d := d) (N := 2 * n) 0 lam) (-stepH H (2 * n)) (stepH H (2 * n))
    (σ * stepH H (2 * n)) (chartZ lam l σ ρ pr z)

/-- The output map in structured coordinates. -/
def fiv5Out (lam H : ℝ) {n k : ℕ} (hkn : k ≤ n) (hk : 2 ≤ k) (l : Fin n) (σ : ℝ)
    (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (pat : Fin (k - 2) → Fin 2)
    (z : Fiv5In d k) : Fiv5Out d k :=
  ((((1 / 2 : ℝ) • ((chartEnd lam H l σ ρ pr z (finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)))).1 +
        (chartEnd lam H l σ ρ pr z (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n)))).1)),
      ((1 / 2 : ℝ) • ((chartEnd lam H l σ ρ pr z (finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)))).2 +
        (chartEnd lam H l σ ρ pr z (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n)))).2))),
    (fun j : Fin (k - 2) =>
      chartEnd lam H l σ ρ pr z (finProdFinEquiv (pat j, (⟨j.val + 1, by omega⟩ : Fin n)))),
    (1 / 2 : ℝ) • ((chartEnd lam H l σ ρ pr z (finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)))).2 -
        (chartEnd lam H l σ ρ pr z (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n)))).2),
    (1 / 2 : ℝ) • ((chartEnd lam H l σ ρ pr z (finProdFinEquiv ((0 : Fin 2), (⟨0, by omega⟩ : Fin n)))).1 -
        (chartEnd lam H l σ ρ pr z (finProdFinEquiv ((1 : Fin 2), (⟨0, by omega⟩ : Fin n)))).1))

theorem finrank_fiv5In (d k : ℕ) (hk : 2 ≤ k) :
    Module.finrank ℝ (Fin (2 * d * k) → ℝ) = Module.finrank ℝ (Fiv5In d k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  simp only [Module.finrank_prod, Module.finrank_pi, finrank_euclideanSpace_fin,
    Fintype.card_fin, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [show m + 2 - 1 = m + 1 by omega]
  ring

theorem finrank_fiv5Out (d k : ℕ) (hk : 2 ≤ k) :
    Module.finrank ℝ (Fin (2 * d * k) → ℝ) = Module.finrank ℝ (Fiv5Out d k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  simp only [Module.finrank_prod, Module.finrank_pi, finrank_euclideanSpace_fin,
    Fintype.card_fin, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [show m + 2 - 2 = m by omega]
  ring

/-- Fixed coordinates of the chart input. -/
def fiv5InE (d k : ℕ) (hk : 2 ≤ k) : (Fin (2 * d * k) → ℝ) ≃L[ℝ] Fiv5In d k :=
  ContinuousLinearEquiv.ofFinrankEq (finrank_fiv5In d k hk)

/-- Fixed coordinates of the chart output. -/
def fiv5OutE (d k : ℕ) (hk : 2 ≤ k) : (Fin (2 * d * k) → ℝ) ≃L[ℝ] Fiv5Out d k :=
  ContinuousLinearEquiv.ofFinrankEq (finrank_fiv5Out d k hk)

/-- The output map `F_N` in coordinates (l.6700-6712). -/
def fiv5F (lam H : ℝ) {n k : ℕ} (hkn : k ≤ n) (hk : 2 ≤ k) (l : Fin n) (σ : ℝ)
    (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (pat : Fin (k - 2) → Fin 2) :
    (Fin (2 * d * k) → ℝ) → (Fin (2 * d * k) → ℝ) :=
  fun x => (fiv5OutE d k hk).symm (fiv5Out lam H hkn hk l σ ρ pr pat (fiv5InE d k hk x))

/-- The restricted set in structured coordinates. It requires centres and boosts bounded by `R`, the `8B`
separation of `IsAllowedCenters` (`B = sepB 3 (2n)`), the other pairs' parameters in `K`, the frame data
`c ⊥ e_σ, ‖c‖ = 1`, `w` in the cap about `e_σ`, the chart parameter in `K`, and eq:anglelog for
`D = C_0 - C_l` and `w`. -/
def fiv5SIn {n k : ℕ} (hk : 2 ≤ k) (l : Fin n) (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (pr : ℝ × ℝ × Pos d) (K : Set (PairParam d)) (R δa : ℝ) : Set (Fiv5In d k) :=
  {z | (∀ j, ‖chartC l ρ z j‖ ≤ R ∧ ‖chartP ρ z j‖ ≤ R) ∧
    (∀ i j : Fin n, i ≠ j → 8 * sepB 3 (2 * n) < ‖chartC l ρ z i - chartC l ρ z j‖) ∧
    (∀ j : Fin n, j.val ≠ 0 → (ρ j).2.2 ∈ K) ∧
    ‖pr.2.2‖ = 1 ∧ inner ℝ pr.2.2 (capRef d σ) = 0 ∧
    ‖‖z.2.1‖⁻¹ • z.2.1 - capRef d σ‖ ≤ 1 / 2 ∧
    chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1 ∈ K ∧
    δa < ‖(z.1 ⟨0, by omega⟩).1 - z.2.2‖ ∧ δa < |inner ℝ ((z.1 ⟨0, by omega⟩).1 - z.2.2) z.2.1|}

/-- The restricted set in coordinates. -/
def fiv5S {n k : ℕ} (hk : 2 ≤ k) (l : Fin n) (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (pr : ℝ × ℝ × Pos d) (K : Set (PairParam d)) (R δa : ℝ) : Set (Fin (2 * d * k) → ℝ) :=
  fiv5InE d k hk ⁻¹' fiv5SIn hk l σ ρ pr K R δa

end KineticRiesz.Impl.LaneG.FailEnt
