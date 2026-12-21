module

public import KineticRiesz.Impl.LaneD.SrcTop
public import KineticRiesz.Impl.LaneD.TransTop

/-!
# lem:local, node L4 step 2: the top-order representation at one phase point (lane D)

Source: proof of lem:local, l.9648-9672. Differentiate `f_t = f₀ ∘ Z_{0,t}` `m = k + 2` times. Take the top flow derivative
from Duhamel (VarTop). Isolate the costly source `D^mG_r(X_r)[…]` (SrcTop). All the rest is bounded by lower orders
(TransTop and the srcTop remainder).

`l4_rep` (fixed `z`, directions `E : Fin (k+2) → Phase d`) gives
`|D^{k+2}(f₀ ∘ Z₀) z E + Σ_{c, length = k+1} ∫_0^t Df₀(Z₀ z)(P 0 r (0, D^{k+2}G_r(X_r z)[aRep c z r E])) dr|
   ≤ K₁ · TT · ∏‖E‖ + ‖Df₀(Z₀ z)‖ · M · t`
whenever `‖P 0 r‖ · SB r ≤ M` on `(0, t]`. Here `TT` is the TransTop sum and `SB r` is the srcTop bound.
`continuous_topTerm` gives joint continuity in `(r, z)` of the costly summands. Hypotheses on arbitrary functions;
no frozen statement.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Function KineticRiesz

namespace KineticRiesz.Impl.LaneD.L4Rep

open KineticRiesz.Impl.LaneD.JointCont KineticRiesz.Impl.LaneD.VarTop KineticRiesz.Impl.LaneD.SrcTop
  KineticRiesz.Impl.LaneD.TransTop KineticRiesz.Impl.LaneD.FlowDeriv

variable {d : ℕ}

/-- The arguments of the costly field derivative: the `k+1` block vectors `D^{|B_i|}X_r z[E|_{B_i}]` (all blocks are
singletons), followed by `fst (DZ_r z E_last)`. -/
@[expose, irreducible] noncomputable def aRep {k : ℕ} (Z : ℝ → Phase d → Phase d) (c : OrderedFinpartition (k + 1))
    (z : Phase d) (r : ℝ) (E : Fin (k + 2) → Phase d) : Fin (k + 2) → Pos d :=
  if h : c.length = k + 1 then
    Fin.snoc (fun i : Fin (k + 1) => iteratedFDeriv ℝ (c.partSize (Fin.cast h.symm i)) (fun y => (Z r y).1) z
        (fun l => Fin.init E (c.emb (Fin.cast h.symm i) l)))
      (fderiv ℝ (Z r) z (E (Fin.last (k + 1)))).1
  else 0

theorem aRep_of_length {k : ℕ} (Z : ℝ → Phase d → Phase d) {c : OrderedFinpartition (k + 1)}
    (h : c.length = k + 1) (z : Phase d) (r : ℝ) (E : Fin (k + 2) → Phase d) :
    aRep Z c z r E = Fin.snoc (fun i : Fin (k + 1) =>
        iteratedFDeriv ℝ (c.partSize (Fin.cast h.symm i)) (fun y => (Z r y).1) z
          (fun l => Fin.init E (c.emb (Fin.cast h.symm i) l)))
      (fderiv ℝ (Z r) z (E (Fin.last (k + 1)))).1 := by
  unfold aRep; split_ifs; rfl

theorem iteratedFDeriv_snoc_cast {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E → F) (x : E) (b : E) :
    ∀ {n n' : ℕ} (h : n = n') (α : Fin n → E),
      iteratedFDeriv ℝ (n + 1) G x (Fin.snoc α b) =
        iteratedFDeriv ℝ (n' + 1) G x (Fin.snoc (fun i => α (Fin.cast h.symm i)) b)
  | _, _, rfl, _ => rfl

/-- The atomic Faà di Bruno term, as one derivative of `G` of order `n + 1`. -/
theorem compAlong_top_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (G : Pos d → Pos d) (x : Pos d) (c : OrderedFinpartition n) (hc : c.length = n)
    (g : ∀ i : Fin c.length, ContinuousMultilinearMap ℝ (fun _ : Fin (c.partSize i) => E) (Pos d))
    (v : Fin n → E) (b : Pos d) :
    (c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length (fderiv ℝ G) x) g) v b =
      iteratedFDeriv ℝ (n + 1) G x
        (Fin.snoc (fun i => g (Fin.cast hc.symm i) (v ∘ c.emb (Fin.cast hc.symm i))) b) := by
  rw [OrderedFinpartition.compAlongOrderFinpartition_apply]
  change iteratedFDeriv ℝ c.length (fderiv ℝ G) x (fun i => g i (v ∘ c.emb i)) b = _
  rw [← iteratedFDeriv_snoc_cast G x b hc (fun i => g i (v ∘ c.emb i)), iteratedFDeriv_succ_apply_right,
    Fin.init_snoc, Fin.snoc_last]

/-- A kinetic field `H r p = (p.2, G r p.1)` with `JC H` has `JC G`. -/
theorem jc_of_kin {H : ℝ → Phase d → Phase d} {G : ℝ → Pos d → Pos d} (hH : JC H)
    (hHG : ∀ r p, H r p = (p.2, G r p.1)) : JC G := by
  have hinl : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Pos d => (x, (0 : Pos d))) :=
    contDiff_id.prodMk contDiff_const
  have h := JC.comp (JC.const (X := ℝ) (contDiff_snd (𝕜 := ℝ) (E := Pos d) (F := Pos d)))
    (JC.comp hH (JC.const (X := ℝ) hinl))
  have he : G = fun r => Prod.snd ∘ (H r ∘ fun x : Pos d => (x, (0 : Pos d))) := by
    funext r x
    simp [hHG]
  rw [he]
  exact h


theorem continuous_apply_cmm {X : Type*} [TopologicalSpace X] {n : ℕ} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {A : X → ContinuousMultilinearMap ℝ (fun _ : Fin n => Pos d) F}
    {v : X → Fin n → Pos d} (hA : Continuous A) (hv : Continuous v) :
    Continuous (fun p => A p (v p)) :=
  hA.eval hv

theorem continuous_snoc {X : Type*} [TopologicalSpace X] {n : ℕ} {α : X → Fin n → Pos d}
    {b : X → Pos d} (hα : Continuous α) (hb : Continuous b) :
    Continuous (fun p => (Fin.snoc (α p) (b p) : Fin (n + 1) → Pos d)) := by
  refine continuous_pi fun j => ?_
  induction j using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using hb
  | cast i =>
    simp only [Fin.snoc_castSucc]
    exact (continuous_apply i).comp hα

/-- Joint continuity in `(r, z)` of the arguments `aRep`. -/
theorem continuous_aRep {Z : ℝ → Phase d → Phase d} (hZ : JC Z) {k : ℕ}
    (c : OrderedFinpartition (k + 1)) (E : Fin (k + 2) → Phase d) :
    Continuous (fun p : ℝ × Phase d => aRep Z c p.2 p.1 E) := by
  by_cases h : c.length = k + 1
  · have he : (fun p : ℝ × Phase d => aRep Z c p.2 p.1 E) = fun p => Fin.snoc
        (fun i : Fin (k + 1) => iteratedFDeriv ℝ (c.partSize (Fin.cast h.symm i)) (fun y => (Z p.1 y).1) p.2
          (fun l => Fin.init E (c.emb (Fin.cast h.symm i) l)))
        (fderiv ℝ (Z p.1) p.2 (E (Fin.last (k + 1)))).1 :=
      funext fun p => aRep_of_length Z h p.2 p.1 E
    rw [he]
    have hX : JC (fun r => fun y => (Z r y).1) :=
      JC.comp (JC.const (X := ℝ) (contDiff_fst (𝕜 := ℝ) (E := Pos d) (F := Pos d))) hZ
    have hD : Continuous (fun p : ℝ × Phase d => fderiv ℝ (Z p.1) p.2) := hZ.fderiv.continuous
    refine continuous_snoc (continuous_pi fun i => ?_)
      (continuous_fst.comp ((ContinuousLinearMap.apply ℝ (Phase d) (E (Fin.last (k + 1)))).continuous.comp hD))
    have h2 : Continuous (fun p : ℝ × Phase d =>
        iteratedFDeriv ℝ (c.partSize (Fin.cast h.symm i)) (fun y => (Z p.1 y).1) p.2) := hX.2 _
    exact (ContinuousMultilinearMap.apply ℝ (fun _ => Phase d) (Pos d)
      (fun l => Fin.init E (c.emb (Fin.cast h.symm i) l))).continuous.comp h2
  · have he : (fun p : ℝ × Phase d => aRep Z c p.2 p.1 E) = fun _ => 0 :=
      funext fun p => by unfold aRep; split_ifs; rfl
    rw [he]
    exact continuous_const

theorem continuous_iteratedFDeriv_along {Z : ℝ → Phase d → Phase d} {G : ℝ → Pos d → Pos d} (hZ : JC Z)
    (hG : JC G) (n : ℕ) :
    Continuous (fun p : ℝ × Phase d => iteratedFDeriv ℝ n (G p.1) (Z p.1 p.2).1) := by
  have hZc : Continuous (fun p : ℝ × Phase d => Z p.1 p.2) := hZ.continuous
  have h2 : Continuous (fun p : ℝ × Phase d => ((p.1, (Z p.1 p.2).1) : ℝ × Pos d)) :=
    continuous_fst.prodMk (continuous_fst.comp hZc)
  exact (hG.2 n).comp h2

/-- Joint continuity in `(r, z)` of the costly summand. -/
theorem continuous_topTerm {Z : ℝ → Phase d → Phase d} {G : ℝ → Pos d → Pos d} (hZ : JC Z)
    (hG : JC G) {k : ℕ} (c : OrderedFinpartition (k + 1)) (E : Fin (k + 2) → Phase d) :
    Continuous (fun p : ℝ × Phase d =>
      iteratedFDeriv ℝ (k + 2) (G p.1) (Z p.1 p.2).1 (aRep Z c p.2 p.1 E)) := by
  have hGc := continuous_iteratedFDeriv_along hZ hG (k + 2)
  exact continuous_apply_cmm
    (A := fun p : ℝ × Phase d => iteratedFDeriv ℝ (k + 2) (G p.1) (Z p.1 p.2).1)
    (v := fun p : ℝ × Phase d => aRep Z c p.2 p.1 E) hGc (continuous_aRep hZ c E)

/-- The costly summand along `r ↦ (r, z)`, embedded in the velocity block. -/
theorem continuous_topTerm_slice {Z : ℝ → Phase d → Phase d} {G : ℝ → Pos d → Pos d} (hZ : JC Z)
    (hG : JC G) {k : ℕ} (c : OrderedFinpartition (k + 1)) (E : Fin (k + 2) → Phase d) (z : Phase d) :
    Continuous (fun r => ((0 : Pos d), iteratedFDeriv ℝ (k + 2) (G r) (Z r z).1 (aRep Z c z r E))) := by
  have h := (continuous_topTerm hZ hG c E).comp (continuous_id.prodMk (continuous_const (y := z)))
  exact continuous_const.prodMk h

/-- The algebra of step 2, for abstract data. -/
theorem rep_core {ι : Type} (Fl : Finset ι) (L : Phase d →L[ℝ] ℝ) {P0 : ℝ → Phase d →L[ℝ] Phase d}
    {Sw : ℝ → Phase d} {Tc : ι → ℝ → Phase d} {t M a T1 : ℝ} {bv : Phase d}
    (hPc : Continuous P0) (hSwc : Continuous Sw) (hTcc : ∀ c, Continuous (Tc c)) (ht : 0 ≤ t)
    (hab : |a - L bv| ≤ T1) (hb : bv = -∫ r in (0 : ℝ)..t, P0 r (Sw r))
    (hM : ∀ r ∈ uIoc (0 : ℝ) t, ‖P0 r‖ * ‖Sw r - ∑ c ∈ Fl, Tc c r‖ ≤ M) :
    |a + ∑ c ∈ Fl, ∫ r in (0 : ℝ)..t, L (P0 r (Tc c r))| ≤ T1 + ‖L‖ * (M * t) := by
  have hI1 : ∀ c, IntervalIntegrable (fun r => L (P0 r (Tc c r))) volume 0 t := fun c =>
    (L.continuous.comp (hPc.clm_apply (hTcc c))).intervalIntegrable 0 t
  have hTsc : Continuous (fun r => ∑ c ∈ Fl, Tc c r) := continuous_finsetSum _ fun c _ => hTcc c
  have hI2 : IntervalIntegrable (fun r => L (P0 r (Sw r - ∑ c ∈ Fl, Tc c r))) volume 0 t :=
    (L.continuous.comp (hPc.clm_apply (hSwc.sub hTsc))).intervalIntegrable 0 t
  have hI3 : IntervalIntegrable (fun r => P0 r (Sw r)) volume 0 t :=
    (hPc.clm_apply hSwc).intervalIntegrable 0 t
  have hpt : ∀ r, L (P0 r (Sw r)) =
      L (P0 r (Sw r - ∑ c ∈ Fl, Tc c r)) + ∑ c ∈ Fl, L (P0 r (Tc c r)) := fun r => by
    rw [map_sub, map_sub, map_sum, map_sum]; abel
  have hsplit : L bv + ∑ c ∈ Fl, ∫ r in (0 : ℝ)..t, L (P0 r (Tc c r)) =
      -∫ r in (0 : ℝ)..t, L (P0 r (Sw r - ∑ c ∈ Fl, Tc c r)) := by
    rw [hb, map_neg, ← L.intervalIntegral_comp_comm hI3]
    simp_rw [hpt]
    have hI4 : IntervalIntegrable (fun r => ∑ c ∈ Fl, L (P0 r (Tc c r))) volume 0 t :=
      (continuous_finsetSum _ fun c _ => L.continuous.comp (hPc.clm_apply (hTcc c))).intervalIntegrable 0 t
    rw [intervalIntegral.integral_add hI2 hI4,
      intervalIntegral.integral_finsetSum fun c _ => hI1 c]
    abel
  have hR : ‖∫ r in (0 : ℝ)..t, L (P0 r (Sw r - ∑ c ∈ Fl, Tc c r))‖ ≤ ‖L‖ * M * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
    calc ‖L (P0 r (Sw r - ∑ c ∈ Fl, Tc c r))‖ ≤ ‖L‖ * ‖P0 r (Sw r - ∑ c ∈ Fl, Tc c r)‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (‖P0 r‖ * ‖Sw r - ∑ c ∈ Fl, Tc c r‖) :=
          mul_le_mul_of_nonneg_left ((P0 r).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖L‖ * M := mul_le_mul_of_nonneg_left (hM r hr) (norm_nonneg _)
  rw [sub_zero, abs_of_nonneg ht] at hR
  have hkey : a + ∑ c ∈ Fl, ∫ r in (0 : ℝ)..t, L (P0 r (Tc c r)) =
      (a - L bv) - ∫ r in (0 : ℝ)..t, L (P0 r (Sw r - ∑ c ∈ Fl, Tc c r)) := by
    rw [← neg_add_eq_sub (∫ r in (0 : ℝ)..t, _), ← hsplit]; ring
  rw [hkey]
  refine (abs_sub _ _).trans (add_le_add hab ?_)
  rw [← Real.norm_eq_abs]
  calc _ ≤ ‖L‖ * M * t := hR
    _ = ‖L‖ * (M * t) := by ring

/-- **L4 step 2.** Top-order representation of `D^{k+2}(f₀ ∘ Z₀)` at one phase point. -/
theorem l4_rep : ∃ K1 K2 : ℝ, 0 ≤ K1 ∧ 0 ≤ K2 ∧
    ∀ {f₀ : Phase d → ℝ} {H Z : ℝ → Phase d → Phase d} {G : ℝ → Pos d → Pos d} {t : ℝ},
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → JC H → JC Z → (∀ r p, H r p = (p.2, G r p.1)) →
    (∀ u z, fderiv ℝ (Z u) z =
      1 - ∫ r in u..t, (fderiv ℝ (H r) (Z r z)).comp (fderiv ℝ (Z r) z)) →
    0 ≤ t → ∀ (k : ℕ) (z : Phase d) {P : ℝ → ℝ → Phase d →L[ℝ] Phase d}, Continuous (uncurry P) →
    (∀ u r, P u r = 1 - ∫ s in u..r, (fderiv ℝ (H s) (Z s z)).comp (P s r)) →
    ∀ (E : Fin (k + 2) → Phase d) (M : ℝ),
    (∀ r ∈ uIoc (0 : ℝ) t, ‖P 0 r‖ *
      ((K2 * ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℝ) *
            ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ (H r) (Z r y)) z‖ *
            ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ (Z r)) z‖ +
        (∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length ≠ k + 1),
          ‖iteratedFDeriv ℝ c.length (fderiv ℝ (G r)) (Z r z).1‖ *
            ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) (fun y => (Z r y).1) z‖) *
          ‖fderiv ℝ (Z r) z‖) * (∏ j, ‖Fin.init E j‖) * ‖E (Fin.last (k + 1))‖) ≤ M) →
    |iteratedFDeriv ℝ (k + 2) (f₀ ∘ Z 0) z E +
        ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1),
          ∫ r in (0 : ℝ)..t, fderiv ℝ f₀ (Z 0 z)
            (P 0 r ((0 : Pos d), iteratedFDeriv ℝ (k + 2) (G r) (Z r z).1 (aRep Z c z r E)))| ≤
      K1 * (∑ i ∈ Finset.range (k + 1), ((k + 1).choose (i + 1) : ℝ) *
        ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ f₀ (Z 0 y)) z‖ *
        ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ (Z 0)) z‖) * (∏ j, ‖E j‖) +
      ‖fderiv ℝ f₀ (Z 0 z)‖ * (M * t) := by
  obtain ⟨K1, hK1, hT⟩ := transTop (X := Phase d)
  obtain ⟨K2, hK2, hS⟩ := srcTop (d := d)
  refine ⟨K1, K2, hK1, hK2, fun {f₀ H Z G t} hf₀ hH hZ hHG hvar ht k z P hP hPi E M hM => ?_⟩
  have hG : JC G := jc_of_kin hH hHG
  have hZE : iteratedFDeriv ℝ (k + 2) (Z 0) z E =
      (iteratedFDeriv ℝ (k + 1) (fderiv ℝ (Z 0)) z (Fin.init E)) (E (Fin.last (k + 1))) :=
    iteratedFDeriv_succ_apply_right E
  have hDu := varTop_duhamel hH hZ hvar k z hP hPi (Fin.init E) (E (Fin.last (k + 1))) (u0 := 0) 0
    ⟨le_rfl, ht⟩
  have hTeq : ∀ r, ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1),
      ((0 : Pos d), (c.compAlongOrderedFinpartition
        (iteratedFDeriv ℝ c.length (fderiv ℝ (G r)) (Z r z).1)
        (fun i => iteratedFDeriv ℝ (c.partSize i) (fun y => (Z r y).1) z)) (Fin.init E)
          (fderiv ℝ (Z r) z (E (Fin.last (k + 1)))).1) =
      ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1),
        ((0 : Pos d), iteratedFDeriv ℝ (k + 2) (G r) (Z r z).1 (aRep Z c z r E)) := by
    intro r
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc' : c.length = k + 1 := (Finset.mem_filter.1 hc).2
    rw [compAlong_top_eq (G r) _ c hc', aRep_of_length Z hc' z r E]
    rfl
  have hPc : Continuous (fun r => P 0 r) := hP.comp (continuous_const.prodMk continuous_id)
  have hSwc : Continuous (fun r => (Sv H Z (k + 1) z r (Fin.init E)) (E (Fin.last (k + 1)))) :=
    (ContinuousLinearMap.apply ℝ (Phase d) (E (Fin.last (k + 1)))).continuous.comp
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) => Phase d) (Phase d →L[ℝ] Phase d)
        (Fin.init E)).continuous.comp (continuous_Sv hH hZ (k + 1) z))
  have hTcc : ∀ c : OrderedFinpartition (k + 1), Continuous (fun r =>
      ((0 : Pos d), iteratedFDeriv ℝ (k + 2) (G r) (Z r z).1 (aRep Z c z r E))) := fun c =>
    continuous_topTerm_slice hZ hG c E z
  have hab : |iteratedFDeriv ℝ (k + 2) (f₀ ∘ Z 0) z E -
      fderiv ℝ f₀ (Z 0 z) (iteratedFDeriv ℝ (k + 2) (Z 0) z E)| ≤
      K1 * (∑ i ∈ Finset.range (k + 1), ((k + 1).choose (i + 1) : ℝ) *
        ‖iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ f₀ (Z 0 y)) z‖ *
        ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (fderiv ℝ (Z 0)) z‖) * (∏ j, ‖E j‖) :=
    hT hf₀ (hZ.1 0) (k + 1) z E
  have hM' : ∀ r ∈ uIoc (0 : ℝ) t, ‖P 0 r‖ *
      ‖(Sv H Z (k + 1) z r (Fin.init E)) (E (Fin.last (k + 1))) -
        ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1),
          ((0 : Pos d), iteratedFDeriv ℝ (k + 2) (G r) (Z r z).1 (aRep Z c z r E))‖ ≤ M := by
    intro r hr
    rw [← hTeq r]
    exact (mul_le_mul_of_nonneg_left (hS hH hZ hHG hG.1 k z r (Fin.init E) (E (Fin.last (k + 1))))
      (norm_nonneg _)).trans (hM r hr)
  exact rep_core (Finset.univ.filter (fun c : OrderedFinpartition (k + 1) => c.length = k + 1))
    (fderiv ℝ f₀ (Z 0 z)) (P0 := fun r => P 0 r)
    (Sw := fun r => (Sv H Z (k + 1) z r (Fin.init E)) (E (Fin.last (k + 1))))
    (Tc := fun c r => ((0 : Pos d), iteratedFDeriv ℝ (k + 2) (G r) (Z r z).1 (aRep Z c z r E)))
    hPc hSwc hTcc ht hab (hZE.trans hDu) hM'

end KineticRiesz.Impl.LaneD.L4Rep
