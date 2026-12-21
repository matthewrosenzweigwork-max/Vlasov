module

public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Impl.LaneN.Packet.Section0
public import KineticRiesz.Impl.LaneN.Packet.Section0b
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit false

public section

/-!
# lem:packet S-B2 `ibp_composition` (lane P, Sonnet 5.5)

Source: l.7551-7556 (Step 3, near part): with `B = (D_ξ Z_u)⁻¹`, `T_i A = ∑_l ∂_{ξ_l}(B_{li} A)` and
`(∂_i H)(Z) = ∑_l B_{li} ∂_{ξ_l}(H ∘ Z)`, integration by parts gives
`∫ A (∂_{i_1}⋯∂_{i_k} H)(Z ξ) dξ = (-1)^k ∫ (T_{i_k}⋯T_{i_1} A) H(Z ξ) dξ`.
Statement: Workers/H/notes/P12_P16_SPLIT.txt (c81ea916), S-B2; conventions of its section 0.

* `ibp_composition`: `Z : Pos d → Pos d` of class `C^{k+1}`, `B x` the two-sided inverse of `fderiv ℝ Z x`
  (`B` of class `C^k` is derived), `A` of class `C^k` with compact support, `H` of class `C^k`,
  directions `i : Fin k → Fin d`.  Conclusion: both integrands are integrable and the identity holds.
* S0 re-point (LANES 71/73/75): `Bent`, `Tmap` come from `KineticRiesz.Impl.LaneN.Packet.Section0` and `eV`, `pd`, `pdList`
  from `...Section0b` (byte copies of this lane's earlier local definitions); the statement and proofs are those of
  `IbpComp.ibp_composition`.  `T_{i_k}⋯T_{i_1} A` is `(List.ofFn i).foldl (fun F j => Tmap B j F) A`, as in N's S-B3.
  The original `IbpComp.lean` is unchanged.
No frozen statement; proof-internal helper for lem:packet.
-/

namespace KineticRiesz.Impl.LaneP.IbpCompS0

open MeasureTheory KineticRiesz.Impl.LaneN.Packet

variable {d : ℕ}

theorem contDiff_Bent {n : WithTop ℕ∞} {B : Pos d → Pos d →L[ℝ] Pos d} (hB : ContDiff ℝ n B)
    (l i : Fin d) : ContDiff ℝ n (Bent B l i) :=
  ContDiff.inner ℝ contDiff_const (hB.clm_apply contDiff_const)

theorem contDiff_pd {n : ℕ} {f : Pos d → ℝ} (hf : ContDiff ℝ ((n : WithTop ℕ∞) + 1) f)
    (l : Fin d) : ContDiff ℝ n (pd l f) :=
  (hf.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

theorem contDiff_Tmap {n : ℕ} {B : Pos d → Pos d →L[ℝ] Pos d} {F : Pos d → ℝ}
    (hB : ContDiff ℝ ((n : WithTop ℕ∞) + 1) B) (hF : ContDiff ℝ ((n : WithTop ℕ∞) + 1) F)
    (i : Fin d) : ContDiff ℝ n (Tmap B i F) := by
  unfold Tmap
  refine ContDiff.sum (fun l _ => ?_)
  exact ((contDiff_Bent hB l i).mul hF |>.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

theorem hasCompactSupport_Tmap {B : Pos d → Pos d →L[ℝ] Pos d} {F : Pos d → ℝ}
    (hF : HasCompactSupport F) (i : Fin d) : HasCompactSupport (Tmap B i F) := by
  have h : ∀ l ∈ (Finset.univ : Finset (Fin d)),
      HasCompactSupport (fun ξ => fderiv ℝ (fun x => Bent B l i x * F x) ξ (eV l)) := fun l _ =>
    (HasCompactSupport.mul_left (f := Bent B l i) hF).fderiv_apply (𝕜 := ℝ) (eV l)
  have := Finset.sum_induction (s := Finset.univ)
    (f := fun l => fun ξ => fderiv ℝ (fun x => Bent B l i x * F x) ξ (eV l))
    (p := fun g => HasCompactSupport g) (fun _ _ ha hb => ha.add hb) HasCompactSupport.zero h
  convert this using 1
  funext ξ
  simp [Tmap, Finset.sum_apply]

theorem sum_Bent_smul_eV (B : Pos d → Pos d →L[ℝ] Pos d) (i : Fin d) (ξ : Pos d) :
    ∑ l, Bent B l i ξ • eV l = B ξ (eV i) := by
  have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' (B ξ (eV i))
  simp only [EuclideanSpace.basisFun_apply] at h
  exact h

/-- Chain rule with `B = (DZ)⁻¹` (right inverse suffices):
`(∂_i G)(Z ξ) = ∑_l B_{l i}(ξ) ∂_{ξ_l}(G ∘ Z)(ξ)`. -/
theorem pd_comp_eq_sum {Z : Pos d → Pos d} {B : Pos d → Pos d →L[ℝ] Pos d} {G : Pos d → ℝ}
    (hZ : Differentiable ℝ Z) (hG : Differentiable ℝ G)
    (hB1 : ∀ x, (fderiv ℝ Z x).comp (B x) = 1) (i : Fin d) (ξ : Pos d) :
    pd i G (Z ξ) = ∑ l, Bent B l i ξ * pd l (fun x => G (Z x)) ξ := by
  have hcomp : ∀ l, pd l (fun x => G (Z x)) ξ = fderiv ℝ G (Z ξ) (fderiv ℝ Z ξ (eV l)) := by
    intro l
    show fderiv ℝ (G ∘ Z) ξ (eV l) = _
    rw [fderiv_comp ξ (hG _) (hZ ξ)]
    rfl
  simp_rw [hcomp]
  have h1 : ∑ l, Bent B l i ξ * fderiv ℝ G (Z ξ) (fderiv ℝ Z ξ (eV l)) =
      fderiv ℝ G (Z ξ) (fderiv ℝ Z ξ (∑ l, Bent B l i ξ • eV l)) := by
    simp [map_sum, map_smul, smul_eq_mul]
  rw [h1, sum_Bent_smul_eV]
  have h2 : fderiv ℝ Z ξ (B ξ (eV i)) = eV i := by
    have := congrArg (fun L => L (eV i)) (hB1 ξ)
    simpa using this
  rw [h2]
  rfl

/-- Base step (`k = 1`): one integration by parts across the change of variables `Z`. -/
theorem ibp_one {Z : Pos d → Pos d} {B : Pos d → Pos d →L[ℝ] Pos d} {A G : Pos d → ℝ}
    (hZ : ContDiff ℝ 1 Z) (hB : ContDiff ℝ 1 B)
    (hB1 : ∀ x, (fderiv ℝ Z x).comp (B x) = 1)
    (hA : ContDiff ℝ 1 A) (hAc : HasCompactSupport A) (hG : ContDiff ℝ 1 G) (i : Fin d) :
    Integrable (fun ξ => A ξ * pd i G (Z ξ)) ∧ Integrable (fun ξ => Tmap B i A ξ * G (Z ξ)) ∧
      ∫ ξ, A ξ * pd i G (Z ξ) = -∫ ξ, Tmap B i A ξ * G (Z ξ) := by
  have hZd : Differentiable ℝ Z := hZ.differentiable one_ne_zero
  have hGd : Differentiable ℝ G := hG.differentiable one_ne_zero
  have hGZ : ContDiff ℝ 1 (fun x => G (Z x)) := hG.comp hZ
  have hGZd : Differentiable ℝ (fun x => G (Z x)) := hGZ.differentiable one_ne_zero
  have hpdG : Continuous (pd i G) := (contDiff_pd (n := 0) (by simpa using hG) i).continuous
  have hTmap : Continuous (Tmap B i A) :=
    (contDiff_Tmap (n := 0) (by simpa using hB) (by simpa using hA) i).continuous
  have hgdl : ∀ l, Continuous (pd l (fun y => G (Z y))) := fun l =>
    (contDiff_pd (n := 0) (by simpa using hGZ) l).continuous
  have hBe : ∀ l, ContDiff ℝ 1 (fun x => Bent B l i x * A x) := fun l =>
    (contDiff_Bent hB l i).mul hA
  have hBec : ∀ l, HasCompactSupport (fun x => Bent B l i x * A x) := fun l =>
    HasCompactSupport.mul_left (f := Bent B l i) hAc
  have hDf : ∀ l, Continuous (fun x => fderiv ℝ (fun y => Bent B l i y * A y) x (eV l)) :=
    fun l => ((hBe l).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDfc : ∀ l, HasCompactSupport
      (fun x => fderiv ℝ (fun y => Bent B l i y * A y) x (eV l)) := fun l =>
    (hBec l).fderiv_apply (𝕜 := ℝ) (eV l)
  have hint : ∀ l ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun ξ => (Bent B l i ξ * A ξ) * pd l (fun x => G (Z x)) ξ) := fun l _ =>
    (((hBe l).continuous.mul (hgdl l)).integrable_of_hasCompactSupport
      ((hBec l).mul_right (f' := fun x => pd l (fun y => G (Z y)) x)))
  have hint2 : ∀ l ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun ξ => fderiv ℝ (fun x => Bent B l i x * A x) ξ (eV l) * G (Z ξ)) :=
    fun l _ => (((hDf l).mul hGZ.continuous).integrable_of_hasCompactSupport
      ((hDfc l).mul_right (f' := fun ξ => G (Z ξ))))
  refine ⟨?_, ?_, ?_⟩
  · exact (hA.continuous.mul (hpdG.comp hZ.continuous)).integrable_of_hasCompactSupport
      (hAc.mul_right (f' := fun ξ => pd i G (Z ξ)))
  · exact (hTmap.mul (hGZ.continuous)).integrable_of_hasCompactSupport
      ((hasCompactSupport_Tmap hAc i).mul_right (f' := fun ξ => G (Z ξ)))
  · have hrw : ∀ ξ, A ξ * pd i G (Z ξ) =
        ∑ l, (Bent B l i ξ * A ξ) * pd l (fun x => G (Z x)) ξ := by
      intro ξ
      rw [pd_comp_eq_sum hZd hGd hB1 i ξ, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    have hl : ∀ l, ∫ ξ, (Bent B l i ξ * A ξ) * pd l (fun x => G (Z x)) ξ =
        -∫ ξ, fderiv ℝ (fun x => Bent B l i x * A x) ξ (eV l) * G (Z ξ) := by
      intro l
      exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := eV l)
        (f := fun x => Bent B l i x * A x) (g := fun x => G (Z x))
        (hint2 l (Finset.mem_univ l))
        (hint l (Finset.mem_univ l))
        ((((hBe l).continuous.mul hGZ.continuous).integrable_of_hasCompactSupport
          ((hBec l).mul_right (f' := fun ξ => G (Z ξ)))))
        (fun x _ => (hBe l).differentiable one_ne_zero x)
        (fun x _ => hGZd x)
    simp_rw [hrw]
    rw [integral_finsetSum _ hint, Finset.sum_congr rfl (fun l _ => hl l), Finset.sum_neg_distrib,
      ← integral_finsetSum _ hint2]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
    simp [Tmap, Finset.sum_mul]

theorem contDiff_ringInverse_comp' {n : WithTop ℕ∞} {Q : Pos d → Pos d →L[ℝ] Pos d}
    (hQ : ContDiff ℝ n Q) (hu : ∀ x, IsUnit (Q x)) :
    ContDiff ℝ n (fun x => Ring.inverse (Q x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨u, hu'⟩ := hu x
  have h1 : ContDiffAt ℝ n (Ring.inverse : (Pos d →L[ℝ] Pos d) → Pos d →L[ℝ] Pos d) (Q x) := by
    rw [← hu']
    exact contDiffAt_ringInverse ℝ u
  exact h1.comp x hQ.contDiffAt

/-- `B` with `DZ ∘ B = B ∘ DZ = 1` is as smooth as `DZ`. -/
theorem contDiff_of_two_sided {n : ℕ} {Z : Pos d → Pos d} {B : Pos d → Pos d →L[ℝ] Pos d}
    (hZ : ContDiff ℝ ((n : WithTop ℕ∞) + 1) Z)
    (hB1 : ∀ x, (fderiv ℝ Z x).comp (B x) = 1) (hB2 : ∀ x, (B x).comp (fderiv ℝ Z x) = 1) :
    ContDiff ℝ n B := by
  let u : ∀ x, (Pos d →L[ℝ] Pos d)ˣ := fun x => ⟨fderiv ℝ Z x, B x, hB1 x, hB2 x⟩
  have hu : ∀ x, IsUnit (fderiv ℝ Z x) := fun x => ⟨u x, rfl⟩
  have hBeq : B = fun x => Ring.inverse (fderiv ℝ Z x) := by
    funext x
    have h := Ring.inverse_unit (u x)
    exact h.symm
  rw [hBeq]
  exact contDiff_ringInverse_comp' (hZ.fderiv_right (m := n) le_rfl) hu

theorem contDiff_pdList : ∀ (l : List (Fin d)) (H : Pos d → ℝ) (n : ℕ),
    ContDiff ℝ ((l.length + n : ℕ) : WithTop ℕ∞) H → ContDiff ℝ (n : WithTop ℕ∞) (pdList l H)
  | [], H, n, h => by simpa [pdList] using h
  | i :: l, H, n, h => by
      have h' : ContDiff ℝ (((n + 1 : ℕ)) : WithTop ℕ∞) (pdList l H) :=
        contDiff_pdList l H (n + 1) (by
          have : (l.length + (n + 1) : ℕ) = (i :: l).length + n := by simp; ring
          rw [this]; exact h)
      exact contDiff_pd (n := n) (by simpa [Nat.cast_succ] using h') i

/-- The iterated integration by parts, by induction on the list of directions.  The iterate
`T_{i_k} ⋯ T_{i_1} A` is `l.foldl (fun F j => Tmap B j F) A` for `l = [i_1, …, i_k]`. -/
theorem ibp_list {Z : Pos d → Pos d} {B : Pos d → Pos d →L[ℝ] Pos d}
    (hB1 : ∀ x, (fderiv ℝ Z x).comp (B x) = 1) (hB2 : ∀ x, (B x).comp (fderiv ℝ Z x) = 1) :
    ∀ (l : List (Fin d)) (A H : Pos d → ℝ),
      ContDiff ℝ ((l.length : WithTop ℕ∞) + 1) Z → ContDiff ℝ (l.length : WithTop ℕ∞) A →
      HasCompactSupport A → ContDiff ℝ (l.length : WithTop ℕ∞) H →
      Integrable (fun ξ => A ξ * pdList l H (Z ξ)) ∧
        Integrable (fun ξ => l.foldl (fun F j => Tmap B j F) A ξ * H (Z ξ)) ∧
        ∫ ξ, A ξ * pdList l H (Z ξ) =
          (-1) ^ l.length * ∫ ξ, l.foldl (fun F j => Tmap B j F) A ξ * H (Z ξ)
  | [], A, H, hZ, hA, hAc, hH => by
      have hZc : Continuous Z := by
        have : ContDiff ℝ 1 Z := by simpa using hZ
        exact this.continuous
      have hint : Integrable (fun ξ => A ξ * H (Z ξ)) :=
        (hA.continuous.mul (hH.continuous.comp hZc)).integrable_of_hasCompactSupport
          (hAc.mul_right (f' := fun ξ => H (Z ξ)))
      refine ⟨by simpa [pdList] using hint, by simpa [pdList] using hint, by simp [pdList]⟩
  | i :: l, A, H, hZ, hA, hAc, hH => by
      have hlen : (((i :: l).length : ℕ) : WithTop ℕ∞) = (l.length : WithTop ℕ∞) + 1 := by
        simp
      rw [hlen] at hZ hA hH
      have hZ1 : ContDiff ℝ 1 Z := hZ.of_le (by
        norm_cast; omega)
      have hA1 : ContDiff ℝ 1 A := hA.of_le (by
        norm_cast; omega)
      have hBc : ContDiff ℝ ((l.length : WithTop ℕ∞) + 1) B :=
        contDiff_of_two_sided (n := l.length + 1) (by simpa [Nat.cast_succ] using hZ) hB1 hB2
      have hB1' : ContDiff ℝ 1 B := hBc.of_le (by
        norm_cast; omega)
      have hG : ContDiff ℝ 1 (pdList l H) := by
        have := contDiff_pdList l H 1 (by
          have h2 : ((l.length + 1 : ℕ) : WithTop ℕ∞) = (l.length : WithTop ℕ∞) + 1 := by
            simp
          rw [h2]; exact hH)
        simpa using this
      obtain ⟨I1, -, E1⟩ := ibp_one hZ1 hB1' hB1 hA1 hAc hG i
      have hA' : ContDiff ℝ (l.length : WithTop ℕ∞) (Tmap B i A) :=
        contDiff_Tmap (n := l.length) hBc hA i
      have hAc' : HasCompactSupport (Tmap B i A) := hasCompactSupport_Tmap hAc i
      obtain ⟨-, J2, E2⟩ := ibp_list hB1 hB2 l (Tmap B i A) H
        (hZ.of_le (by norm_cast; omega)) hA' hAc' (hH.of_le (by norm_cast; omega))
      refine ⟨I1, ?_, ?_⟩
      · simpa [List.foldl_cons] using J2
      · have e1 : ∫ ξ, A ξ * pdList (i :: l) H (Z ξ) = -∫ ξ, Tmap B i A ξ * pdList l H (Z ξ) :=
          E1
        rw [e1]
        simp only [List.foldl_cons, List.length_cons, pow_succ]
        rw [E2]
        ring

/-- **S-B2 `ibp_composition`** (source l.7551-7556).  `Z` of class `C^{k+1}` with `DZ(x)` invertible
with inverse `B(x)`, `A` of class `C^k` with compact support, `H` of class `C^k`, directions
`i_1, …, i_k`:
`∫ A(ξ) (∂_{i_1} ⋯ ∂_{i_k} H)(Z ξ) dξ = (-1)^k ∫ (T_{i_k} ⋯ T_{i_1} A)(ξ) H(Z ξ) dξ`,
with both integrands integrable.  (That `B` is of class `C^k` is derived, not assumed.) -/
theorem ibp_composition {k : ℕ} {Z : Pos d → Pos d} {B : Pos d → Pos d →L[ℝ] Pos d}
    (hZ : ContDiff ℝ ((k : WithTop ℕ∞) + 1) Z)
    (hB1 : ∀ x, (fderiv ℝ Z x).comp (B x) = 1) (hB2 : ∀ x, (B x).comp (fderiv ℝ Z x) = 1)
    {A H : Pos d → ℝ} (hA : ContDiff ℝ k A) (hAc : HasCompactSupport A) (hH : ContDiff ℝ k H)
    (i : Fin k → Fin d) :
    Integrable (fun ξ => A ξ * pdList (List.ofFn i) H (Z ξ)) ∧
      Integrable (fun ξ => (List.ofFn i).foldl (fun F j => Tmap B j F) A ξ * H (Z ξ)) ∧
      ∫ ξ, A ξ * pdList (List.ofFn i) H (Z ξ) =
        (-1) ^ k * ∫ ξ, (List.ofFn i).foldl (fun F j => Tmap B j F) A ξ * H (Z ξ) := by
  have h := ibp_list hB1 hB2 (List.ofFn i) A H (by simpa using hZ) (by simpa using hA) hAc
    (by simpa using hH)
  simpa using h

end KineticRiesz.Impl.LaneP.IbpCompS0
