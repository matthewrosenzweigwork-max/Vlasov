module

public import KineticRiesz.Impl.LaneG.FailFiv5VarSmooth

/-!
# th:failure (iv), Fiv5 [CHART-LOWER] L3a: the isolated variation, explicitly (lane W)

`isoVarFormula_holds` proves `IsoVarFormulaP d` of `Workers/F/shared/CHART_LOWER_SPLIT.lean.txt` (sha 16527d73) for every `d`;
the type of the theorem is the body of that `def` byte for byte (checked by `Workers/W/notes/bytefit.py`).

For the isolated motion `g z' t = grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t`:
* `g · t` is `C²` (hence differentiable) at every chart point with `w ≠ 0`, `n_σ + e ≠ 0`, `b > 0`
  (`contDiffAt_gz`; staged `contDiffAt_chartPsi`, `contDiff_chartC`, `contDiff_chartP`);
* component `(a, i)` of `D g z ζ` is the translation/boost of group `i` plus, for the pair `i = 0`, the `w`-derivative of
  the I1-C2 witness (`fderiv_gz_apply`);
* member `1` of `Ψ` is minus member `0` (pair antisymmetry), so the pair-0 half differences are `D_w Ψ`.

UNCONDITIONAL. No extra hypotheses. Author W.
-/

set_option autoImplicit false

public section
noncomputable section

open MeasureTheory Set Filter Topology InformationTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal

namespace KineticRiesz.Impl.LaneW

variable {d : ℕ}

theorem contDiffAt_chartW (lam : ℝ) {n k : ℕ} (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (pr : ℝ × ℝ × Pos d) {z : Fiv5In d k} (hb : 0 < pr.1) (hw : z.2.1 ≠ 0)
    (hne : ‖z.2.1‖⁻¹ • z.2.1 + capRef d σ ≠ 0) (i : Fin n) (t : ℝ) :
    ContDiffAt ℝ 2 (fun z' : Fiv5In d k => chartW lam σ ρ pr z' i t) z := by
  by_cases hi : i.val = 0
  · have he : (fun z' : Fiv5In d k => chartW lam σ ρ pr z' i t) =
        (fun w => I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w) t) ∘ fun z' => z'.2.1 := by
      funext z'; simp only [chartW, hi, ↓reduceIte, Function.comp_apply]
    rw [he]
    exact (contDiffAt_chartPsi lam (2 * n) σ (capRef d σ) hb pr.2.1 pr.2.2 hw hne t).comp z (by fun_prop)
  · have he : (fun z' : Fiv5In d k => chartW lam σ ρ pr z' i t) = fun _ => I1C2.Psi lam (2 * n) (ρ i).2.2 t := by
      funext z'; simp only [chartW, hi, ↓reduceIte]
    rw [he]; exact contDiffAt_const

theorem contDiffAt_gz (lam : ℝ) {n k : ℕ} (l : Fin n) (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (pr : ℝ × ℝ × Pos d) {z : Fiv5In d k} (hb : 0 < pr.1) (hw : z.2.1 ≠ 0)
    (hne : ‖z.2.1‖⁻¹ • z.2.1 + capRef d σ ≠ 0) (t : ℝ) :
    ContDiffAt ℝ 2 (fun z' : Fiv5In d k =>
      grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z := by
  unfold grpConfig
  rw [contDiffAt_pi]
  intro j
  have hW := contDiffAt_chartW lam σ ρ pr hb hw hne (finProdFinEquiv.symm j).2 t
  have hW1 : ContDiffAt ℝ 2 (fun z' : Fiv5In d k =>
      (chartW lam σ ρ pr z' (finProdFinEquiv.symm j).2 t (finProdFinEquiv.symm j).1)) z :=
    (contDiffAt_pi.1 hW) _
  have hC := (contDiff_chartC (k := k) l ρ (finProdFinEquiv.symm j).2).contDiffAt (x := z)
  have hP := (contDiff_chartP (k := k) ρ (finProdFinEquiv.symm j).2).contDiffAt (x := z)
  exact ((hC.add (hP.const_smul t)).add hW1.fst).prodMk (hP.add hW1.snd)

theorem fderiv_chartC_apply {n k : ℕ} (l : Fin n) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (z ζ : Fiv5In d k) (i : Fin n) :
    fderiv ℝ (fun z' : Fiv5In d k => chartC l ρ z' i) z ζ =
      (if h : i.val < k - 1 then (ζ.1 ⟨i.val, h⟩).1 else if i = l then ζ.2.2 else 0) := by
  by_cases h : i.val < k - 1
  · have he : (fun z' : Fiv5In d k => chartC l ρ z' i) = fun z' => (z'.1 ⟨i.val, h⟩).1 := by
      funext z'; simp only [chartC, h, ↓reduceDIte]
    rw [he]
    let L : Fiv5In d k →L[ℝ] Pos d := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k - 1) => Pos d × Pos d) ⟨i.val, h⟩).comp
        (ContinuousLinearMap.fst ℝ (Fin (k - 1) → Pos d × Pos d) (Pos d × Pos d)))
    have hL : HasFDerivAt (fun z' : Fiv5In d k => (z'.1 ⟨i.val, h⟩).1) L z := L.hasFDerivAt
    rw [hL.fderiv]
    simp [L, h]
  · by_cases hil : i = l
    · subst hil
      have he : (fun z' : Fiv5In d k => chartC i ρ z' i) = fun z' => z'.2.2 := by
        funext z'; simp only [chartC, h, ↓reduceDIte, ↓reduceIte]
      rw [he]
      let L : Fiv5In d k →L[ℝ] Pos d := (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp
        (ContinuousLinearMap.snd ℝ (Fin (k - 1) → Pos d × Pos d) (Pos d × Pos d))
      have hL : HasFDerivAt (fun z' : Fiv5In d k => z'.2.2) L z := L.hasFDerivAt
      rw [hL.fderiv]
      simp [L, h]
    · have he : (fun z' : Fiv5In d k => chartC l ρ z' i) = fun _ => (ρ i).1 := by
        funext z'; simp only [chartC, h, hil, ↓reduceDIte, ↓reduceIte]
      rw [he]
      simp [h, hil]

theorem fderiv_chartP_apply {n k : ℕ} (ρ : Fin n → Pos d × Pos d × PairParam d)
    (z ζ : Fiv5In d k) (i : Fin n) :
    fderiv ℝ (fun z' : Fiv5In d k => chartP ρ z' i) z ζ =
      (if h : i.val < k - 1 then (ζ.1 ⟨i.val, h⟩).2 else 0) := by
  by_cases h : i.val < k - 1
  · have he : (fun z' : Fiv5In d k => chartP ρ z' i) = fun z' => (z'.1 ⟨i.val, h⟩).2 := by
      funext z'; simp only [chartP, h, ↓reduceDIte]
    rw [he]
    let L : Fiv5In d k →L[ℝ] Pos d := (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k - 1) => Pos d × Pos d) ⟨i.val, h⟩).comp
        (ContinuousLinearMap.fst ℝ (Fin (k - 1) → Pos d × Pos d) (Pos d × Pos d)))
    have hL : HasFDerivAt (fun z' : Fiv5In d k => (z'.1 ⟨i.val, h⟩).2) L z := L.hasFDerivAt
    rw [hL.fderiv]
    simp [L, h]
  · have he : (fun z' : Fiv5In d k => chartP ρ z' i) = fun _ => (ρ i).2.1 := by
      funext z'; simp only [chartP, h, ↓reduceDIte]
    rw [he]
    simp [h]

/-- The fderiv of a function of `w = z.2.1` only. -/
theorem fderiv_comp_w {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} (g : Pos d → E)
    {z : Fiv5In d k} (hg : DifferentiableAt ℝ g z.2.1) (ζ : Fiv5In d k) :
    fderiv ℝ (fun z' : Fiv5In d k => g z'.2.1) z ζ = fderiv ℝ g z.2.1 ζ.2.1 := by
  let L : Fiv5In d k →L[ℝ] Pos d := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
      (ContinuousLinearMap.snd ℝ (Fin (k - 1) → Pos d × Pos d) (Pos d × Pos d))
  have hL : HasFDerivAt (fun z' : Fiv5In d k => z'.2.1) L z := L.hasFDerivAt
  have hc := (hg.hasFDerivAt.comp z hL).fderiv
  have e : (fun z' : Fiv5In d k => g z'.2.1) = g ∘ fun z' : Fiv5In d k => z'.2.1 := rfl
  rw [e, hc]
  rfl

theorem fderiv_chartW_fst_apply (lam : ℝ) {n k : ℕ} (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (pr : ℝ × ℝ × Pos d) {z : Fiv5In d k} (hb : 0 < pr.1) (hw : z.2.1 ≠ 0)
    (hne : ‖z.2.1‖⁻¹ • z.2.1 + capRef d σ ≠ 0) (i : Fin n) (t : ℝ) (a : Fin 2) (ζ : Fiv5In d k) :
    fderiv ℝ (fun z' : Fiv5In d k => (chartW lam σ ρ pr z' i t a).1) z ζ =
      (if i.val = 0 then fderiv ℝ (fun w' : Pos d =>
        (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t a).1) z.2.1 ζ.2.1 else 0) := by
  by_cases hi : i.val = 0
  · have hg : DifferentiableAt ℝ (fun w' : Pos d =>
        (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t a).1) z.2.1 :=
      ((contDiffAt_pi.1 (contDiffAt_chartPsi lam (2 * n) σ (capRef d σ) hb pr.2.1 pr.2.2 hw hne t)) a).fst.differentiableAt
        (by norm_num)
    have he : (fun z' : Fiv5In d k => (chartW lam σ ρ pr z' i t a).1) = fun z' =>
        (fun w' : Pos d =>
          (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t a).1) z'.2.1 := by
      funext z'; simp only [chartW, hi, ↓reduceIte]
    rw [he, fderiv_comp_w _ hg]
    simp only [hi, ↓reduceIte]
  · have he : (fun z' : Fiv5In d k => (chartW lam σ ρ pr z' i t a).1) =
        fun _ => (I1C2.Psi lam (2 * n) (ρ i).2.2 t a).1 := by
      funext z'; simp only [chartW, hi, ↓reduceIte]
    rw [he]
    simp [hi]

theorem fderiv_chartW_snd_apply (lam : ℝ) {n k : ℕ} (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (pr : ℝ × ℝ × Pos d) {z : Fiv5In d k} (hb : 0 < pr.1) (hw : z.2.1 ≠ 0)
    (hne : ‖z.2.1‖⁻¹ • z.2.1 + capRef d σ ≠ 0) (i : Fin n) (t : ℝ) (a : Fin 2) (ζ : Fiv5In d k) :
    fderiv ℝ (fun z' : Fiv5In d k => (chartW lam σ ρ pr z' i t a).2) z ζ =
      (if i.val = 0 then fderiv ℝ (fun w' : Pos d =>
        (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t a).2) z.2.1 ζ.2.1 else 0) := by
  by_cases hi : i.val = 0
  · have hg : DifferentiableAt ℝ (fun w' : Pos d =>
        (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t a).2) z.2.1 :=
      ((contDiffAt_pi.1 (contDiffAt_chartPsi lam (2 * n) σ (capRef d σ) hb pr.2.1 pr.2.2 hw hne t)) a).snd.differentiableAt
        (by norm_num)
    have he : (fun z' : Fiv5In d k => (chartW lam σ ρ pr z' i t a).2) = fun z' =>
        (fun w' : Pos d =>
          (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t a).2) z'.2.1 := by
      funext z'; simp only [chartW, hi, ↓reduceIte]
    rw [he, fderiv_comp_w _ hg]
    simp only [hi, ↓reduceIte]
  · have he : (fun z' : Fiv5In d k => (chartW lam σ ρ pr z' i t a).2) =
        fun _ => (I1C2.Psi lam (2 * n) (ρ i).2.2 t a).2 := by
      funext z'; simp only [chartW, hi, ↓reduceIte]
    rw [he]
    simp [hi]

/-- The component formula of the isolated variation. -/
theorem fderiv_gz_apply (lam : ℝ) {n k : ℕ} (l : Fin n) (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (pr : ℝ × ℝ × Pos d) {z : Fiv5In d k} (hb : 0 < pr.1) (hw : z.2.1 ≠ 0)
    (hne : ‖z.2.1‖⁻¹ • z.2.1 + capRef d σ ≠ 0) (t : ℝ) (ζ : Fiv5In d k) (a : Fin 2) (i : Fin n) :
    fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ
        (finProdFinEquiv (a, i)) =
      ((if h : i.val < k - 1 then (ζ.1 ⟨i.val, h⟩).1 else if i = l then ζ.2.2 else 0) +
          t • (if h : i.val < k - 1 then (ζ.1 ⟨i.val, h⟩).2 else 0) +
          (if i.val = 0 then fderiv ℝ (fun w' : Pos d =>
              (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t a).1) z.2.1 ζ.2.1 else 0),
        (if h : i.val < k - 1 then (ζ.1 ⟨i.val, h⟩).2 else 0) +
          (if i.val = 0 then fderiv ℝ (fun w' : Pos d =>
              (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t a).2) z.2.1 ζ.2.1 else 0)) := by
  have hd := (contDiffAt_gz lam l σ ρ pr hb hw hne t).differentiableAt (by norm_num)
  have h1 := (hasFDerivAt_pi'.1 hd.hasFDerivAt) (finProdFinEquiv (a, i))
  have h2 : fderiv ℝ (fun z' : Fiv5In d k =>
      grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t (finProdFinEquiv (a, i))) z ζ =
      fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ
        (finProdFinEquiv (a, i)) := by
    rw [h1.fderiv]; rfl
  rw [← h2]
  have he : (fun z' : Fiv5In d k =>
      grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t (finProdFinEquiv (a, i))) =
      fun z' => (chartC l ρ z' i + t • chartP ρ z' i + (chartW lam σ ρ pr z' i t a).1,
        chartP ρ z' i + (chartW lam σ ρ pr z' i t a).2) := by
    funext z'; simp [grpConfig]
  rw [he]
  have hC := ((contDiff_chartC (k := k) l ρ i).differentiable (by norm_num)) z
  have hP := ((contDiff_chartP (k := k) ρ i).differentiable (by norm_num)) z
  have hW := contDiffAt_chartW lam σ ρ pr hb hw hne i t
  have hW1 : DifferentiableAt ℝ (fun z' : Fiv5In d k => (chartW lam σ ρ pr z' i t a).1) z :=
    ((contDiffAt_pi.1 hW) a).fst.differentiableAt (by norm_num)
  have hW2 : DifferentiableAt ℝ (fun z' : Fiv5In d k => (chartW lam σ ρ pr z' i t a).2) z :=
    ((contDiffAt_pi.1 hW) a).snd.differentiableAt (by norm_num)
  have hA : HasFDerivAt (fun z' : Fiv5In d k =>
      chartC l ρ z' i + t • chartP ρ z' i + (chartW lam σ ρ pr z' i t a).1)
      (fderiv ℝ (fun z' : Fiv5In d k => chartC l ρ z' i) z + t • fderiv ℝ (fun z' : Fiv5In d k => chartP ρ z' i) z +
        fderiv ℝ (fun z' : Fiv5In d k => (chartW lam σ ρ pr z' i t a).1) z) z :=
    (hC.hasFDerivAt.add (hP.hasFDerivAt.const_smul t)).add hW1.hasFDerivAt
  have hB : HasFDerivAt (fun z' : Fiv5In d k => chartP ρ z' i + (chartW lam σ ρ pr z' i t a).2)
      (fderiv ℝ (fun z' : Fiv5In d k => chartP ρ z' i) z +
        fderiv ℝ (fun z' : Fiv5In d k => (chartW lam σ ρ pr z' i t a).2) z) z :=
    hP.hasFDerivAt.add hW2.hasFDerivAt
  rw [(hA.prodMk hB).fderiv]
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply]
  rw [fderiv_chartC_apply, fderiv_chartP_apply, fderiv_chartW_fst_apply lam σ ρ pr hb hw hne,
    fderiv_chartW_snd_apply lam σ ρ pr hb hw hne]


/-- **L3a** (IsoVarFormulaP, CHART_LOWER_SPLIT 16527d73). -/
theorem isoVarFormula_holds (d : ℕ) :
  ∀ lam : ℝ, ∀ n k : ℕ, ∀ (hn : 0 < n) (l : Fin n) (σ : ℝ) (ρ : Fin n → Pos d × Pos d × PairParam d)
    (pr : ℝ × ℝ × Pos d) (z : Fiv5In d k), 0 < pr.1 → z.2.1 ≠ 0 → ‖z.2.1‖⁻¹ • z.2.1 + capRef d σ ≠ 0 → ∀ t : ℝ,
    DifferentiableAt ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ∧
    (∀ (ζ : Fiv5In d k) (a : Fin 2) (i : Fin n),
      fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ
          (finProdFinEquiv (a, i)) =
        ((if h : i.val < k - 1 then (ζ.1 ⟨i.val, h⟩).1 else if i = l then ζ.2.2 else 0) +
            t • (if h : i.val < k - 1 then (ζ.1 ⟨i.val, h⟩).2 else 0) +
            (if i.val = 0 then fderiv ℝ (fun w' : Pos d =>
                (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t a).1) z.2.1 ζ.2.1 else 0),
          (if h : i.val < k - 1 then (ζ.1 ⟨i.val, h⟩).2 else 0) +
            (if i.val = 0 then fderiv ℝ (fun w' : Pos d =>
                (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t a).2) z.2.1 ζ.2.1 else 0))) ∧
    ∀ ζ : Fiv5In d k,
      (1 / 2 : ℝ) • ((fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ
            (finProdFinEquiv ((0 : Fin 2), (⟨0, hn⟩ : Fin n)))).1 -
          (fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ
            (finProdFinEquiv ((1 : Fin 2), (⟨0, hn⟩ : Fin n)))).1) =
        fderiv ℝ (fun w' : Pos d =>
          (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t 0).1) z.2.1 ζ.2.1 ∧
      (1 / 2 : ℝ) • ((fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ
            (finProdFinEquiv ((0 : Fin 2), (⟨0, hn⟩ : Fin n)))).2 -
          (fderiv ℝ (fun z' : Fiv5In d k => grpConfig (chartC l ρ z') (chartP ρ z') (chartW lam σ ρ pr z') t) z ζ
            (finProdFinEquiv ((1 : Fin 2), (⟨0, hn⟩ : Fin n)))).2) =
        fderiv ℝ (fun w' : Pos d =>
          (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t 0).2) z.2.1 ζ.2.1 := by
  intro lam n k hn l σ ρ pr z hb hw hne t
  refine ⟨(contDiffAt_gz lam l σ ρ pr hb hw hne t).differentiableAt (by norm_num), ?_, ?_⟩
  · intro ζ a i
    exact fderiv_gz_apply lam l σ ρ pr hb hw hne t ζ a i
  · intro ζ
    have e0 := fderiv_gz_apply lam l σ ρ pr hb hw hne t ζ 0 ⟨0, hn⟩
    have e1 := fderiv_gz_apply lam l σ ρ pr hb hw hne t ζ 1 ⟨0, hn⟩
    have hneg1 : (fun w' : Pos d => (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t 1).1) =
        fun w' => -(I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t 0).1 := rfl
    have hneg2 : (fun w' : Pos d => (I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t 1).2) =
        fun w' => -(I1C2.Psi lam (2 * n) (chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 w') t 0).2 := rfl
    refine ⟨?_, ?_⟩
    · rw [e0, e1, hneg1, fderiv_fun_neg]
      simp only [↓reduceIte, neg_apply]
      module
    · rw [e0, e1, hneg2, fderiv_fun_neg]
      simp only [↓reduceIte, neg_apply]
      module

end KineticRiesz.Impl.LaneW
