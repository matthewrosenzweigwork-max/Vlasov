module

public import KineticRiesz.Impl.LaneS.B3Frame
public import KineticRiesz.Impl.LaneS.B3MeasPi

/-!
# th:failure (iv), Fiv5 node [B3] (Lane S): per-group splits of the group law (block rearrangement, part 1)

Source l.6713-6722 ([B3] (ii): the unconditioned group law, restricted to the chart image, has a bounded density in
the chart coordinates). Group data in parameters: `a = ((C, P), q) : GA d`, `q = (p, n₋, n₊, u₀)`.
Each group `i` is split by `psiB i` into a chart part `x : GX d = (Pos d × Pos d) × Pos d` and a rest `y : GA d`:

* `i = 0`: `x = ((C, P), w)`, `y = (n'', u₀)` (`w = wOf σ q`, `n'' = nPP e σ q`, B3Frame);
* `0 < i < k - 1`: `x = ((C, P), 0)`, `y = q`;
* `i = l`: `x = ((C, 0), 0)`, `y = (P, q)`;
* otherwise: `x = 0`, `y = a`.

`phiB` recombines (`phiB_psiB`), and each split law is bounded by a product (`psiB_map_le`), given bounded densities
of the centre / boost laws and the bound of B3SphereLaw for `(w, n'', u₀)`.

Author S; reviewer B.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneS.B3

open MeasureTheory Set KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Pair parameters `(p, n₋, n₊, u₀)`. -/
abbrev Q4 (d : ℕ) := ℝ × Pos d × Pos d × ℝ

/-- Group data in parameters `((C, P), q)`. -/
abbrev GA (d : ℕ) := (Pos d × Pos d) × Q4 d

/-- Chart part of one group. -/
abbrev GX (d : ℕ) := (Pos d × Pos d) × Pos d

/-- Embedding of `(n'', u₀)` into `GA d`. -/
def emb0 (y : Pos d × ℝ) : GA d := ((0, 0), (0, y.1, 0, y.2))

/-- Embedding of `(P, q)` into `GA d`. -/
def embL (y : Pos d × Q4 d) : GA d := ((0, y.1), y.2)

/-- The split of group `i`. -/
def psiB (k : ℕ) {n : ℕ} (l : Fin n) (σ : ℝ) (e : Pos d) (i : Fin n) (a : GA d) : GX d × GA d :=
  if i.val = 0 then ((a.1, wOf σ a.2), emb0 (nPP e σ a.2, a.2.2.2.2))
  else if i.val < k - 1 then ((a.1, 0), ((0, 0), a.2))
  else if i = l then (((a.1.1, 0), 0), embL (a.1.2, a.2))
  else (0, a)

/-- The recombination of group `i`. -/
def phiB (k : ℕ) {n : ℕ} (l : Fin n) (σ : ℝ) (e : Pos d) (i : Fin n) (x : GX d) (y : GA d) : GA d :=
  if i.val = 0 then (x.1, qOf e σ x.2 y.2.2.1 y.2.2.2.2)
  else if i.val < k - 1 then (x.1, y.2)
  else if i = l then ((x.1.1, y.1.2), y.2)
  else y

/-- Chart-part reference measures. -/
def lamB (k : ℕ) {n : ℕ} (l : Fin n) (i : Fin n) : Measure (GX d) :=
  if i.val = 0 then volume
  else if i.val < k - 1 then (volume : Measure (Pos d × Pos d)).prod (Measure.dirac 0)
  else if i = l then ((volume : Measure (Pos d)).prod (Measure.dirac 0)).prod (Measure.dirac 0)
  else Measure.dirac 0

/-- Rest reference measures. -/
def nuB (k : ℕ) {n : ℕ} (l : Fin n) (cC cP : Measure (Pos d)) (pPL : Measure (Q4 d))
    (ν0 : Measure (Pos d × ℝ)) (i : Fin n) : Measure (GA d) :=
  if i.val = 0 then ν0.map emb0
  else if i.val < k - 1 then (Measure.dirac ((0 : Pos d), (0 : Pos d))).prod pPL
  else if i = l then (cP.prod pPL).map embL
  else (cC.prod cP).prod pPL

/-- Split constants (`1` on the generic groups). -/
def cB (k : ℕ) {n : ℕ} (l : Fin n) (c : ℝ≥0) (i : Fin n) : ℝ≥0 :=
  if i.val < k - 1 ∨ i = l then c else 1

theorem measurable_emb0 : Measurable (emb0 (d := d)) := by unfold emb0; fun_prop

theorem measurable_embL : Measurable (embL (d := d)) := by unfold embL; fun_prop

theorem measurable_wOf (σ : ℝ) : Measurable (wOf (d := d) σ) := by
  unfold wOf nSig; split_ifs <;> fun_prop

theorem measurable_nPP (e : Pos d) (σ : ℝ) : Measurable (nPP (d := d) e σ) := by
  have h : nPP (d := d) e σ = fun q => hhFrame e (‖wOf σ q‖⁻¹ • wOf σ q) (nOth σ q) := rfl
  have hw := measurable_wOf (d := d) σ
  have ho : Measurable (nOth (d := d) σ) := by unfold nOth; split_ifs <;> fun_prop
  rw [h]; unfold hhFrame; fun_prop

theorem measurable_psiB (k : ℕ) {n : ℕ} (l : Fin n) (σ : ℝ) (e : Pos d) (i : Fin n) :
    Measurable (psiB k l σ e i) := by
  have hw := measurable_wOf (d := d) σ
  have hn := measurable_nPP (d := d) e σ
  have h0 := measurable_emb0 (d := d)
  have hL := measurable_embL (d := d)
  unfold psiB
  split_ifs
  · exact (measurable_fst.prodMk (hw.comp measurable_snd)).prodMk
      (h0.comp ((hn.comp measurable_snd).prodMk (measurable_snd.snd.snd.snd)))
  · fun_prop
  · exact ((measurable_fst.fst.prodMk measurable_const).prodMk measurable_const).prodMk
      (hL.comp (measurable_fst.snd.prodMk measurable_snd))
  · fun_prop

theorem phiB_psiB (k : ℕ) {n : ℕ} (l : Fin n) {σ : ℝ} (e : Pos d) (i : Fin n) (a : GA d)
    (ha : i.val = 0 → 0 < a.2.1 ∧ ‖nSig σ a.2‖ = 1) :
    phiB k l σ e i (psiB k l σ e i a).1 (psiB k l σ e i a).2 = a := by
  unfold phiB psiB
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte]
    obtain ⟨hp, hn⟩ := ha h0
    simp only [emb0]
    rw [qOf_wOf e σ hp hn]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : i.val < k - 1
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i = l
      · simp only [h2, ↓reduceIte, embL]
      · simp only [h2, ↓reduceIte]

instance sigmaFinite_lamB (k : ℕ) {n : ℕ} (l : Fin n) (i : Fin n) : SigmaFinite (lamB (d := d) k l i) := by
  unfold lamB; split_ifs <;> infer_instance

instance sigmaFinite_nuB (k : ℕ) {n : ℕ} (l : Fin n) (cC cP : Measure (Pos d)) (pPL : Measure (Q4 d))
    (ν0 : Measure (Pos d × ℝ)) [IsFiniteMeasure cC] [IsFiniteMeasure cP] [IsFiniteMeasure pPL]
    [IsFiniteMeasure ν0] (i : Fin n) : SigmaFinite (nuB k l cC cP pPL ν0 i) := by
  unfold nuB; split_ifs <;> infer_instance

/-! ### The four split bounds -/

section Bounds

variable (cC cP : Measure (Pos d)) (pPL : Measure (Q4 d)) (ν0 : Measure (Pos d × ℝ))
  [IsFiniteMeasure cC] [IsFiniteMeasure cP] [IsFiniteMeasure pPL] [IsFiniteMeasure ν0]

omit [IsFiniteMeasure cC] [IsFiniteMeasure cP] [IsFiniteMeasure pPL] [IsFiniteMeasure ν0] in
theorem cp_le {c1 c2 : ℝ≥0} (hC : cC ≤ c1 • volume) (hP : cP ≤ c2 • volume) :
    cC.prod cP ≤ (c1 * c2) • (volume : Measure (Pos d × Pos d)) := by
  calc cC.prod cP ≤ (c1 • (volume : Measure (Pos d))).prod (c2 • (volume : Measure (Pos d))) :=
        Measure.prod_mono hC hP
    _ = (c1 * c2) • (volume : Measure (Pos d × Pos d)) := by
        rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]; rfl

omit [IsFiniteMeasure cC] [IsFiniteMeasure cP] in
theorem split0_le {σ : ℝ} (e : Pos d) {c1 c2 C0 : ℝ≥0} (hC : cC ≤ c1 • volume) (hP : cP ≤ c2 • volume)
    (h0 : pPL.map (fun q => (wOf σ q, (nPP e σ q, q.2.2.2))) ≤ C0 • (volume : Measure (Pos d)).prod ν0) :
    ((cC.prod cP).prod pPL).map (fun a => ((a.1, wOf σ a.2), emb0 (nPP e σ a.2, a.2.2.2.2))) ≤
      (c1 * c2 * C0) • (volume : Measure (GX d)).prod (ν0.map emb0) := by
  set h := fun q : Q4 d => (wOf σ q, (nPP e σ q, q.2.2.2)) with hh
  have hm : Measurable h :=
    (measurable_wOf σ).prodMk ((measurable_nPP e σ).prodMk measurable_snd.snd.snd)
  set R : (Pos d × Pos d) × (Pos d × (Pos d × ℝ)) → GX d × GA d :=
    fun x => ((x.1, x.2.1), emb0 x.2.2) with hR
  have hRm : Measurable R :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk (measurable_emb0.comp measurable_snd.snd)
  have hcomp : (fun a : GA d => ((a.1, wOf σ a.2), emb0 (nPP e σ a.2, a.2.2.2.2))) =
      R ∘ Prod.map id h := by funext a; rfl
  have mA := MeasurePreserving.symm _ (measurePreserving_prodAssoc
    (volume : Measure (Pos d × Pos d)) (volume : Measure (Pos d)) ν0)
  have hR2 : R = Prod.map id emb0 ∘ MeasurableEquiv.prodAssoc.symm := by funext x; rfl
  rw [hcomp, ← Measure.map_map hRm (measurable_id.prodMap hm),
    ← Measure.map_prod_map _ _ measurable_id hm, Measure.map_id]
  calc ((cC.prod cP).prod (pPL.map h)).map R
      ≤ (((c1 * c2) • (volume : Measure (Pos d × Pos d))).prod
          (C0 • (volume : Measure (Pos d)).prod ν0)).map R :=
        Measure.map_mono (Measure.prod_mono (cp_le cC cP hC hP) h0) hRm
    _ = (c1 * c2 * C0) • (volume : Measure (GX d)).prod (ν0.map emb0) := by
        rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.map_smul, Measure.map_smul,
          smul_smul, hR2, ← Measure.map_map (measurable_id.prodMap measurable_emb0)
            (MeasurableEquiv.measurable _), mA.map_eq,
          ← Measure.map_prod_map _ _ measurable_id measurable_emb0, Measure.map_id]
        · rfl
        all_goals exact hRm.aemeasurable

theorem split1_le {c1 c2 : ℝ≥0} (hC : cC ≤ c1 • volume) (hP : cP ≤ c2 • volume) :
    ((cC.prod cP).prod pPL).map (fun a : GA d => ((a.1, (0 : Pos d)), (((0 : Pos d), (0 : Pos d)), a.2))) ≤
      (c1 * c2) • ((volume : Measure (Pos d × Pos d)).prod (Measure.dirac 0)).prod
        ((Measure.dirac ((0 : Pos d), (0 : Pos d))).prod pPL) := by
  have hcomp : (fun a : GA d => ((a.1, (0 : Pos d)), (((0 : Pos d), (0 : Pos d)), a.2))) =
      Prod.map (fun x : Pos d × Pos d => (x, (0 : Pos d))) (Prod.mk ((0 : Pos d), (0 : Pos d))) := by
    funext a; rfl
  rw [hcomp, ← Measure.map_prod_map _ _ measurable_prodMk_right measurable_prodMk_left,
    ← Measure.prod_dirac, ← Measure.dirac_prod]
  calc ((cC.prod cP).prod (Measure.dirac (0 : Pos d))).prod
        ((Measure.dirac ((0 : Pos d), (0 : Pos d))).prod pPL)
      ≤ (((c1 * c2) • (volume : Measure (Pos d × Pos d))).prod (Measure.dirac (0 : Pos d))).prod
        ((Measure.dirac ((0 : Pos d), (0 : Pos d))).prod pPL) :=
        Measure.prod_mono (Measure.prod_mono (cp_le cC cP hC hP) le_rfl) le_rfl
    _ = _ := by rw [Measure.prod_smul_left, Measure.prod_smul_left]

theorem splitL_le {c1 : ℝ≥0} (hC : cC ≤ c1 • volume) :
    ((cC.prod cP).prod pPL).map (fun a : GA d => (((a.1.1, (0 : Pos d)), (0 : Pos d)), embL (a.1.2, a.2))) ≤
      c1 • (((volume : Measure (Pos d)).prod (Measure.dirac 0)).prod (Measure.dirac 0)).prod
        ((cP.prod pPL).map embL) := by
  have mA := measurePreserving_prodAssoc cC cP pPL
  set f := fun c : Pos d => ((c, (0 : Pos d)), (0 : Pos d)) with hf
  have hfm : Measurable f := by rw [hf]; fun_prop
  have hcomp : (fun a : GA d => (((a.1.1, (0 : Pos d)), (0 : Pos d)), embL (a.1.2, a.2))) =
      Prod.map f embL ∘ MeasurableEquiv.prodAssoc := by funext a; rfl
  have hf' : cC.map f = (cC.prod (Measure.dirac (0 : Pos d))).prod (Measure.dirac (0 : Pos d)) := by
    rw [Measure.prod_dirac, Measure.prod_dirac, Measure.map_map measurable_prodMk_right
      measurable_prodMk_right]
    rfl
  rw [hcomp, ← Measure.map_map (hfm.prodMap measurable_embL) (MeasurableEquiv.measurable _),
    mA.map_eq, ← Measure.map_prod_map _ _ hfm measurable_embL, hf']
  calc ((cC.prod (Measure.dirac (0 : Pos d))).prod (Measure.dirac (0 : Pos d))).prod
        ((cP.prod pPL).map embL)
      ≤ (((c1 • (volume : Measure (Pos d))).prod (Measure.dirac (0 : Pos d))).prod
          (Measure.dirac (0 : Pos d))).prod ((cP.prod pPL).map embL) :=
        Measure.prod_mono (Measure.prod_mono (Measure.prod_mono hC le_rfl) le_rfl) le_rfl
    _ = _ := by rw [Measure.prod_smul_left, Measure.prod_smul_left, Measure.prod_smul_left]

theorem splitG_eq :
    ((cC.prod cP).prod pPL).map (fun a : GA d => ((0 : GX d), a)) =
      (Measure.dirac (0 : GX d)).prod ((cC.prod cP).prod pPL) := by
  rw [Measure.dirac_prod]

/-- **Per-group split bound.** -/
theorem psiB_map_le (k : ℕ) (hk : 2 ≤ k) {n : ℕ} (l : Fin n) (hl : k - 1 ≤ l.val) {σ : ℝ} (e : Pos d)
    {c1 c2 C0 c : ℝ≥0} (hC : cC ≤ c1 • volume) (hP : cP ≤ c2 • volume)
    (h0 : pPL.map (fun q => (wOf σ q, (nPP e σ q, q.2.2.2))) ≤ C0 • (volume : Measure (Pos d)).prod ν0)
    (hc0 : c1 * c2 * C0 ≤ c) (hc1 : c1 * c2 ≤ c) (hcl : c1 ≤ c) (i : Fin n) :
    ((cC.prod cP).prod pPL).map (psiB k l σ e i) ≤
      cB k l c i • (lamB k l i).prod (nuB k l cC cP pPL ν0 i) := by
  have mono : ∀ {c' : ℝ≥0} {m : Measure (GX d × GA d)}, c' ≤ c → c' • m ≤ c • m := fun h =>
    Measure.le_iff'.2 fun s => by
      rw [Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul,
        smul_eq_mul]
      gcongr
  by_cases h0' : i.val = 0
  · have h1 : i.val < k - 1 := by omega
    have hc : cB k l c i = c := by simp only [cB, h1, true_or, ↓reduceIte]
    rw [hc]
    unfold psiB lamB nuB
    simp only [h0', ↓reduceIte]
    exact (split0_le cC cP pPL ν0 e hC hP h0).trans (mono hc0)
  · by_cases h1 : i.val < k - 1
    · have hc : cB k l c i = c := by simp only [cB, h1, true_or, ↓reduceIte]
      rw [hc]
      unfold psiB lamB nuB
      simp only [h0', h1, ↓reduceIte]
      exact (split1_le cC cP pPL hC hP).trans (mono hc1)
    · by_cases h2 : i = l
      · have hc : cB k l c i = c := by simp only [cB, h2, or_true, ↓reduceIte]
        rw [hc]
        subst h2
        unfold psiB lamB nuB
        simp only [h0', h1, ↓reduceIte]
        exact (splitL_le cC cP pPL hC).trans (mono hcl)
      · have hc : cB k l c i = 1 := by simp only [cB, h1, h2, or_self, ↓reduceIte]
        rw [hc, one_smul]
        unfold psiB lamB nuB
        simp only [h0', h1, h2, ↓reduceIte]
        exact (splitG_eq cC cP pPL).le

end Bounds

end KineticRiesz.Impl.LaneS.B3
