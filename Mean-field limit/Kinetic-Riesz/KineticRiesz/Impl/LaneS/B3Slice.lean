module

public import KineticRiesz.Impl.LaneS.B3Vol
public import KineticRiesz.Impl.LaneS.B3Good

/-!
# th:failure (iv), Fiv5 node [B3] (Lane S): part (ii), the measurable envelope of `goodSet` and the recombination

Source l.6713-6722 ([B3] (ii)). On the compact parameter set `Q = qParam 0 '' K`:
* `fP`: the central phase `castCfg ∘ pairCentral` on `Q` (a measurable piecewise version; it agrees a.e. with the map
  defining `internalLaw`), and `Gpi`: group data from parameters;
* `ThetaB`: parameters from group data (`ι` the measurable left inverse of B3Inv); `WB`: phases in `fP '' Q`;
* `Bset`: the parameter-side restricted set (the conditions of `fiv5SIn` in parameters);
* `goodSet_subset`: `goodSet ⊆ WB ∩ ThetaB⁻¹ Bset` (measurable); `ThetaB_Gpi`: `ThetaB ∘ Gpi = id` on `Q`;
* `Jinv`, `Comb`: recombination of the chart input and the rests; `Comb_split`: `Comb ∘ split = id` on `Bset`.

Author S; reviewer B.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneS.B3

open MeasureTheory Set Filter Metric Topology KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.LaneD.PairInverse
  KineticRiesz.Impl.LaneD.PairMeas KineticRiesz.Impl.LaneD.Fiv5

variable {d : ℕ}

/-- The central phase map of `internalLaw` (`d ≥ 2`). -/
def cenF (hd : 2 ≤ d) (lam : ℝ) (N : ℕ) (q : Q4 d) : Config d (grpSize d) :=
  castCfg (by simp [grpSize, hd]) (pairCentral 0 lam N q)

/-- Its measurable version (equal to `cenF` on `Q`). -/
def fP (hd : 2 ≤ d) (lam : ℝ) (N : ℕ) (Q : Set (Q4 d)) (q : Q4 d) : Config d (grpSize d) :=
  open Classical in Q.piecewise (cenF hd lam N) (fun _ => 0) q

/-- Group data from parameters. -/
def Gpi (hd : 2 ≤ d) (lam : ℝ) {n : ℕ} (Q : Set (Q4 d)) (a : Fin n → GA d) :
    Fin n → (Pos d × Pos d) × Config d (grpSize d) :=
  fun i => ((a i).1, fP hd lam (grpSize d * n) Q (a i).2)

/-- Parameters from group data. -/
def ThetaB (hd : 2 ≤ d) {n : ℕ} (ι : Config d 2 → Q4 d) (ω : Fin n → (Pos d × Pos d) × Config d (grpSize d)) :
    Fin n → GA d :=
  fun i => ((ω i).1, ι (castCfg (by simp [grpSize, hd]) (ω i).2))

/-- Phases in the image of `Q`. -/
def WB (hd : 2 ≤ d) (lam : ℝ) (n : ℕ) (Q : Set (Q4 d)) :
    Set (Fin n → (Pos d × Pos d) × Config d (grpSize d)) :=
  {ω | ∀ i, (ω i).2 ∈ cenF hd lam (grpSize d * n) '' Q}

/-- The restricted set in parameters. -/
def Bset {n k : ℕ} (hkn : k ≤ n) (hk : 2 ≤ k) (l : Fin n) (σ : ℝ) (Q : Set (Q4 d)) (R δa : ℝ) :
    Set (Fin n → GA d) :=
  {a | (∀ i, (a i).2 ∈ Q) ∧ (∀ i, ‖(a i).1.1‖ ≤ R ∧ ‖(a i).1.2‖ ≤ R) ∧
    (∀ i i', i ≠ i' → 8 * sepB 3 (2 * n) < ‖(a i).1.1 - (a i').1.1‖) ∧
    ‖‖wOf σ (a ⟨0, by omega⟩).2‖⁻¹ • wOf σ (a ⟨0, by omega⟩).2 - capRef d σ‖ ≤ 1 / 2 ∧
    δa < ‖(a ⟨0, by omega⟩).1.1 - (a l).1.1‖ ∧
    δa < |inner ℝ ((a ⟨0, by omega⟩).1.1 - (a l).1.1) (wOf σ (a ⟨0, by omega⟩).2)|}

/-- Chart parts from the chart input. -/
def Jinv (k : ℕ) {n : ℕ} (l : Fin n) (z : Fiv5In d k) (i : Fin n) : GX d :=
  if h : i.val < k - 1 then (z.1 ⟨i.val, h⟩, if i.val = 0 then z.2.1 else 0)
  else if i = l then ((z.2.2, 0), 0) else 0

/-- Recombination. -/
def Comb (k : ℕ) {n : ℕ} (l : Fin n) (σ : ℝ) (e : Pos d) (z : Fiv5In d k) (y : Fin n → GA d) : Fin n → GA d :=
  fun i => phiB k l σ e i (Jinv k l z i) (y i)

/-! ### Measurability -/

theorem continuousOn_cenF (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N) {Kp Ku : Set ℝ}
    (hKp : IsCompact Kp) (hKp0 : Kp ⊆ Ioi 0) (hKu : IsCompact Ku) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (cenF hd lam N) (qParam 0 '' kSet d Kp Ku a b) :=
  (continuous_castCfg' _).comp_continuousOn (continuousOn_pairCentral hlam hN hKp hKp0 hKu ha)

theorem measurable_fP (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N) {Kp Ku : Set ℝ}
    (hKp : IsCompact Kp) (hKp0 : Kp ⊆ Ioi 0) (hKu : IsCompact Ku) {a b : ℝ} (ha : 0 < a) :
    Measurable (fP hd lam N (qParam 0 '' kSet d Kp Ku a b)) := by
  classical
  have h : fP hd lam N (qParam 0 '' kSet d Kp Ku a b) =
      (qParam 0 '' kSet d Kp Ku a b).piecewise (cenF hd lam N) (fun _ => 0) := by
    funext q; unfold fP; congr
  rw [h]
  exact (continuousOn_cenF hd hlam hN hKp hKp0 hKu ha).measurable_piecewise continuousOn_const
    (isCompact_qSet hKp hKu ha).isClosed.measurableSet

theorem fP_of_mem (hd : 2 ≤ d) (lam : ℝ) (N : ℕ) {Q : Set (Q4 d)} {q : Q4 d} (hq : q ∈ Q) :
    fP hd lam N Q q = cenF hd lam N q := by
  classical
  unfold fP; exact Set.piecewise_eq_of_mem _ _ _ hq

theorem measurable_Gpi (hd : 2 ≤ d) {lam : ℝ} {n : ℕ} {Q : Set (Q4 d)}
    (hf : Measurable (fP hd lam (grpSize d * n) Q)) : Measurable (Gpi (n := n) hd lam Q) :=
  measurable_pi_iff.2 fun i => (measurable_pi_apply i).fst.prodMk (hf.comp (measurable_pi_apply i).snd)

theorem measurable_ThetaB (hd : 2 ≤ d) {n : ℕ} {ι : Config d 2 → Q4 d} (hι : Measurable ι) :
    Measurable (ThetaB (n := n) hd ι) :=
  measurable_pi_iff.2 fun i => (measurable_pi_apply i).fst.prodMk
    (hι.comp ((measurable_castCfg _).comp (measurable_pi_apply i).snd))

theorem measurableSet_WB (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) {Kp Ku : Set ℝ}
    (hKp : IsCompact Kp) (hKp0 : Kp ⊆ Ioi 0) (hKu : IsCompact Ku) {a b : ℝ} (ha : 0 < a) :
    MeasurableSet (WB hd lam n (qParam 0 '' kSet d Kp Ku a b)) := by
  have hN : 1 ≤ grpSize d * n := by
    have : grpSize d = 2 := by simp [grpSize, hd]
    rw [this]; omega
  have hc : MeasurableSet (cenF hd lam (grpSize d * n) '' (qParam 0 '' kSet d Kp Ku a b)) :=
    ((isCompact_qSet hKp hKu ha).image_of_continuousOn
      (continuousOn_cenF hd hlam hN hKp hKp0 hKu ha)).isClosed.measurableSet
  have : WB hd lam n (qParam 0 '' kSet d Kp Ku a b) =
      ⋂ i : Fin n, (fun ω : Fin n → (Pos d × Pos d) × Config d (grpSize d) => (ω i).2) ⁻¹'
        (cenF hd lam (grpSize d * n) '' (qParam 0 '' kSet d Kp Ku a b)) := by
    ext ω; simp [WB]
  rw [this]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i).snd hc

theorem measurable_qOf {α : Type*} [MeasurableSpace α] (e : Pos d) (σ : ℝ) {f g : α → Pos d}
    {h : α → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun a => qOf e σ (f a) (g a) (h a)) := by
  have hH : Measurable (fun a => hhFrame e (‖f a‖⁻¹ • f a) (g a)) := by
    unfold hhFrame; fun_prop
  have hn : Measurable (fun a => ‖f a‖⁻¹ • f a) := by fun_prop
  by_cases hσ : σ = 1
  · simp only [qOf, hσ, ↓reduceIte]
    exact hf.norm.prodMk (hH.prodMk (hn.prodMk hh))
  · simp only [qOf, hσ, ↓reduceIte]
    exact hf.norm.prodMk (hn.prodMk (hH.prodMk hh))

theorem measurableSet_Bset {n k : ℕ} (hkn : k ≤ n) (hk : 2 ≤ k) (l : Fin n) (σ : ℝ) {Q : Set (Q4 d)}
    (hQ : MeasurableSet Q) (R δa : ℝ) : MeasurableSet (Bset hkn hk l σ Q R δa) := by
  have hw := measurable_wOf (d := d) σ
  have h1 : MeasurableSet {a : Fin n → GA d | ∀ i, (a i).2 ∈ Q} := by
    have : {a : Fin n → GA d | ∀ i, (a i).2 ∈ Q} = ⋂ i, (fun a : Fin n → GA d => (a i).2) ⁻¹' Q := by
      ext a; simp
    rw [this]; exact MeasurableSet.iInter fun i => (measurable_pi_apply i).snd hQ
  have h2 : MeasurableSet {a : Fin n → GA d | ∀ i, ‖(a i).1.1‖ ≤ R ∧ ‖(a i).1.2‖ ≤ R} := by
    have : {a : Fin n → GA d | ∀ i, ‖(a i).1.1‖ ≤ R ∧ ‖(a i).1.2‖ ≤ R} =
        ⋂ i, ({a : Fin n → GA d | ‖(a i).1.1‖ ≤ R} ∩ {a | ‖(a i).1.2‖ ≤ R}) := by
      ext a; simp
    rw [this]
    exact MeasurableSet.iInter fun i => (measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const)
  have h3 : MeasurableSet {a : Fin n → GA d |
      ∀ i i', i ≠ i' → 8 * sepB 3 (2 * n) < ‖(a i).1.1 - (a i').1.1‖} := by
    have : {a : Fin n → GA d | ∀ i i', i ≠ i' → 8 * sepB 3 (2 * n) < ‖(a i).1.1 - (a i').1.1‖} =
        ⋂ i, ⋂ i', ({a : Fin n → GA d | i ≠ i' → 8 * sepB 3 (2 * n) < ‖(a i).1.1 - (a i').1.1‖}) := by
      ext a; simp
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun i' => ?_
    by_cases h : i = i'
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, true_implies]
      exact measurableSet_lt measurable_const (by fun_prop)
  have hw0 : Measurable (fun a : Fin n → GA d => wOf σ (a ⟨0, by omega⟩).2) :=
    hw.comp (measurable_pi_apply _).snd
  have h4 : MeasurableSet {a : Fin n → GA d |
      ‖‖wOf σ (a ⟨0, by omega⟩).2‖⁻¹ • wOf σ (a ⟨0, by omega⟩).2 - capRef d σ‖ ≤ 1 / 2} :=
    measurableSet_le (by fun_prop) measurable_const
  have h5 : MeasurableSet {a : Fin n → GA d | δa < ‖(a ⟨0, by omega⟩).1.1 - (a l).1.1‖} :=
    measurableSet_lt measurable_const (by fun_prop)
  have h6 : MeasurableSet {a : Fin n → GA d |
      δa < |inner ℝ ((a ⟨0, by omega⟩).1.1 - (a l).1.1) (wOf σ (a ⟨0, by omega⟩).2)|} :=
    measurableSet_lt measurable_const (by fun_prop)
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

theorem measurable_Jinv (k : ℕ) {n : ℕ} (l : Fin n) (i : Fin n) :
    Measurable (fun z : Fiv5In d k => Jinv k l z i) := by
  unfold Jinv
  split_ifs <;> fun_prop

theorem measurable_phiB (k : ℕ) {n : ℕ} (l : Fin n) (σ : ℝ) (e : Pos d) (i : Fin n) :
    Measurable (fun p : GX d × GA d => phiB k l σ e i p.1 p.2) := by
  have h0 : Measurable (fun p : GX d × GA d => (p.1.1, qOf e σ p.1.2 p.2.2.2.1 p.2.2.2.2.2)) :=
    measurable_fst.fst.prodMk (measurable_qOf e σ measurable_fst.snd measurable_snd.snd.snd.fst
      measurable_snd.snd.snd.snd.snd)
  by_cases h0' : i.val = 0
  · simp only [phiB, h0', ↓reduceIte]; exact h0
  · by_cases h1 : i.val < k - 1
    · simp only [phiB, h0', h1, ↓reduceIte]
      exact measurable_fst.fst.prodMk measurable_snd.snd
    · by_cases h2 : i = l
      · subst h2
        simp only [phiB, h0', h1, ↓reduceIte]
        exact (measurable_fst.fst.fst.prodMk measurable_snd.fst.snd).prodMk measurable_snd.snd
      · simp only [phiB, h0', h1, h2, ↓reduceIte]
        exact measurable_snd

theorem measurable_Comb (k : ℕ) {n : ℕ} (l : Fin n) (σ : ℝ) (e : Pos d) :
    Measurable (fun p : Fiv5In d k × (Fin n → GA d) => Comb k l σ e p.1 p.2) := by
  refine measurable_pi_iff.2 fun i => ?_
  have hJ : Measurable (fun p : Fiv5In d k × (Fin n → GA d) => Jinv k l p.1 i) :=
    (measurable_Jinv (d := d) k l i).comp measurable_fst
  have hy : Measurable (fun p : Fiv5In d k × (Fin n → GA d) => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact (measurable_phiB k l σ e i).comp (hJ.prodMk hy)

/-! ### `goodSet` inside the envelope -/

theorem cast_cenF (hd : 2 ≤ d) (lam : ℝ) (N : ℕ) (q : Q4 d) :
    castCfg (by simp [grpSize, hd] : grpSize d = 2) (cenF hd lam N q) = pairCentral 0 lam N q := by
  funext i; simp [cenF, castCfg]

theorem goodSet_subset (hd : 2 ≤ d) {lam : ℝ} {n k : ℕ} (hkn : k ≤ n) (hk : 2 ≤ k) (l : Fin n)
    (hl : k - 1 ≤ l.val) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {Kp Ku : Set ℝ} (hKp0 : Kp ⊆ Ioi 0) {a b : ℝ}
    {ι : Config d 2 → Q4 d}
    (hι : ∀ q ∈ qParam 0 '' kSet d Kp Ku a b, ι (pairCentral 0 lam (grpSize d * n) q) = q) (R δa : ℝ) :
    goodSet lam hd hk l σ (kSet d Kp Ku a b) R δa ⊆
      WB hd lam n (qParam 0 '' kSet d Kp Ku a b) ∩
        ThetaB hd ι ⁻¹' Bset hkn hk l σ (qParam 0 '' kSet d Kp Ku a b) R δa := by
  rintro ω ⟨ρ, pr, z, hz, rfl⟩
  obtain ⟨hbd, hsep, hρK, hc1, hce, hcap, hKK, hδ1, hδ2⟩ := hz
  set K := kSet d Kp Ku a b
  set κf : Fin n → PairParam d := fun i =>
    if i.val = 0 then chartK σ (capRef d σ) pr.1 pr.2.1 pr.2.2 z.2.1 else (ρ i).2.2 with hκf
  have hκK : ∀ i, κf i ∈ K := by
    intro i; simp only [hκf]; split_ifs with h
    · exact hKK
    · exact hρK i h
  have hph : ∀ i, (chartOmega lam hd l σ ρ pr z i).2 = cenF hd lam (grpSize d * n) (qParam 0 (κf i)) :=
    fun i => rfl
  have hTh : ∀ i, ThetaB hd ι (chartOmega lam hd l σ ρ pr z) i =
      ((chartC l ρ z i, chartP ρ z i), qParam 0 (κf i)) := by
    intro i
    simp only [ThetaB]
    rw [hph i, cast_cenF, hι _ ⟨κf i, hκK i, rfl⟩]
    rfl
  set i0 : Fin n := ⟨0, by omega⟩
  have he := norm_capRef' hd σ
  have hw0 : z.2.1 ≠ 0 := by
    intro h0
    have := hKp0 (mem_kSet.1 hKK).1
    simp only [chartK, h0, norm_zero, mem_Ioi, lt_irrefl] at this
  have hne := add_ne_zero_of_cap he hcap
  have hq0 : qParam 0 (κf i0) = qOf (capRef d σ) σ z.2.1 (Fcap (capRef d σ) pr.1 pr.2.2) pr.2.1 := by
    simp only [hκf, i0, ↓reduceIte]
    exact qParam_chartK hσ he _ _ _ hw0 hne
  have hwq : wOf σ (qParam 0 (κf i0)) = z.2.1 := by rw [hq0]; exact wOf_qOf _ σ hw0 _ _
  have hC0 : chartC l ρ z i0 = (z.1 ⟨0, by omega⟩).1 := by
    simp only [chartC, i0, show (0 : ℕ) < k - 1 by omega, ↓reduceDIte]
  have hCl : chartC l ρ z l = z.2.2 := by
    simp only [chartC, show ¬ l.val < k - 1 by omega, ↓reduceDIte, ↓reduceIte]
  refine ⟨fun i => ⟨qParam 0 (κf i), ⟨κf i, hκK i, rfl⟩, rfl⟩, ?_⟩
  simp only [mem_preimage, Bset, mem_setOf_eq]
  simp only [hTh]
  refine ⟨fun i => ⟨κf i, hκK i, rfl⟩, hbd, hsep, ?_, ?_, ?_⟩
  · rw [hwq]; exact hcap
  · rw [hC0, hCl]; exact hδ1
  · rw [hC0, hCl, hwq]; exact hδ2

theorem ThetaB_Gpi (hd : 2 ≤ d) {lam : ℝ} {n : ℕ} {Q : Set (Q4 d)} {ι : Config d 2 → Q4 d}
    (hι : ∀ q ∈ Q, ι (pairCentral 0 lam (grpSize d * n) q) = q) {a : Fin n → GA d} (ha : ∀ i, (a i).2 ∈ Q) :
    ThetaB hd ι (Gpi hd lam Q a) = a := by
  funext i
  simp only [ThetaB, Gpi]
  rw [fP_of_mem hd lam _ (ha i), cast_cenF, hι _ (ha i)]

/-! ### Recombination -/

theorem Comb_split {n k : ℕ} (hkn : k ≤ n) (hk : 2 ≤ k) (l : Fin n) (hl : k - 1 ≤ l.val) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (e : Pos d) {Kp Ku : Set ℝ} (hKp0 : Kp ⊆ Ioi 0) {a b : ℝ} {R δa : ℝ}
    {A : Fin n → GA d} (hA : A ∈ Bset hkn hk l σ (qParam 0 '' kSet d Kp Ku a b) R δa) :
    Comb k l σ e (Jp hkn hk l (fun i => (psiB k l σ e i (A i)).1)) (fun i => (psiB k l σ e i (A i)).2) = A := by
  funext i
  have hpre : i.val = 0 → 0 < (A i).2.1 ∧ ‖nSig σ (A i).2‖ = 1 := by
    intro _
    obtain ⟨κ, hκ, hκq⟩ := hA.1 i
    obtain ⟨hp, -, hA', hB', -, hAB'⟩ := mem_kSet.1 hκ
    rw [← hκq]
    exact ⟨hKp0 hp, norm_nSig_qParam hσ hA' hB' hAB'⟩
  rw [← phiB_psiB k l e i (A i) hpre]
  simp only [Comb]
  unfold phiB
  by_cases h0 : i.val = 0
  · obtain ⟨iv, hiv⟩ := i
    simp only at h0
    subst h0
    simp only [Jinv, Jp, show (0 : ℕ) < k - 1 by omega, ↓reduceDIte, ↓reduceIte]
  · by_cases h1 : i.val < k - 1
    · simp only [h0, h1, Jinv, Jp, ↓reduceDIte, ↓reduceIte]
    · by_cases h2 : i = l
      · subst h2
        simp only [h0, h1, Jinv, Jp, ↓reduceDIte, ↓reduceIte]
      · simp only [h0, h1, h2, ↓reduceIte]

end KineticRiesz.Impl.LaneS.B3
