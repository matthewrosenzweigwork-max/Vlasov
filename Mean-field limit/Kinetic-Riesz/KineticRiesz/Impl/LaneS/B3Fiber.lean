module

public import KineticRiesz.Impl.LaneS.B3Slice

/-!
# th:failure (iv), Fiv5 node [B3] (Lane S): part (ii), the fibres of the recombination lie in the restricted chart

Source l.6713-6722. For fixed rests `y`, every chart input `z` whose recombination `Comb z y` lies in
`Gpi⁻¹ T ∩ Bset` belongs to `fiv5SIn (rhoY y) (prY y)` and has `chartOmega (rhoY y) (prY y) z ∈ T` (`fiber_sub`),
where `rhoY y` and `prY y` depend on `y` only: the pair parameters of the other groups are selected from
`qParam 0 '' K` (`kSel`), and `(b, c)` with `Fcap e b c = n''` from the cap (`bcSel`); `exists_chartK` (B3Good)
shows such `(b, c)` exist.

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

/-- A parameter in `K` with the given `qParam` (if any). -/
def kSel (K : Set (PairParam d)) (q : Q4 d) : PairParam d :=
  open Classical in if h : ∃ κ ∈ K, qParam 0 κ = q then h.choose else 0

/-- Frame data `(b, c)` with `Fcap e b c = m` (if any). -/
def bcSel (e : Pos d) (a b : ℝ) (m : Pos d) : ℝ × Pos d :=
  open Classical in
  if h : ∃ bc : ℝ × Pos d, bc.1 ∈ Icc a b ∧ ‖bc.2‖ = 1 ∧ inner ℝ bc.2 e = (0 : ℝ) ∧ Fcap e bc.1 bc.2 = m
  then h.choose else 0

/-- Remaining parameters of the other groups, from the rests. -/
def rhoY {n : ℕ} (K : Set (PairParam d)) (y : Fin n → GA d) : Fin n → Pos d × Pos d × PairParam d :=
  fun i => ((y i).1.1, (y i).1.2, kSel K (y i).2)

/-- Remaining parameters `(b, u₀, c)` of group `0`, from the rests. -/
def prY {n : ℕ} (hn : 0 < n) (e : Pos d) (a b : ℝ) (y : Fin n → GA d) : ℝ × ℝ × Pos d :=
  ((bcSel e a b (y ⟨0, hn⟩).2.2.1).1, (y ⟨0, hn⟩).2.2.2.2, (bcSel e a b (y ⟨0, hn⟩).2.2.1).2)

theorem kSel_spec {K : Set (PairParam d)} {q : Q4 d} (h : q ∈ qParam 0 '' K) :
    kSel K q ∈ K ∧ qParam 0 (kSel K q) = q := by
  have h' : ∃ κ ∈ K, qParam 0 κ = q := h
  unfold kSel; rw [dif_pos h']; exact h'.choose_spec

theorem bcSel_spec {e : Pos d} {a b : ℝ} {m : Pos d}
    (h : ∃ bc : ℝ × Pos d, bc.1 ∈ Icc a b ∧ ‖bc.2‖ = 1 ∧ inner ℝ bc.2 e = (0 : ℝ) ∧ Fcap e bc.1 bc.2 = m) :
    (bcSel e a b m).1 ∈ Icc a b ∧ ‖(bcSel e a b m).2‖ = 1 ∧ inner ℝ (bcSel e a b m).2 e = (0 : ℝ) ∧
      Fcap e (bcSel e a b m).1 (bcSel e a b m).2 = m := by
  unfold bcSel; rw [dif_pos h]; exact h.choose_spec

theorem nSig_qOf (e : Pos d) (σ : ℝ) (w m : Pos d) (u : ℝ) : nSig σ (qOf e σ w m u) = ‖w‖⁻¹ • w := by
  unfold nSig qOf
  by_cases h : σ = 1 <;> simp [h]

theorem fiber_sub (hd : 2 ≤ d) {lam : ℝ} {n k : ℕ} (hkn : k ≤ n) (hk : 2 ≤ k) (l : Fin n)
    (hl : k - 1 ≤ l.val) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {Kp Ku : Set ℝ} (hKp0 : Kp ⊆ Ioi 0) {a b : ℝ}
    {R δa : ℝ} (T : Set (Fin n → (Pos d × Pos d) × Config d (grpSize d))) (z : Fiv5In d k)
    (y : Fin n → GA d)
    (hA : Comb k l σ (capRef d σ) z y ∈
      Gpi hd lam (qParam 0 '' kSet d Kp Ku a b) ⁻¹' T ∩
        Bset hkn hk l σ (qParam 0 '' kSet d Kp Ku a b) R δa) :
    z ∈ fiv5SIn hk l σ (rhoY (kSet d Kp Ku a b) y) (prY (by omega) (capRef d σ) a b y)
        (kSet d Kp Ku a b) R δa ∧
      chartOmega lam hd l σ (rhoY (kSet d Kp Ku a b) y) (prY (by omega) (capRef d σ) a b y) z ∈ T := by
  set K := kSet d Kp Ku a b with hKdef
  set e := capRef d σ with hedef
  have he : ‖e‖ = 1 := norm_capRef' hd σ
  set A := Comb k l σ e z y with hAdef
  obtain ⟨hT, hQ, hbd, hsep, hcap, hδ1, hδ2⟩ := hA
  have hk1 : (0 : ℕ) < k - 1 := by omega
  -- the components of `A`
  have hA0 : A ⟨0, by omega⟩ = (z.1 ⟨0, hk1⟩, qOf e σ z.2.1 (y ⟨0, by omega⟩).2.2.1 (y ⟨0, by omega⟩).2.2.2.2) := by
    simp only [hAdef, Comb, phiB, Jinv, hk1, ↓reduceDIte, ↓reduceIte]
  have hA1 : ∀ i (h : i.val < k - 1), (A i).1 = z.1 ⟨i.val, h⟩ := by
    intro i h
    simp only [hAdef, Comb, phiB, Jinv, h, ↓reduceDIte]
    split_ifs <;> rfl
  have hAi : ∀ i : Fin n, i.val ≠ 0 → (A i).2 = (y i).2 := by
    intro i h
    simp only [hAdef, Comb, phiB, h, ↓reduceIte]
    split_ifs <;> rfl
  have hCP : ∀ i, chartC l (rhoY K y) z i = (A i).1.1 ∧ chartP (rhoY K y) z i = (A i).1.2 := by
    intro i
    by_cases h1 : i.val < k - 1
    · simp only [chartC, chartP, h1, ↓reduceDIte, hA1 i h1]
      first | exact ⟨rfl, rfl⟩ | exact ⟨trivial, rfl⟩ | exact ⟨rfl, trivial⟩ | exact ⟨trivial, trivial⟩
    · have h0 : i.val ≠ 0 := by omega
      by_cases h2 : i = l
      · subst h2
        simp only [chartC, chartP, h1, ↓reduceDIte, ↓reduceIte, hAdef, Comb, phiB, h0, Jinv, rhoY]
        first | exact ⟨rfl, rfl⟩ | exact ⟨trivial, rfl⟩ | exact ⟨rfl, trivial⟩ | exact ⟨trivial, trivial⟩
      · simp only [chartC, chartP, h1, h2, ↓reduceDIte, ↓reduceIte, hAdef, Comb, phiB, h0, rhoY]
        first | exact ⟨rfl, rfl⟩ | exact ⟨trivial, rfl⟩ | exact ⟨rfl, trivial⟩ | exact ⟨trivial, trivial⟩
  -- group `0`
  set w := z.2.1 with hwdef
  set m := (y ⟨0, by omega⟩).2.2.1 with hmdef
  set u := (y ⟨0, by omega⟩).2.2.2.2 with hudef
  have hq0 : (A ⟨0, by omega⟩).2 = qOf e σ w m u := by rw [hA0]
  obtain ⟨κ0, hκ0K, hκ0q⟩ := hQ ⟨0, by omega⟩
  obtain ⟨hp0, hb0, hA0n, hB0n, hu0, hAB0⟩ := mem_kSet.1 hκ0K
  have hp1 : (qParam 0 κ0).1 = ‖w‖ := by rw [hκ0q, hq0]; rfl
  have hu1 : (qParam 0 κ0).2.2.2 = u := by rw [hκ0q, hq0]; rfl
  have hwpos : 0 < ‖w‖ := by rw [← hp1]; exact hKp0 hp0
  have hw0 : w ≠ 0 := norm_pos_iff.1 hwpos
  have hwq : wOf σ (A ⟨0, by omega⟩).2 = w := by rw [hq0]; exact wOf_qOf e σ hw0 m u
  have hcapw : ‖‖w‖⁻¹ • w - e‖ ≤ 1 / 2 := by rw [← hwq]; exact hcap
  have hne : ‖w‖⁻¹ • w + e ≠ 0 := add_ne_zero_of_cap he hcapw
  have hnσ : nSig σ (qParam 0 κ0) = ‖w‖⁻¹ • w := by rw [hκ0q, hq0, nSig_qOf]
  obtain ⟨c0, hc01, hc0e, hκ0⟩ := exists_chartK hσ he (hKp0 hp0) hA0n hB0n hAB0 (by rw [hnσ]; exact hne)
  have hw' : κ0.1 • nSig σ (qParam 0 κ0) = w := by
    rw [hnσ, show κ0.1 = ‖w‖ from hp1, smul_smul, mul_inv_cancel₀ hwpos.ne', one_smul]
  rw [hw'] at hκ0
  have hqκ : qParam 0 κ0 = qOf e σ w (Fcap e κ0.2.1 c0) κ0.2.2.2.2 := by
    conv_lhs => rw [hκ0]
    exact qParam_chartK hσ he _ _ _ hw0 hne
  have hmF : Fcap e κ0.2.1 c0 = m := by
    have h1 := nPP_qOf e σ hw0 (Fcap e κ0.2.1 c0) κ0.2.2.2.2
    have h2 := nPP_qOf e σ hw0 m u
    rw [← hqκ, hκ0q, hq0, h2] at h1
    exact h1.symm
  obtain ⟨hb', hc1, hce, hF⟩ := bcSel_spec (e := e) (a := a) (b := b) (m := m) ⟨(κ0.2.1, c0), hb0, hc01, hc0e, hmF⟩
  set b' := (bcSel e a b m).1 with hb'def
  set c := (bcSel e a b m).2 with hcdef
  have hpr : prY (by omega) e a b y = (b', u, c) := rfl
  have hK0 : qParam 0 (chartK σ e b' u c w) = (A ⟨0, by omega⟩).2 := by
    rw [qParam_chartK hσ he _ _ _ hw0 hne, hF, hq0]
  have hKK : chartK σ e b' u c w ∈ K := by
    obtain ⟨f1, f2, f3⟩ := frame_chartK hσ he b' u hc1 hce hw0 hne
    refine mem_kSet.2 ⟨?_, hb', f1, f2, ?_, f3⟩
    · show ‖w‖ ∈ Kp
      rw [← hp1]; exact hp0
    · show u ∈ Ku
      rw [← hu1]; exact hu0
  have hC0 : chartC l (rhoY K y) z ⟨0, by omega⟩ = (z.1 ⟨0, hk1⟩).1 := by
    simp only [chartC, hk1, ↓reduceDIte]
  have hCl : chartC l (rhoY K y) z l = z.2.2 := by
    simp only [chartC, show ¬ l.val < k - 1 by omega, ↓reduceDIte, ↓reduceIte]
  have hOm : chartOmega lam hd l σ (rhoY K y) (prY (by omega) e a b y) z = Gpi hd lam (qParam 0 '' K) A := by
    funext i
    refine Prod.ext (Prod.ext (hCP i).1 (hCP i).2) ?_
    rw [show (Gpi hd lam (qParam 0 '' K) A i).2 = fP hd lam (grpSize d * n) (qParam 0 '' K) (A i).2 from rfl,
      fP_of_mem hd lam _ (hQ i)]
    show cenF hd lam (grpSize d * n) _ = cenF hd lam (grpSize d * n) _
    congr 1
    split_ifs with h0
    · obtain ⟨iv, hiv⟩ := i
      simp only at h0
      subst h0
      rw [hpr]; exact hK0
    · rw [hAi i h0]
      exact (kSel_spec (hAi i h0 ▸ hQ i)).2
  refine ⟨⟨fun i => ?_, fun i i' hii' => ?_, fun i hi => ?_, hc1, hce, hcapw, ?_, ?_, ?_⟩, ?_⟩
  · rw [(hCP i).1, (hCP i).2]; exact hbd i
  · rw [(hCP i).1, (hCP i').1]; exact hsep i i' hii'
  · exact (kSel_spec (hAi i hi ▸ hQ i)).1
  · rw [hpr]; exact hKK
  · have := hδ1
    rw [← (hCP _).1, ← (hCP _).1, hC0, hCl] at this
    exact this
  · have := hδ2
    rw [← (hCP _).1, ← (hCP _).1, hC0, hCl, hwq] at this
    exact this
  · rw [hOm]; exact hT

end KineticRiesz.Impl.LaneS.B3
