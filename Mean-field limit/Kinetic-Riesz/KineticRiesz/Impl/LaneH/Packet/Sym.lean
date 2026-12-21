module

public import KineticRiesz.Impl.LaneH.Packet.Equiv
public import KineticRiesz.Impl.LaneH.Packet.FlowUniq
public import KineticRiesz.Frozen.LaneH.IsUniqueSmoothSol

/-! # Lane H checked helper: lem:packet P24d (symmetries of the global solution and its flow)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (lem:packet).
Node plan: Workers/H/notes/LEMPACKET_NODES.txt (e8dd0c12…), node P24 (source l.7601-7606).
For a solution `G` unique on every `[a,b] ∋ 0` (the frozen `IsUniqueSmoothSol`, unit coupling) with characteristic flow `Φ`:
* `sol_diagO_eq`, `flow_diagO_eq`: if `G 0 ∘ diagO O = G 0` then `G t ∘ diagO O = G t` and
  `Φ t (diagO O z) = diagO O (Φ t z)`;
* `sol_rev_eq`, `flow_rev_eq`: if `G 0 ∘ diagO O ∘ vflip = G 0` then `G (-t) ∘ diagO O ∘ vflip = G t` and
  `Φ (-t) (diagO O (vflip z)) = diagO O (vflip (Φ t z))`.
No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.Packet

open Set MeasureTheory KineticRiesz
open KineticRiesz.LaneA.LocalUniq (vflip vflip_apply vflip_vflip isSmoothRieszSol_rev rieszFieldSmooth_vflip)

variable {d : ℕ}

theorem diagO_symm_apply (O : Pos d ≃ₗᵢ[ℝ] Pos d) (y : Phase d) :
    (diagO O).symm y = (O.symm y.1, O.symm y.2) := by
  apply (diagO O).injective
  simp [diagO_apply]

theorem mem_Icc_abs (t : ℝ) : t ∈ Icc (-|t|) |t| := ⟨neg_abs_le t, le_abs_self t⟩

theorem neg_mem_Icc_abs {t u : ℝ} (hu : u ∈ Icc (-|t|) |t|) : -u ∈ Icc (-|t|) |t| :=
  ⟨by linarith [hu.2], by linarith [hu.1]⟩

theorem sol_diagO_eq {s : ℝ} {G : ℝ → Phase d → ℝ}
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → KineticRiesz.LaneH.IsUniqueSmoothSol s (G 0) a b G)
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (hinv : ∀ z, G 0 (diagO O z) = G 0 z) :
    ∀ t z, G t (diagO O z) = G t z := by
  intro t z
  have h1 := hG (-|t|) |t| (by simp) (abs_nonneg t)
  have h2 := isSmoothRieszSol_diagO O h1.1
  have hdata : (fun z => G 0 (diagO O z)) = G 0 := funext hinv
  rw [hdata] at h2
  exact congrFun (h1.2 _ h2 t (mem_Icc_abs t)) z

theorem sol_rev_eq {s : ℝ} {G : ℝ → Phase d → ℝ}
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → KineticRiesz.LaneH.IsUniqueSmoothSol s (G 0) a b G)
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (hinv : ∀ z, G 0 (diagO O (vflip z)) = G 0 z) :
    ∀ t z, G (-t) (diagO O (vflip z)) = G t z := by
  intro t z
  have h1 := hG (-|t|) |t| (by simp) (abs_nonneg t)
  have h3 := isSmoothRieszSol_rev (isSmoothRieszSol_diagO O h1.1)
  simp only [neg_neg] at h3
  have hdata : (fun z => G 0 (diagO O (vflip z))) = G 0 := funext hinv
  rw [hdata] at h3
  exact congrFun (h1.2 _ h3 t (mem_Icc_abs t)) z

theorem flow_diagO_eq {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {G : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d}
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → KineticRiesz.LaneH.IsUniqueSmoothSol s (G 0) a b G)
    (hΦ : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsSmoothCharFlow s 1 G a b Φ)
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (hinv : ∀ z, G 0 (diagO O z) = G 0 z) :
    ∀ t z, Φ t (diagO O z) = diagO O (Φ t z) := by
  intro t z
  have ha : -|t| ≤ 0 := by simp
  have hb : 0 ≤ |t| := abs_nonneg t
  have hsol := sol_diagO_eq hG O hinv
  have hfield : ∀ u x, rieszFieldSmooth s (G u) (O.symm x) = O.symm (rieszFieldSmooth s (G u) x) := by
    intro u x
    have hGu : G u = fun z => G u (diagO O z) := funext fun z => (hsol u z).symm
    calc rieszFieldSmooth s (G u) (O.symm x)
        = rieszFieldSmooth s (fun z => G u (diagO O z)) (O.symm x) := by rw [← hGu]
      _ = O.symm (rieszFieldSmooth s (G u) (O (O.symm x))) := rieszFieldSmooth_diagO O s (G u) _
      _ = O.symm (rieszFieldSmooth s (G u) x) := by rw [LinearIsometryEquiv.apply_symm_apply]
  let L : Phase d →L[ℝ] Phase d := (((diagO O).symm : Phase d ≃ₗᵢ[ℝ] Phase d) : Phase d →L[ℝ] Phase d)
  have hL : ∀ v, L v = (O.symm v.1, O.symm v.2) := fun v => diagO_symm_apply O v
  let Ψ : ℝ → Phase d → Phase d := fun u w => L (Φ u (diagO O w))
  have hΨ : IsSmoothCharFlow s 1 G (-|t|) |t| Ψ := by
    have hΦt := hΦ (-|t|) |t| ha hb
    unfold IsSmoothCharFlow IsSmoothCharFlowExt at hΦt ⊢
    refine ⟨fun w => ?_, fun w u hu => ?_⟩
    · show L (Φ 0 (diagO O w)) = w
      rw [hΦt.1, hL]
      simp [diagO_apply]
    · have h := L.hasFDerivAt.comp_hasDerivWithinAt u (hΦt.2 (diagO O w) u hu)
      refine h.congr_deriv ?_
      show L _ = ((L (Φ u (diagO O w))).2, _)
      rw [hL, hL]
      simp only [one_smul, add_zero, Ψ, hL, hfield]
  have h := charFlow_eq hs (by linarith) ha hb (hG (-|t|) |t| ha hb).1 hΨ (hΦ (-|t|) |t| ha hb) t
    (mem_Icc_abs t)
  have hz : L (Φ t (diagO O z)) = Φ t z := congrFun h z
  rw [← hz, hL]
  simp [diagO_apply]

theorem flow_rev_eq {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {G : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d}
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → KineticRiesz.LaneH.IsUniqueSmoothSol s (G 0) a b G)
    (hΦ : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsSmoothCharFlow s 1 G a b Φ)
    (O : Pos d ≃ₗᵢ[ℝ] Pos d) (hinv : ∀ z, G 0 (diagO O (vflip z)) = G 0 z) :
    ∀ t z, Φ (-t) (diagO O (vflip z)) = diagO O (vflip (Φ t z)) := by
  intro t z
  have ha : -|t| ≤ 0 := by simp
  have hb : 0 ≤ |t| := abs_nonneg t
  have hsol := sol_rev_eq hG O hinv
  have hfield : ∀ u x, rieszFieldSmooth s (G u) (O.symm x) =
      O.symm (rieszFieldSmooth s (G (-u)) x) := by
    intro u x
    have hGu : G u = fun z => G (-u) (diagO O (vflip z)) := funext fun z => (hsol u z).symm
    have hv := rieszFieldSmooth_vflip s (fun z' => G (-u) (diagO O z'))
    calc rieszFieldSmooth s (G u) (O.symm x)
        = rieszFieldSmooth s (fun z => G (-u) (diagO O (vflip z))) (O.symm x) := by rw [← hGu]
      _ = rieszFieldSmooth s (fun z => G (-u) (diagO O z)) (O.symm x) := by rw [hv]
      _ = O.symm (rieszFieldSmooth s (G (-u)) (O (O.symm x))) := rieszFieldSmooth_diagO O s (G (-u)) _
      _ = O.symm (rieszFieldSmooth s (G (-u)) x) := by rw [LinearIsometryEquiv.apply_symm_apply]
  let L : Phase d →L[ℝ] Phase d := ((vflip : Phase d ≃ₗᵢ[ℝ] Phase d) : Phase d →L[ℝ] Phase d).comp
    (((diagO O).symm : Phase d ≃ₗᵢ[ℝ] Phase d) : Phase d →L[ℝ] Phase d)
  have hL : ∀ v, L v = (O.symm v.1, -O.symm v.2) := fun v => by
    show vflip ((diagO O).symm v) = _
    rw [diagO_symm_apply, vflip_apply]
  let Ψ : ℝ → Phase d → Phase d := fun u w => L (Φ (-u) (diagO O (vflip w)))
  have hΨ : IsSmoothCharFlow s 1 G (-|t|) |t| Ψ := by
    have hΦt := hΦ (-|t|) |t| ha hb
    unfold IsSmoothCharFlow IsSmoothCharFlowExt at hΦt ⊢
    refine ⟨fun w => ?_, fun w u hu => ?_⟩
    · show L (Φ (-0) (diagO O (vflip w))) = w
      rw [neg_zero, hΦt.1, hL]
      simp [diagO_apply, vflip_apply]
    · have h0 := hΦt.2 (diagO O (vflip w)) (-u) (neg_mem_Icc_abs hu)
      have hneg : HasDerivWithinAt (fun r : ℝ => -r) (-1) (Icc (-|t|) |t|) u :=
        (hasDerivAt_neg u).hasDerivWithinAt
      have h1 := h0.scomp u hneg (fun r hr => neg_mem_Icc_abs hr)
      have h := L.hasFDerivAt.comp_hasDerivWithinAt u h1
      refine h.congr_deriv ?_
      show L _ = ((L (Φ (-u) (diagO O (vflip w)))).2, _)
      rw [hL, hL]
      simp only [one_smul, add_zero, neg_smul, Prod.fst_neg, Prod.snd_neg, map_neg, neg_neg, Ψ, hL,
        hfield]
  have h := charFlow_eq hs (by linarith) ha hb (hG (-|t|) |t| ha hb).1 hΨ (hΦ (-|t|) |t| ha hb) t
    (mem_Icc_abs t)
  have hz : L (Φ (-t) (diagO O (vflip z))) = Φ t z := congrFun h z
  rw [← hz, hL]
  simp [diagO_apply, vflip_apply]

end KineticRiesz.Impl.LaneH.Packet
