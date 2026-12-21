module
public import KineticRiesz.Pro.GlobalBridge
public import KineticRiesz.Pro.TopP12

/-! # Differentiated formula for the rescaled density of an actual solution

The time variable is physical time in the bootstrap and conformal time in
the position jets. The bounds for the coefficient and the remainder are
independent of the size M in the bootstrap. The inverse W in the top-order
term is the same as in the pointwise density identity.
-/

set_option autoImplicit false
public section
namespace KineticRiesz.Pro.Packet

open Set MeasureTheory Metric KineticRiesz KineticRiesz.Pro.Top
open KineticRiesz.Impl.LaneH.Packet KineticRiesz.Impl.LaneN.Packet
open KineticRiesz.Impl.LaneSF.Packet.TopOrder
open scoped ContDiff
variable {d m : ℕ} {s δ : ℝ} {f₀ : Phase d → ℝ}

theorem actual_density_split (hs : 0 < s ∧ s < d) (hδ : δ < s) (hm : 8 ≤ m)
    (hp : IsProbDensity f₀) (hsm : ContDiff ℝ ∞ f₀) (hc : HasCompactSupport f₀)
    (il : List (Fin d)) (hil : il.length ≤ m) :
    ∃ K B C : ℝ, 1 ≤ K ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ M > 0, ∃ κ₀ > 0, ∀ κ ∈ Ioo 0 κ₀, ∀ T > 0, ∀ f Φ,
      IsSmoothRieszSol s κ f₀ 0 T f → IsSmoothCharFlow s κ f 0 T Φ →
      ∀ t ∈ Icc 0 T, 1 < t → (∀ r ∈ Icc 0 t, CkB m (M * (1+r)^δ) (confDensity f r)) →
      ∃ W : Phase d → Pos d, Low m K (shearedY Φ (t/(1+t))) W (f₀ ∘ packetShear) ∧
        ∀ y : Pos d, ∃ (L : Pos d → TopPair d m →L[ℝ] ℝ) (r : ℝ),
          CkBOn 2 B L ∧ (∀ ξ ∉ Prod.fst '' tsupport (f₀ ∘ packetShear), L ξ = 0) ∧
          Integrable (fun ξ => L ξ (jets m (shearedY Φ (t/(1+t))) (ξ,W (ξ,y)))) ∧ |r| ≤ C ∧
          pdList il (confDensity f t) y =
            (∫ ξ, L ξ (jets m (shearedY Φ (t/(1+t))) (ξ,W (ξ,y)))) + r := by
  obtain ⟨hG, hGc, -⟩ := sheared_datum_bounds hsm hc m
  obtain ⟨ε₁,K,B,C,hε₁,hK,hB,hC,hsplit⟩ := density_split m hm hG hGc il hil
  have hm' : 2 ≤ m := by omega
  obtain ⟨ε₂,hε₂,_,_,hdens⟩ := density_of_Ysmall (Or.inl hs) hp hsm hc m hm'
  obtain ⟨_,D,_,_,hsup⟩ := uniform_support_of_boot hs hδ hm' hc
  refine ⟨K,B,C,hK,hB,hC,?_⟩
  intro M hM
  obtain ⟨κ₁,hκ₁,hsup'⟩ := hsup M hM
  obtain ⟨κ₂,hκ₂,hsmall⟩ := packet_small d m s δ (D*M) hs hδ (min ε₁ ε₂) (lt_min hε₁ hε₂)
  refine ⟨min κ₁ κ₂,lt_min hκ₁ hκ₂,?_⟩
  intro κ hκ T hT f Φ hf hΦ t ht ht1 hb
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hκ.2
  have hE := (hsup' κ ⟨hκ.1,h₁⟩ T hT f hf t ht hb).2
  have hY := hsmall κ ⟨hκ.1,h₂⟩ hT hf hΦ t ht (zero_lt_one.trans ht1) hE
  obtain ⟨hτ₀,hτ₁,htτ,-⟩ := confT_inv ht.1
  have hτ : 1 / 2 ≤ t / (1+t) := by
    rw [le_div_iff₀ (by linarith : 0 < 1 + t)]
    linarith
  have hYc := (packet_regularity hs hT hf hΦ (by linarith) hτ₁
    (htτ.le.trans ht.2)).2.2.1 _ ⟨hτ₀,le_rfl⟩
  rw [shearedY_at ht.1] at hYc ⊢
  obtain ⟨W,hl,hr,-,-,-,he⟩ :=
    (hdens hT hf hΦ ht _ _ hτ hτ₁ (min_le_right _ _) hY).2
  have hspl := hsplit _ _ hτ hτ₁ (min_le_left _ _) _ W hYc
    (by simpa only [sub_add_eq_sub_sub] using hY.2) hl hr
  unfold confDensity
  rw [he]
  exact ⟨W,hspl⟩

#print axioms actual_density_split

end KineticRiesz.Pro.Packet
