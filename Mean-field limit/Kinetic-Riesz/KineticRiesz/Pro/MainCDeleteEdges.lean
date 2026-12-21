module
public import KineticRiesz.Pro.MainCDeleteDiff
public import KineticRiesz.Pro.MainCDeleteC

/-! The actual one- and two-hit bounds for position and velocity shifts. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneM.Grad KineticRiesz.Impl.LaneB.Vacuum

open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u s CK Ca e : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Impl.LaneC.ShiftsAux

def markedSig (b : ℝ) (a : Phase d → ℝ) (p : Tag N) (Z : Config d N) := regSigma b a (Z p.1)

def markedHit (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α r : ℝ)
    (f : ℝ → Phase d → ℝ) (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (src : Finset (Fin N)) (k : HitKind) (t : ℝ) (p : Tag N) (u : ℝ) (Z : Config d N) :=
  (Metric.closedBall (0 : Pos d) (2*r)).indicator (1 : Pos d → ℝ≥0∞)
    (hitDiff K χ r₀ M δ H α f Zf src k Z p.1 p.2 t u)

def markBad (e r₀ δ H M : ℝ) (f : ℝ → Phase d → ℝ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) (t b : ℝ) (N : ℕ) :=
  ENNReal.ofReal (b⁻¹^2) * densAtN f t N {Z | ¬ GoodEvent 1 e r₀ δ H M Zf t Finset.univ Z}

theorem pos_contacts (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀)
    (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {κ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ 1 r₀ δ N H M →
    ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ src : Finset (Fin N),
    ∀ r ∈ Ioc (0 : ℝ) 1,
    ContactEstimate (densAtN f t N) (markedSig b (aAt a₀ Zf t))
      (markedHit K χ r₀ M δ H (alpha d e) r f Zf src (Sum.inr (Sum.inr ())) t)
      d (max (t-H) 0) t A B r (markBad e r₀ δ H M f Zf t b N) := by
  obtain ⟨A,hA,N₁,h₁⟩ := one_shared_pair hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀
    hd35 hr₀d (K₀ := 1) hκ hαs ha₀ hT δ hδ0 hδ1
  obtain ⟨B,hB,N₂,h₂⟩ := two_shared_pair hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀
    hd35 hr₀d (K₀ := 1) hκ hαs ha₀ hT δ hδ0 hδ1
  obtain ⟨CG,LG,hG⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  refine ⟨A,B,hA,hB,max N₁ N₂,?_⟩
  intro N hN H M hR t ht b hb src r hrr
  have hN2 : 2 ≤ N := by exact_mod_cast hR.1
  have hH0 := (KineticRiesz.Impl.LaneC.PropGradientAux.shiftRegime_H_pos hR).le
  have hM := shiftRegime_M_pos hR
  have hin : ∀ (S : Finset (Fin N)) (x : Fin N), x ∈ S → x ∉ Finset.univ \ S := fun S x hx h =>
    (Finset.mem_sdiff.1 h).2 hx
  have hsrcS : ∀ S : Finset (Fin N), S.card ≤ 10 → (src \ (Finset.univ \ S)).card ≤ 10 := by
    intro S hS
    refine (Finset.card_le_card fun x hx => ?_).trans hS
    by_contra hxS
    exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxS⟩)
  have hp1 : ∀ p : Tag N, p.1 ∈ pairSet p := fun p => mem_pairSet.2 (Or.inl rfl)
  have hp2 : ∀ p : Tag N, p.2 ∈ pairSet p := fun p => mem_pairSet.2 (Or.inr rfl)
  
  constructor
  · intro p
    exact (( (hG t ht).1.continuous.measurable.add_const b).inv).comp (measurable_pi_apply p.1)
  · intro p
    obtain ⟨G,hg,hge⟩ := hitPos_meas_version hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM
      δ H (alpha d e) (2*r) src p.1 p.2 ht
    exact ⟨fun Z u => G (u,Z),hg.comp measurable_swap, fun u hu Z =>
      (hge u ⟨(le_max_right _ _).trans hu.1,hu.2.trans ht.2⟩ Z).symm⟩
  · intro p q hp12 hq12 hD hqp hqs v hv v' hv'
    let S := pairSet p ∪ pairSet q
    have hsh : q.1 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.1 ∨ q.2 = p.2 := by
      obtain ⟨a, ha, haq⟩ := Finset.not_disjoint_iff.1 hD
      rcases mem_pairSet.1 ha with h' | h' <;> rcases mem_pairSet.1 haq with h'' | h''
      · exact Or.inl (h''.symm.trans h')
      · exact Or.inr (Or.inr (Or.inl (h''.symm.trans h')))
      · exact Or.inr (Or.inl (h''.symm.trans h'))
      · exact Or.inr (Or.inr (Or.inr (h''.symm.trans h')))
    have hnot : ¬ ((q.1 = p.1 ∧ q.2 = p.2) ∨ (q.1 = p.2 ∧ q.2 = p.1)) := by
      rintro (⟨h', h''⟩ | ⟨h', h''⟩)
      · exact hqp (Prod.ext h' h'')
      · exact hqs (Prod.ext h' h'')
    have hS4 : S.card ≤ 10 :=
      (Finset.card_union_le _ _).trans (by linarith [card_pairSet_le p, card_pairSet_le q])
    have hb1 := h₁ N ((le_max_left _ _).trans hN) H M hR t ht b hb (Finset.univ \ S)
      p.1 p.2 q.1 q.2 hp12 hq12 hsh hnot
      (hin S _ (Finset.mem_union_left _ (hp1 p))) (hin S _ (Finset.mem_union_left _ (hp2 p)))
      (hin S _ (Finset.mem_union_right _ (hp1 q))) (hin S _ (Finset.mem_union_right _ (hp2 q))) src
      (hsrcS S hS4) r hrr.1 hrr.2 v hv v' hv'
    refine hb1.trans (add_le_add le_rfl (mul_le_mul_right (measure_mono ?_) _))
    exact fun _ hn hG => hn (goodEvent_mono hN2 hH0 hM ht.1 Finset.sdiff_subset hG)
  · intro p q hp12 _ hqs v hv v' hv' hne
    have hq' : (q.1 = p.1 ∧ q.2 = p.2) ∨ (q.1 = p.2 ∧ q.2 = p.1) := by
      rcases hqs with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    have hS2 : (pairSet p).card ≤ 10 := (card_pairSet_le p).trans (by norm_num)
    have hb2 := h₂ N ((le_max_right _ _).trans hN) H M hR t ht b hb (Finset.univ \ pairSet p)
      p.1 p.2 q.1 q.2 p.1 hp12 hq' (Or.inl rfl)
      (hin _ _ (hp1 p)) (hin _ _ (hp2 p)) src (hsrcS _ hS2)
      r hrr.1 hrr.2 v hv v' hv' hne
    refine hb2.trans (add_le_add le_rfl (mul_le_mul_right (measure_mono ?_) _))
    exact fun _ hn hG => hn (goodEvent_mono hN2 hH0 hM ht.1 Finset.sdiff_subset hG)

#print axioms pos_contacts

theorem vel_contacts (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hr₀ : 0 < r₀)
    (hd35 : 3 ≤ d ∧ d ≤ 5) (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ)))
    {κ : ℝ} (hκ : 0 < κ) (hαs : 1 + s ≤ alpha d e)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ, ShiftRegime d e κ 1 r₀ δ N H M →
    ∀ t ∈ Icc (0 : ℝ) T, ∀ b : ℝ, 0 < b → ∀ src : Finset (Fin N),
    ∀ ζ ∈ Icc (0 : ℝ) 1, ∀ h : ℝ, h ≤ τ → ∀ r ∈ Ioc (0 : ℝ) 1,
    ContactEstimate (densAtN f t N) (markedSig b (aAt a₀ Zf t))
      (markedHit K χ r₀ M δ H (alpha d e) r f Zf src (Sum.inr (Sum.inl ζ)) t)
      d (max (t-h) 0) t A B r (markBad e r₀ δ H M f Zf t b N) := by
  obtain ⟨τ₁,hτ₁,A,hA,N₁,h₁⟩ := one_shared_pair_vel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀
    hd35 hr₀d (K₀ := 1) hκ hαs ha₀ hT δ hδ0 hδ1
  obtain ⟨τ₂,hτ₂,B,hB,N₂,h₂⟩ := two_shared_pair_vel hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀
    hd35 hr₀d (K₀ := 1) hκ hαs ha₀ hT δ hδ0 hδ1
  obtain ⟨CG,LG,hG⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  refine ⟨min τ₁ τ₂,lt_min hτ₁ hτ₂,A,B,hA,hB,max N₁ N₂,?_⟩
  intro N hN H M hR t ht b hb src ζ hζ h hh r hrr
  have hN2 : 2 ≤ N := by exact_mod_cast hR.1
  have hH0 := (KineticRiesz.Impl.LaneC.PropGradientAux.shiftRegime_H_pos hR).le
  have hM := shiftRegime_M_pos hR
  have hin : ∀ (S : Finset (Fin N)) (x : Fin N), x ∈ S → x ∉ Finset.univ \ S := fun S x hx h =>
    (Finset.mem_sdiff.1 h).2 hx
  have hsrcS : ∀ S : Finset (Fin N), S.card ≤ 10 → (src \ (Finset.univ \ S)).card ≤ 10 := by
    intro S hS
    refine (Finset.card_le_card fun x hx => ?_).trans hS
    by_contra hxS
    exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxS⟩)
  have hp1 : ∀ p : Tag N, p.1 ∈ pairSet p := fun p => mem_pairSet.2 (Or.inl rfl)
  have hp2 : ∀ p : Tag N, p.2 ∈ pairSet p := fun p => mem_pairSet.2 (Or.inr rfl)
  have hv₁ : Icc (max (t-h) 0) t ⊆ Icc (max (t-τ₁) 0) t :=
    Icc_subset_Icc (max_le_max (sub_le_sub_left (hh.trans (min_le_left _ _)) t) le_rfl) le_rfl
  have hv₂ : Icc (max (t-h) 0) t ⊆ Icc (max (t-τ₂) 0) t :=
    Icc_subset_Icc (max_le_max (sub_le_sub_left (hh.trans (min_le_right _ _)) t) le_rfl) le_rfl
  constructor
  · intro p
    exact (( (hG t ht).1.continuous.measurable.add_const b).inv).comp (measurable_pi_apply p.1)
  · intro p
    have hm := measurable_hitVel_joint hd hs hK2 hKb hr hχ hw hf₀ hsol hZ hr₀ hM δ
      (KineticRiesz.Impl.LaneC.PropGradientAux.shiftRegime_H_pos hR) (alpha d e) (2*r) src p.1 p.2 ζ ht
    let F : ℝ × Config d N → ℝ≥0∞ := fun q =>
      markedHit K χ r₀ M δ H (alpha d e) r f Zf src (Sum.inr (Sum.inl ζ)) t p q.1 q.2
    change Measurable F at hm
    exact ⟨fun Z u => F (u,Z), hm.comp measurable_swap,fun _ _ _ => rfl⟩
  · intro p q hp12 hq12 hD hqp hqs v hv v' hv'
    let S := pairSet p ∪ pairSet q
    have hsh : q.1 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.1 ∨ q.2 = p.2 := by
      obtain ⟨a, ha, haq⟩ := Finset.not_disjoint_iff.1 hD
      rcases mem_pairSet.1 ha with h' | h' <;> rcases mem_pairSet.1 haq with h'' | h''
      · exact Or.inl (h''.symm.trans h')
      · exact Or.inr (Or.inr (Or.inl (h''.symm.trans h')))
      · exact Or.inr (Or.inl (h''.symm.trans h'))
      · exact Or.inr (Or.inr (Or.inr (h''.symm.trans h')))
    have hnot : ¬ ((q.1 = p.1 ∧ q.2 = p.2) ∨ (q.1 = p.2 ∧ q.2 = p.1)) := by
      rintro (⟨h', h''⟩ | ⟨h', h''⟩)
      · exact hqp (Prod.ext h' h'')
      · exact hqs (Prod.ext h' h'')
    have hS4 : S.card ≤ 10 :=
      (Finset.card_union_le _ _).trans (by linarith [card_pairSet_le p, card_pairSet_le q])
    have hb1 := h₁ N ((le_max_left _ _).trans hN) H M hR t ht b hb (Finset.univ \ S)
      p.1 p.2 q.1 q.2 hp12 hq12 hsh hnot
      (hin S _ (Finset.mem_union_left _ (hp1 p))) (hin S _ (Finset.mem_union_left _ (hp2 p)))
      (hin S _ (Finset.mem_union_right _ (hp1 q))) (hin S _ (Finset.mem_union_right _ (hp2 q))) src
      (hsrcS S hS4) ζ hζ r hrr.1 hrr.2 v (hv₁ hv) v' (hv₁ hv')
    refine hb1.trans (add_le_add le_rfl (mul_le_mul_right (measure_mono ?_) _))
    exact fun _ hn hG => hn (goodEvent_mono hN2 hH0 hM ht.1 Finset.sdiff_subset hG)
  · intro p q hp12 _ hqs v hv v' hv' hne
    have hq' : (q.1 = p.1 ∧ q.2 = p.2) ∨ (q.1 = p.2 ∧ q.2 = p.1) := by
      rcases hqs with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    have hS2 : (pairSet p).card ≤ 10 := (card_pairSet_le p).trans (by norm_num)
    have hb2 := h₂ N ((le_max_right _ _).trans hN) H M hR t ht b hb (Finset.univ \ pairSet p)
      p.1 p.2 q.1 q.2 p.1 hp12 hq' (Or.inl rfl)
      (hin _ _ (hp1 p)) (hin _ _ (hp2 p)) src (hsrcS _ hS2)
      ζ hζ r hrr.1 hrr.2 v (hv₂ hv) v' (hv₂ hv') hne
    refine hb2.trans (add_le_add le_rfl (mul_le_mul_right (measure_mono ?_) _))
    exact fun _ hn hG => hn (goodEvent_mono hN2 hH0 hM ht.1 Finset.sdiff_subset hG)

#print axioms vel_contacts

end KineticRiesz.Pro.MainC
