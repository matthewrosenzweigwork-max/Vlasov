module
public import KineticRiesz.Pro.JetRegular

/-! Apply the P8 estimate to the actual initial-value problem on the full
conformal interval. The final error tolerance is fixed before κ and T. -/
set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneH.Packet
open MeasureTheory Set Filter Topology KineticRiesz
open scoped ContDiff
variable {d : ℕ}

open KineticRiesz.Impl.LaneN.Packet (CkB CkBOn)
open KineticRiesz.Impl.LaneP.YSmallSupport (IE_of_ode)
open KineticRiesz.Impl.LaneZ.Packet (ysmall_Ck)

theorem packet_small_interval (d m : ℕ) (s δ M : ℝ) (hs : 0 < s ∧ s < d)
    (hδ : δ < s) (ε : ℝ) (hε : 0 < ε) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ ∈ Ioo 0 κ₀, ∀ {T : ℝ}, 0 < T →
      ∀ {g : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d},
        IsSmoothRieszSol s κ g 0 T f → IsSmoothCharFlow s κ f 0 T Φ →
        ∀ {U : ℝ}, 0 < U → U < 1 → confT U ≤ T →
        (∀ u ∈ Icc 0 U, CkB (m-1) (M*(1-u)^(-δ)) (confE s f u)) →
        ∀ u ∈ Icc 0 U, CkBOn (m-1) ε (fun p : Phase d => shearedY Φ u p - p.1 - u • p.2) := by
  obtain ⟨κ₁,hκ₁,C,hC,h⟩ := ysmall_Ck d m s δ M hδ
  refine ⟨min κ₁ (ε / (C+1)), lt_min hκ₁ (by positivity), ?_⟩
  intro κ hk T hT g f Φ hf hΦ U hU h1 hTU hE u hu
  obtain ⟨-,hEc,hYs,hYc,hode⟩ := packet_regularity hs hT hf hΦ hU h1 hTU
  have hκ : |κ| ≤ κ₁ := (abs_of_pos hk.1).le.trans (hk.2.le.trans (min_le_left _ _))
  have hsmall : C * |κ| ≤ ε := by
    rw [abs_of_pos hk.1]
    have hh := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp
      (hk.2.trans_le (min_le_right _ _))
    linarith [hk.1]
  have hY := h κ U hκ h1 (confE s f) (shearedY Φ) hE (fun j _ => hEc j)
    (fun v hv => (hYs v hv).of_le (by simp)) (fun j _ => hYc j)
    (fun p => IE_of_ode _ _ _ _ (hode p).1 (hode p).2.1 (hode p).2.2.1 (hode p).2.2.2) u hu
  exact ⟨hY.1,fun j hj p => (hY.2 j hj p).trans hsmall⟩


theorem shearedY_at {t : ℝ} (ht : 0 ≤ t) (Φ : ℝ → Phase d → Phase d) :
    shearedY Φ (t/(1+t)) = packetY Φ t := by
  have h : 1 - t/(1+t) = (1+t)⁻¹ := by field_simp; ring
  have h' : confT (t/(1+t)) = t := by rw [confT,h]; field_simp
  funext p
  rw [shearedY, confY, h, h']
  rfl

theorem packet_small (d m : ℕ) (s δ M : ℝ) (hs : 0 < s ∧ s < d)
    (hδ : δ < s) (ε : ℝ) (hε : 0 < ε) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ ∈ Ioo 0 κ₀, ∀ {T : ℝ}, 0 < T →
      ∀ {g : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d},
        IsSmoothRieszSol s κ g 0 T f → IsSmoothCharFlow s κ f 0 T Φ →
        ∀ t ∈ Icc 0 T, 0 < t →
        (∀ u ∈ Icc 0 (t/(1+t)), CkB (m-1) (M*(1-u)^(-δ)) (confE s f u)) →
        CkBOn (m-1) ε (fun p : Phase d => packetY Φ t p - p.1 - (t/(1+t)) • p.2) := by
  obtain ⟨κ₀,hκ₀,hsmall⟩ := packet_small_interval d m s δ M hs hδ ε hε
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ hk T hT g f Φ hf hΦ t ht htp hE
  have h : 1 - t/(1+t) = (1+t)⁻¹ := by field_simp; ring
  have h' : confT (t/(1+t)) = t := by rw [confT,h]; field_simp
  have hu : 0 < t/(1+t) := by positivity
  have hv : t/(1+t) < 1 := sub_pos.mp (h.symm ▸ (by positivity : 0 < (1+t)⁻¹))
  rw [← shearedY_at ht.1]
  exact hsmall κ hk hT hf hΦ hu hv (h'.le.trans ht.2) hE _ ⟨hu.le, le_rfl⟩

#print axioms packet_small_interval
#print axioms packet_small
end KineticRiesz.Impl.LaneH.Packet
