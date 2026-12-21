module
public import KineticRiesz.Ext.KRObs.Correct
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal
namespace KRObs
open KineticRiesz KineticRiesz.LaneH
variable {d : ℕ}


theorem perturb {K : Set (Active d)} (hK : IsCompact K)
    (hax : ∀ p ∈ K, axial p.2 ∧ signOK (broken 1 p))
    (V : Bool) (I : Finset (Fin d)) {r k : ℝ} (hr : 0 < r) (hk : 1 < k) :
    ∃ H η : ℝ, 0 < H ∧ 0 < η ∧
    ∀ {h : ℝ}, 0 < h → h ≤ 1 →
    (∀ ⦃p⦄, p ∈ K → ∀ {z : Duo d} {σ u : ℝ}, 0 < σ → σ ≤ η → 0 < u → ‖err h p z‖ ≤ σ →
      free V u (side V h * (H * σ)) (broken h p) →
      dist p (corrected V I h z) ≤ r ∧ observe V I u z = observe V I u (broken h (corrected V I h z))) ∧
    (∀ ⦃p⦄, p ∈ K → ∀ ⦃q⦄, q ∈ K → ∀ {z y : Duo d} {D : ℝ}, 0 ≤ D →
      dist (scaleA h⁻¹ p) (scaleA h⁻¹ q) ≤ D → ‖err h p z‖ ≤ η → ‖err h q y‖ ≤ η →
      dist (err h p z) (err h q y) ≤ η * D →
      k * dist (scaleA h⁻¹ p) (scaleA h⁻¹ q) ≤
        k * dist (scaleA h⁻¹ (corrected V I h z)) (scaleA h⁻¹ (corrected V I h y)) + (k-1)*D) := by
  have hc := hK.image (continuous_snd (X := Pos d) (Y := Faces d))
  obtain ⟨b,L,hb,hL,hc,hl⟩ := chart V I hc (by rintro _ ⟨p,hp,rfl⟩; exact hax p hp)
  have hk' : 0 < k := by linarith
  let η := min b (min (r/(1+L)) ((k-1)/(k*(1+2*L))))
  have hη : 0 < η := by
    have : 0 < k-1 := by linarith
    dsimp [η]; positivity
  have h₁ : η ≤ b := min_le_left _ _
  have h₂ : η * (1+L) ≤ r := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ : η * (k*(1+2*L)) ≤ k-1 := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨2+L,η,by positivity,hη,?_⟩
  intro h hh h₁h
  constructor
  · intro p hp z σ u hσ hs hu he hg
    obtain ⟨hd,hd',ha,hsg⟩ := hc (scaleA h⁻¹ p) ⟨p,hp,rfl⟩ (err h p z) ((he.trans hs).trans h₁)
    have he' : ‖err h p z‖ < (2+L)*σ := by nlinarith
    have he'' : L*‖err h p z‖ < (2+L)*σ := by nlinarith
    constructor
    · have hdist := unscale_dist hh h₁h (scaleA h⁻¹ p) (scaleA h⁻¹ (corrected V I h z))
      rw [scaleA_inv hh.ne',scaleA_inv hh.ne',correction V I hh p z] at hdist
      refine hdist.trans ?_
      rw [dist_self_add_right]
      apply hd.trans
      nlinarith
    · have hobs := match_one V I hh hu hg he' (hd'.trans_lt he'') ha hsg
      simp only [err,add_sub_cancel,scaleZ_inv hh.ne'] at hobs
      exact hobs
  intro p hp q hq z y D hD hd he he' hm
  have hd' : dist p.2 q.2 ≤ D := by
    rw [Prod.dist_eq] at hd
    exact (max_le_iff.mp hd).2
  have hl' := hl _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ _ _ (he.trans h₁) (he'.trans h₁)
  have hb' : k * dist (delta V I (p.2, err h p z)) (delta V I (q.2, err h q y)) ≤ (k-1)*D := by
    calc
      _ ≤ k * (L * (η * D + D * η)) := by
        apply mul_le_mul_of_nonneg_left _ hk'.le
        refine hl'.trans ?_
        gcongr
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h₃ hD,mul_nonneg (mul_nonneg hη.le hk'.le) hD]
  rw [correction V I hh p z,correction V I hh q y]
  let x := delta V I (p.2, err h p z)
  let y' := delta V I (q.2, err h q y)
  have ht := dist_sub_sub_le (scaleA h⁻¹ p+x) x (scaleA h⁻¹ q+y') y'
  rw [add_sub_cancel_right,add_sub_cancel_right] at ht
  exact (mul_le_mul_of_nonneg_left ht hk'.le).trans (by rw [mul_add]; exact add_le_add le_rfl hb')

end KRObs
