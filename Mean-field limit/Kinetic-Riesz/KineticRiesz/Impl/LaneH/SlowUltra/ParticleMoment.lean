module
public import KineticRiesz.LaneG.FailureSpeed
public import KineticRiesz.Impl.LaneH.SlowUltra.ProductEnergy
public import Mathlib.Analysis.Normed.Lp.PiLp
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal
variable {d N : ℕ}

/-- The exact flow normalization is equivalent to the normalized manuscript
energy, with each unordered pair counted only once. -/
theorem groupEnergy_eq_normalized {s : ℝ} (Npos : 0 < N) (Z : Config d N) :
    groupEnergy s (1/(N:ℝ)) Z = (N:ℝ)*particleEnergy s Z := by
  let ψ := fun i j : Fin N => rieszPotential s ((Z i).1-(Z j).1)
  have hsym (i j : Fin N) : ψ i j = ψ j i := by
    unfold ψ
    rw [show (Z j).1-(Z i).1 = -((Z i).1-(Z j).1) from (neg_sub ..).symm]
    simp only [rieszPotential,norm_neg]
  have hdbl : (∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), ψ i j) =
      2 * ∑ p ∈ (Finset.univ : Finset (Fin N×Fin N)).filter (fun p => p.1 < p.2), ψ p.1 p.2 := by
    have hp : (∑ p ∈ (Finset.univ : Finset (Fin N×Fin N)).filter (fun p => p.1 ≠ p.2), ψ p.1 p.2) =
        ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), ψ i j := by
      simp only [Finset.sum_filter]
      rw [← Finset.univ_product_univ, Finset.sum_product]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases h : i = j
        · simp [h]
        · simp [h,Ne.symm h]
    classical
    let S := (Finset.univ : Finset (Fin N×Fin N)).filter (fun p => p.1 < p.2)
    let S' := (Finset.univ : Finset (Fin N×Fin N)).filter (fun p => p.2 < p.1)
    have hs' : (∑ p ∈ S, ψ p.1 p.2) = ∑ p ∈ S', ψ p.1 p.2 :=
      Finset.sum_equiv (Equiv.prodComm _ _) (by intro p; simp [S,S']) (by intro p _; exact hsym _ _)
    have hdis : Disjoint S S' := Finset.disjoint_filter.2 fun _ _ h₁ h₂ => lt_asymm h₁ h₂
    have hun : S ∪ S' = (Finset.univ : Finset (Fin N×Fin N)).filter (fun p => p.1 ≠ p.2) := by
      ext p
      simp only [S,S',Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
      exact (ne_iff_lt_or_gt).symm
    rw [← hp,← hun,Finset.sum_union hdis,← hs']; ring
  unfold groupEnergy particleEnergy
  change (∑ i, ‖(Z i).2‖^2 / 2) + (1/(N:ℝ))/2*(∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), ψ i j) = _
  rw [hdbl, ← Finset.sum_div]
  dsimp only [ψ]
  have hN : (N:ℝ) ≠ 0 := by exact_mod_cast Npos.ne'
  field_simp [hN]

theorem interval_sq_bound {u : ℝ → ℝ} (hu : Continuous u) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, u t)^2 ≤ (b-a)*(∫ t in a..b, (u t)^2) := by
  rcases hab.eq_or_lt with rfl | hAB
  · simp
  let Δ := b-a
  let I := ∫ t in a..b, u t
  let c := I/Δ
  have hd : 0 < Δ := by dsimp [Δ]; linarith
  have hIc : I = c*Δ := by dsimp [c]; rw [div_mul_cancel₀ _ hd.ne']
  have hnon := intervalIntegral.integral_nonneg (μ := volume) hab (f := fun t => (u t-c)^2) fun t _ => sq_nonneg (u t-c)
  have he (t : ℝ) : (u t-c)^2 = u t^2 - (2*c)*u t + c^2 := by ring
  have hu₂ : IntervalIntegrable (fun t => (u t)^2) volume a b := (hu.pow 2).intervalIntegrable a b
  have hu₁ := (hu.const_mul (2*c)).intervalIntegrable (μ := volume) a b
  simp_rw [he] at hnon
  rw [intervalIntegral.integral_add (hu₂.sub hu₁) intervalIntegrable_const,
    intervalIntegral.integral_sub hu₂ hu₁,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul] at hnon
  change 0 ≤ (∫ t in a..b, (u t)^2) - 2*c*I + Δ*c^2 at hnon
  change I^2 ≤ Δ*(∫ t in a..b, (u t)^2)
  rw [hIc] at hnon ⊢
  have hm := mul_nonneg hd.le hnon
  nlinarith

/-- Summing scalar Jensen bounds gives the collective quadratic displacement
with no loss of N and no unnecessary configuration-space smoothness. -/
theorem particle_sq_displacement {s : ℝ} (hs : 0 < s) {w : ℝ → Config d N}
    (hw : ∀ t, NoCollision (w t) ∧ HasDerivAt w (odeField s 1 (w t)) t)
    {a b : ℝ} (hab : a ≤ b) :
    (∑ j, ‖(w b j).1-(w a j).1‖^2) ≤ (b-a)^2*(2*groupEnergy s (1/(N:ℝ)) (w 0)) := by
  let G := groupEnergy s (1/(N:ℝ)) (w 0)
  let v (j : Fin N) := fun t => ‖(w t j).2‖
  have hW : Continuous w := continuous_iff_continuousAt.mpr (fun r => (hw r).2.continuousAt)
  have hV (j : Fin N) : Continuous (v j) := ((continuous_apply j).comp hW).snd.norm
  have hK (t : ℝ) : ∑ j, v j t^2 ≤ 2*G := by
    have hk := kinetic_le_groupEnergy hs (show 0 ≤ 1/(N:ℝ) by positivity) (w t)
    rw [groupEnergy_flow hw t,← Finset.sum_div] at hk
    change (∑ i, v i t^2) / 2 ≤ G at hk
    linarith
  have hD (j : Fin N) : ‖(w b j).1-(w a j).1‖^2 ≤ (b-a)*(∫ t in a..b, v j t^2) := by
    have h := norm_disp_le_integral (F := odeField s 1) (fun _ _ => rfl) (fun t => (hw t).2) hab j
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (interval_sq_bound (hV j) hab)
  have hI : (∫ t in a..b, ∑ j, v j t^2) ≤ (b-a)*(2*G) := by
    have hVC := continuous_finsetSum Finset.univ (fun j _ => (hV j).pow 2)
    have h := intervalIntegral.integral_mono_on hab (hVC.intervalIntegrable (μ := volume) a b) intervalIntegrable_const
      (fun t _ => hK t)
    rwa [intervalIntegral.integral_const,smul_eq_mul] at h
  calc
    _ ≤ ∑ j, (b-a)*(∫ t in a..b, v j t^2) := Finset.sum_le_sum (fun j _ => hD j)
    _ = (b-a)*(∫ t in a..b, ∑ j, v j t^2) := by
      rw [intervalIntegral.integral_finsetSum (s := Finset.univ) (f := fun j t => (v j t)^2) (fun j _ => ((hV j).pow 2).intervalIntegrable (μ := volume) a b),Finset.mul_sum]
    _ ≤ (b-a)*((b-a)*(2*G)) := mul_le_mul_of_nonneg_left hI (sub_nonneg.mpr hab)
    _ = _ := by dsimp [G]; ring

/-- Normalized second moment on the actual collision-free flow, for either
sign of observation time. -/
theorem particle_phase_moment_sum {s : ℝ} (hs : 0 < s) (Npos : 0 < N) {w : ℝ → Config d N}
    (hw : ∀ t, NoCollision (w t) ∧ HasDerivAt w (odeField s 1 (w t)) t) (t : ℝ) :
    (∑ i, ‖w t i‖^2) ≤ 2*(∑ i, ‖(w 0 i).1‖^2) +
      (4*t^2+2)*(N:ℝ)*particleEnergy s (w 0) := by
  let G := groupEnergy s (1/(N:ℝ)) (w 0)
  have hE : ∑ j, ‖(w t j).2‖^2 ≤ 2*G := by
    have hk := kinetic_le_groupEnergy hs (show 0 ≤ 1/(N:ℝ) by positivity) (w t)
    rw [groupEnergy_flow hw t,← Finset.sum_div] at hk
    change (∑ i, ‖(w t i).2‖^2) / 2 ≤ G at hk
    linarith
  have hD : (∑ j, ‖(w t j).1-(w 0 j).1‖^2) ≤ t^2*(2*G) := by
    rcases le_total 0 t with h | h
    · simpa only [sub_zero] using particle_sq_displacement hs hw h
    · simpa only [zero_sub,neg_sq,norm_sub_rev] using particle_sq_displacement hs hw h
  have hZ (j : Fin N) : ‖w t j‖^2 ≤ ‖(w t j).1‖^2+‖(w t j).2‖^2 := by
    rw [Prod.norm_def]
    rcases le_total ‖(w t j).1‖ ‖(w t j).2‖ with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hX (j : Fin N) : ‖(w t j).1‖^2 ≤ 2*‖(w 0 j).1‖^2+2*‖(w t j).1-(w 0 j).1‖^2 := by
    have h := norm_add_le ((w t j).1-(w 0 j).1) (w 0 j).1
    rw [sub_add_cancel] at h
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖(w t j).1-(w 0 j).1‖-‖(w 0 j).1‖)]
  have hX' := Finset.sum_le_sum (fun (j : Fin N) (_ : j ∈ Finset.univ) => hX j)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hX'
  have hZ' := Finset.sum_le_sum (fun (j : Fin N) (_ : j ∈ Finset.univ) => hZ j)
  rw [Finset.sum_add_distrib] at hZ'
  have hGe : G = (N:ℝ)*particleEnergy s (w 0) := groupEnergy_eq_normalized Npos _
  calc
    _ ≤ 2*(∑ j, ‖(w 0 j).1‖^2)+(4*t^2+2)*G := by linarith
    _ = _ := by rw [hGe]; ring

end KineticRiesz.Impl.LaneH.SlowUltra
