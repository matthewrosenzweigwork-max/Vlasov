module

public import KineticRiesz.Ext.ICProof.Statement
public import KineticRiesz.Impl.LaneE.X5b
public import KineticRiesz.Impl.LaneI.X7gIC4Aux
public import KineticRiesz.Impl.LaneI.X7gIC3a
public import KineticRiesz.Impl.LaneI.X7gPsdDet
public import KineticRiesz.Impl.LaneI.X7gIC5Int

/-!
# IC.4 application test

Use the exact IC.1 statement on the time-cutoff Serre field. The estimates use
IC.3a/b, GP.3, and the staged kinetic determinant lower bound.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.IC.Applications

open MeasureTheory Metric Set KineticRiesz KineticRiesz.Impl.LaneI
open X7gIC2 X7gIC3 X7gIC3Meas X7gIC3Flow X7gIC4Aux X7gPsdDet
open scoped ENNReal

theorem serreField_support {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < d)
    {f₀ : Phase d → ℝ} (hf0 : ∀ z, 0 ≤ f₀ z) (hc₀ : HasCompactSupport f₀)
    {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) :
    (∀ i j, Integrable (fun p => serreField s f b p i j)) ∧ HasCompactSupport (serreField s f b) := by
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  obtain ⟨R, C, -, hC0, hnn, hsupp, hbd, -⟩ := flow_facts hs hf0 hc₀ hb hf hΦ
  have hK : IsCompact (Icc (0 : ℝ) b ×ˢ closedBall (0 : Pos d) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hzero : ∀ p ∉ Icc (0 : ℝ) b ×ˢ closedBall (0 : Pos d) R, serreField s f b p = 0 := by
    intro p hp
    by_cases ht : p.1 ∈ Ioo (0 : ℝ) b
    · have htr := Ioo_subset_Icc_self ht
      have hx : R < ‖p.2‖ := lt_of_not_ge (fun h => hp ⟨htr, mem_closedBall_zero_iff.mpr h⟩)
      ext i j
      rw [serreField, ite_eq_left ht]
      exact slice_zero (hsupp p.1 htr) hx i j
    · simp [serreField, ht]
  refine ⟨fun i j => ?_, HasCompactSupport.intro hK hzero⟩
  refine X7gIC5Int.integrable_of_cs ?_ hK (fun p hp => by rw [hzero p hp]; rfl)
    (B := Kb (d := d) s R C) ?_
  · let F := fun p : ℝ × Phase d => f (projIcc 0 b hb.le p.1 : ℝ) p.2
    have hFc : Continuous F := continuous_ext_f hb hf
    have hmeas : Measurable (fun p : ℝ × Pos d => if p.1 ∈ Ioo 0 b then
        phaseMat (fun v => F (p.1, (p.2,v))) i j +
        padSpatial (serreStress s (spatialDensity (fun w => F (p.1,w))) p.2) i j else 0) :=
      Measurable.ite (measurable_fst measurableSet_Ioo)
        ((measurable_phase_entry hFc i j).add
          (measurable_pad_entry (fun k l => measurable_stress_entry s hFc k l) i j))
        measurable_const
    convert hmeas using 1
    funext p
    by_cases ht : p.1 ∈ Ioo 0 b
    · simp only [serreField, ht, ↓reduceIte, F, projIcc_of_mem _ (Ioo_subset_Icc_self ht),
        Matrix.add_apply]
    · simp [serreField, ht]
  · intro p hp
    by_cases ht : p.1 ∈ Ioo 0 b
    · rw [serreField, ite_eq_left ht]
      exact slice_bound hs0 hsd
        (KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice hp.1 hf'.smooth) (hnn p.1 hp.1)
        (hsupp p.1 hp.1) (hbd p.1 hp.1) p.2 i j
    · simpa [serreField, ht] using Kb_nonneg (d := d) (s := s) (R := R) hC0

#print axioms serreField_support

theorem serre_spacetime_bound (hIC : Crosswalk.IC1Probe.serreIC1Stmt) : (∀ {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < d) (B E : ℝ),
    ∃ C : ℝ, ∀ {f₀ : Phase d → ℝ} (hp : IsProbDensity f₀) (hc₀ : HasCompactSupport f₀)
      (hB : ∀ z, f₀ z ≤ B)
      (hE : (∫ z, ‖z.2‖ ^ 2 * f₀ z) + ∫ q : Phase d × Phase d,
        rieszPotential s (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2) ≤ E)
      {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f),
      ∫⁻ p in Set.Ioo (0 : ℝ) b ×ˢ (Set.univ : Set (Pos d)),
        ENNReal.ofReal (spatialDensity (f p.1) p.2 ^ (((d : ℝ) + 3) / d)) ≤ ENNReal.ofReal C) := by
  intro d s hs0 hsd B E
  have hd : 1 ≤ d := by exact_mod_cast (show (1 : ℝ) ≤ d by linarith)
  obtain ⟨C, _, hC⟩ := hIC hd
  obtain ⟨D, hD, hdet⟩ := rho_pow_le hd
  let M : ℝ := 2 + (d : ℝ) + E
  refine ⟨D * B ^ (2 / (d : ℝ)) * (C * M ^ (1 + 1 / (d : ℝ))), ?_⟩
  intro f₀ hp hc₀ hB hE b hb f hf
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  obtain ⟨hf0, _, hmass⟩ := hp
  have hB0 : 0 ≤ B := (hf0 0).trans (hB 0)
  obtain ⟨Φ, hΦ⟩ := KineticRiesz.Impl.LaneE.X5b.exists_charFlow hs hb hf
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  obtain ⟨hi, hspt⟩ := serreField_support hs0 hsd hf0 hc₀ hb hf hΦ
  obtain ⟨R, _, hslice⟩ := slice_facts hs hf0 hc₀ hb hf hΦ
  have hsup := flow_sup_le hs hb hf hΦ hB
  have hpoint : ∀ p : ℝ × Pos d, p.1 ∈ Ioo 0 b →
      (serreField s f b p).PosSemidef ∧
      spatialDensity (f p.1) p.2 ^ (((d : ℝ) + 3) / d) ≤
        D * B ^ (2 / (d : ℝ)) * (serreField s f b p).det ^ (1 / (d : ℝ)) := by
    intro p ht
    have ht' := Ioo_subset_Icc_self ht
    obtain ⟨hfc, hnn, hR, -⟩ := hslice p.1 ht'
    have hfs := KineticRiesz.Impl.LaneD.SpatialDecay.contDiff_slice ht' hf'.smooth
    obtain ⟨hρ1, hρc⟩ := rho_facts hfs hnn hR (hsup p.1 ht')
    have hρ0 : ∀ x, 0 ≤ spatialDensity (f p.1) x :=
      fun x => integral_nonneg (fun v => hnn (x,v))
    have hS := (serreStress_props hs0 hsd hρ0 hρ1 hρc).1 p.2
    have hc : Continuous (fun v => f p.1 (p.2,v)) :=
      hfc.comp (continuous_const.prodMk continuous_id)
    have hcs := X7gIC3Slice.slice_vanish hR p.2
    have h1 : Integrable (fun v => f p.1 (p.2,v)) := hc.integrable_of_hasCompactSupport hcs
    have h2 : Integrable (fun v : Pos d => ‖v‖ ^ 2 * f p.1 (p.2,v)) :=
      ((continuous_id.norm.pow 2).mul hc).integrable_of_hasCompactSupport hcs.mul_left
    have h0 : ∀ v, 0 ≤ f p.1 (p.2,v) := fun v => hnn _
    rw [serreField, ite_eq_left ht]
    exact ⟨(phaseMat_posSemidef h0 h1 h2).add (padSpatial_posSemidef hS),
      hdet B _ _ hS h0 (fun v => hsup p.1 ht' _) h1 h2⟩
  have hpsd : ∀ p, (serreField s f b p).PosSemidef := by
    intro p
    by_cases ht : p.1 ∈ Ioo 0 b
    · exact (hpoint p ht).1
    · simp only [serreField, ht, ↓reduceIte]
      exact Matrix.PosSemidef.zero
  have hIC4 : ∫⁻ p, ENNReal.ofReal ((serreField s f b p).det ^ ((1 : ℝ) / d)) ≤
      ENNReal.ofReal (C * M ^ (1 + (1 : ℝ) / d)) := by
    refine hC (serreField s f b) M hi hspt hpsd ?_
    intro Ψ K hΨ hΨc hK
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 0)
    have hΨ1 : ∀ i, ContDiff ℝ 1 (fun p => Ψ p i) := fun i => (hΨ i).of_le (by simp)
    rw [slab_identity hs0 hsd hf0 hc₀ hb hf hΦ hb le_rfl hΨ1 hΨc]
    have hvar : ∀ t ∈ Icc (0 : ℝ) b,
        |∫ x, ∑ i, phaseMat (fun v => f t (x,v)) 0 i * Ψ (t,x) i| ≤ K * (M / 2) := by
      intro t ht
      obtain ⟨hfc, hnn, hR, hm⟩ := hslice t ht
      have hΨu : ∀ i, Continuous (fun x => Ψ (t,x) i) := fun i =>
        (hΨ i).continuous.comp (continuous_const.prodMk continuous_id)
      refine (boundary_var hfc hnn hR hΨu (fun x => hK (t,x))).trans
        (mul_le_mul_of_nonneg_left ?_ hK0)
      rw [hm, hmass]
      unfold M
      linarith [kinetic_real_le hs0 hsd hf0 hc₀ hb hf hΦ hE ht]
    refine (abs_sub _ _).trans ((add_le_add (hvar b ⟨hb.le, le_rfl⟩)
      (hvar 0 ⟨le_rfl, hb.le⟩)).trans ?_)
    exact le_of_eq (by ring)
  have hDB : 0 ≤ D * B ^ (2 / (d : ℝ)) := mul_nonneg hD.le (Real.rpow_nonneg hB0 _)
  let G := fun p => ENNReal.ofReal ((serreField s f b p).det ^ ((1 : ℝ) / d))
  refine le_trans (b := ∫⁻ p in Ioo (0 : ℝ) b ×ˢ (univ : Set (Pos d)),
      ENNReal.ofReal (D * B ^ (2 / (d : ℝ))) * G p) ?_ ?_
  · refine setLIntegral_mono' (measurableSet_Ioo.prod MeasurableSet.univ) fun p hp => ?_
    unfold G
    rw [← ENNReal.ofReal_mul hDB]
    exact ENNReal.ofReal_le_ofReal (hpoint p hp.1).2
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hDB]
    exact mul_le_mul_right (setLIntegral_le_lintegral _ _ |>.trans hIC4) _

#print axioms serre_spacetime_bound

end KineticRiesz.Pro.IC.Applications
