module
public import KineticRiesz.Ext.KRObs.Decoder
public import KineticRiesz.Ext.KRObs.TwoHaar
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal
namespace KRObs
open KineticRiesz KineticRiesz.LaneH
variable {d : ℕ}


@[fun_prop] theorem cont_joint (V : Bool) (I : Finset (Fin d)) (j : Fin d) :
    Continuous (joint V I j) := by
  have h := cont_kick V I
  unfold joint; fun_prop

theorem pole_center {q : Out d} (hp : pole q.1) : pole (center q).1 := by
  refine ⟨hp.1,?_⟩
  change tau (addX _ q.1) ≠ 0
  rw [tau_addX]; exact hp.2

theorem joint_lip (V : Bool) (I : Finset (Fin d)) (j : Fin d)
    {K : Set (Faces d)} (hK : IsCompact K) (hax : ∀ x ∈ K, axial x) :
    ∃ k, LipschitzOnWith k (decode V I)
      (joint V I j '' {x : Inp d | x.1.2 ∈ K ∧ ‖x.2‖ ≤ 1}) := by
  let R := fun z : Faces d × Noise d => center (joint V I j ((0,z.1),z.2))
  have hr : Continuous R := by unfold R; fun_prop
  let T := R '' (K ×ˢ closedBall (0:Noise d) 1)
  have hT : IsCompact T := (hK.prod (isCompact_closedBall _ _)).image hr
  have hs : ∀ q ∈ T, ContDiffAt ℝ 1 (decode V I) q := by
    rintro q ⟨x,hx,rfl⟩
    exact smooth_decode V I _ (pole_center (q := joint V I j ((0,x.1),x.2))
      (pole_kick V I (0,x.1) (hax _ hx.1) _))
  obtain ⟨L,hL⟩ := lip_compact hT hs
  have H : MapsTo center (joint V I j '' {x : Inp d | x.1.2 ∈ K ∧ ‖x.2‖ ≤ 1}) T := by
    rintro q ⟨x,hx,rfl⟩
    exact ⟨(x.1.2,x.2),⟨hx.1,by simpa using hx.2⟩,(joint_center V I j x.1 x.2).symm⟩
  refine ⟨1 + L*2, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [centered_decode V I x, centered_decode V I y]
  refine (dist_add_add_le _ _ _ _).trans ?_
  push_cast
  rw [add_mul,one_mul,mul_assoc]
  exact add_le_add (dist_origin _ _)
    ((hL.dist_le_mul _ (H hx) _ (H hy)).trans (mul_le_mul_of_nonneg_left (dist_center _ _) L.coe_nonneg))

def volN (d : ℕ) : Measure (Noise d) := Measure.pi (fun _ : Fin d => (volume : Measure ℝ))

instance : SigmaFinite (volN d) := by unfold volN; infer_instance
instance : (volN d).IsAddHaarMeasure := by unfold volN; infer_instance
instance : MeasurableAdd (Noise d) := ⟨fun _ => (continuous_const.add continuous_id).measurable,
  fun _ => (continuous_id.add continuous_const).measurable⟩

theorem out_haar : (volume : Measure (Duo d)).IsAddHaarMeasure := by
  have h : (volume : Measure (Phase d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Pos d)) (volume : Measure (Pos d))
  exact Measure.prod.instIsAddHaarMeasure (volume : Measure (Phase d)) (volume : Measure (Phase d))

theorem joint_bound (V : Bool) (I : Finset (Fin d)) {j : Fin d} (hj : j.val = d-1)
    {K : Set (Faces d)} (hK : IsCompact K) (hax : ∀ x ∈ K, axial x) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Set (Inp d), ∀ t : Set (Duo d),
      (∀ x ∈ S, x.1.2 ∈ K ∧ ‖x.2‖ ≤ 1) →
      (joint V I j '' S ⊆ t ×ˢ Ico 0 1) →
      (volume.prod (volN d)) S ≤ ENNReal.ofReal C * volume t := by
  obtain ⟨k,hk⟩ := joint_lip V I j hK hax
  have h1 := active_haar (d := d)
  have h2 := out_haar (d := d)
  have h3 : MeasurableAdd (Active d) := by infer_instance
  have h4 : MeasurableAdd (Duo d) := by infer_instance
  let A := (volume : Measure (Active d)).prod (volN d)
  let B := (volume : Measure (Duo d)).prod (volume : Measure ℝ)
  have : A.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have : B.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have he : finrank ℝ (Inp d) = finrank ℝ (Out d) := by
    simp [Inp, Out, Noise, Active, Duo, Phase, Pos, Module.finrank_prod,Module.finrank_pi_fintype]
    omega
  obtain ⟨C,hC,h⟩ := haar_two A B he k
  refine ⟨C,hC,?_⟩
  intro S t hs ht
  have hsub : S ⊆ decode V I '' (joint V I j '' S) := by
    intro x hx
    exact ⟨joint V I j x,⟨x,hx,rfl⟩,decode_kick V I x.1 (hax _ (hs x hx).1) x.2 hj⟩
  have hl := hk.mono (image_mono (show S ⊆ {x : Inp d | x.1.2 ∈ K ∧ ‖x.2‖ ≤ 1} from fun x hx => hs x hx))
  exact (measure_mono hsub).trans ((h _ _ hl).trans (mul_le_mul_right
    ((measure_mono ht).trans (by simp [B,Measure.prod_prod])) _))

end KRObs
