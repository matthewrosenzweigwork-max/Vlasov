module
public import KineticRiesz.Ext.KRRec.Code

set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Recovery
variable {d N : ℕ}

variable {a b δ : ℝ} {K : ℕ}

def sample (a b : ℝ) (c : ℝ → ℝ) (k : ℕ) : ℝ := by
  classical
  exact if h : ∃ t ∈ Icc a b, c t = k then h.choose else a

lemma sample_spec {t : ℝ} (ht : t ∈ Icc a b) {c : ℝ → ℝ} (hc : ContinuousOn c (Icc a b))
    (hs : StrictMonoOn c (Icc a b)) (h₀ : c a = 0) (hk : c b < K) :
    ∃ k : Fin K, sample a b c k ∈ Icc a t ∧ c t - c (sample a b c k) ≤ 1 := by
  have hc0 : 0 ≤ c t := h₀ ▸ hs.monotoneOn (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  have htk := (hs.monotoneOn ht (right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2).trans_lt hk
  refine ⟨⟨⌊c t⌋₊,(Nat.floor_lt hc0).mpr htk⟩, ?_⟩
  have hm : ((⌊c t⌋₊ : ℕ):ℝ) ∈ Icc (c a) (c t) := ⟨h₀.symm ▸ Nat.cast_nonneg _, Nat.floor_le hc0⟩
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc ht.1 (hc.mono (Icc_subset_Icc_right ht.2)) hm
  have hub := Icc_subset_Icc_right ht.2 hu
  have hx : ∃ v ∈ Icc a b, c v = ↑⌊c t⌋₊ := ⟨u,hub,he⟩
  simp only [sample,dif_pos hx]
  rw [hs.injOn hx.choose_spec.1 hub (hx.choose_spec.2.trans he.symm), he]
  exact ⟨hu, by linarith [Nat.lt_floor_add_one (c t)]⟩

abbrev Codes (N d K : ℕ) := Fin N → Fin K → VecCode d × VecCode d

def encode (a b δ : ℝ) (c : Fin N → ℝ → ℝ) (Z : ℝ → Config d N) (K : ℕ) :
    Codes N d K := fun i k =>
  let v := Z (sample a b (c i) k) i
  (vecCode δ v.1,vecCode δ v.2)


lemma first_exit {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b)) {m : ℝ} (ha : f a < m)
    (hj : ∀ t ∈ Icc a b, (∀ u ∈ Icc a t, f u ≤ m) → f t < m) :
    ∀ t ∈ Icc a b, f t < m := by
  intro v hv
  by_contra! h
  have hne : (Icc a b ∩ f ⁻¹' {m}).Nonempty := by
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc hv.1 (hc.mono (Icc_subset_Icc_right hv.2))
      (show m ∈ Icc (f a) (f v) from ⟨ha.le,h⟩)
    exact ⟨u,Icc_subset_Icc_right hv.2 hu,he⟩
  have hcomp : IsCompact (Icc a b ∩ f ⁻¹' {m}) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  obtain ⟨t, ⟨ht, (he : f t = m)⟩, hmin⟩ := hcomp.exists_isLeast hne
  apply (hj t ht _).ne he
  intro u hu
  by_contra! hgt
  obtain ⟨w,hw,hew⟩ := intermediate_value_Icc hu.1 (hc.mono (Icc_subset_Icc_right
    (hu.2.trans ht.2))) (show m ∈ Icc (f a) (f u) from ⟨ha.le,hgt.le⟩)
  have htw := hmin (show w ∈ Icc a b ∩ f ⁻¹' {m} from
    ⟨⟨hw.1,hw.2.trans (hu.2.trans ht.2)⟩,hew⟩)
  have hut := le_antisymm hu.2 (htw.trans hw.2)
  exact hgt.ne (hut ▸ he.symm)

lemma decode (hd : 0 < d) (hp : 0 < δ) {Z W : ℝ → Config d N}
    (hz : ContinuousOn (fun t => Z t - W t) (Icc a b))
    (ha : ‖Z a - W a‖ ≤ δ)
    (c c' : Fin N → ℝ → ℝ)
    (hs : ∀ i, StrictMonoOn (c i) (Icc a b))
    (h₀ : ∀ i, c i a = 0) (hk : ∀ i, c i b < K)
    (hc : ∀ i t, HasDerivAt (c i) (c' i t) t)
    (D : Fin N → ℝ → Phase d)
    (hD : ∀ i t, t ∈ Ico a b →
      HasDerivWithinAt (fun u => Z u i - W u i) (D i t) (Ici t) t)
    (hbound : ∀ i t, t ∈ Ico a b → ‖Z t - W t‖ ≤ 4 * δ → ‖D i t‖ ≤ δ * c' i t)
    (he : encode a b δ c Z K = encode a b δ c W K) :
    ∀ t ∈ Icc a b, ‖Z t - W t‖ < 4 * δ := by
  apply first_exit hz.norm (ha.trans_lt (by linarith))
  intro t ht hbefore
  refine (pi_norm_lt_iff (by positivity : 0 < 4*δ)).mpr fun i => ?_
  have hc' : Continuous (c i) := continuous_iff_continuousAt.mpr fun x =>
    (hc i x).continuousAt
  obtain ⟨k,hm,hsmall⟩ := sample_spec ht hc'.continuousOn (hs i) (h₀ i) (hk i)
  let u := sample a b (c i) k
  have hu : u ∈ Icc a t := hm
  have hn : ‖Z u i - W u i‖ ≤ 4 * δ :=
    (norm_le_pi_norm (Z u - W u) i).trans (hbefore u hu)
  have hstart : ‖Z u i - W u i‖ ≤ δ := by
    rw [Prod.norm_def]
    have he' := congrFun (congrFun he i) k
    exact max_le (vecCode_near hd hp ((norm_fst_le _).trans hn) (congrArg Prod.fst he'))
      (vecCode_near hd hp ((norm_snd_le _).trans hn) (congrArg Prod.snd he'))
  let B := fun v => δ + δ * (c i v - c i u)
  have hsub : Ico u t ⊆ Ico a b := Ico_subset_Ico hu.1 ht.2
  have hvec : ContinuousOn (fun v => Z v i - W v i) (Icc u t) :=
    ((continuous_apply i).comp_continuousOn hz).mono (Icc_subset_Icc hu.1 ht.2)
  have hh : ‖Z t i - W t i‖ ≤ B t := by
    apply image_norm_le_of_norm_deriv_right_le_deriv_boundary hvec
      (fun v hv => hD i v (hsub hv)) (by simpa [B] using hstart)
      (B' := fun v => δ * c' i v)
      (fun v => (((hc i v).sub_const _).const_mul _).const_add _)
    · intro v hv
      exact hbound i v (hsub hv) (hbefore v ⟨(hsub hv).1,hv.2.le⟩)
    · exact right_mem_Icc.mpr hu.2
  have haux : c i t - c i u ≤ 1 := hsmall
  exact hh.trans_lt (by dsimp [B]; nlinarith)

end KineticRiesz.Pro.Round.Recovery
