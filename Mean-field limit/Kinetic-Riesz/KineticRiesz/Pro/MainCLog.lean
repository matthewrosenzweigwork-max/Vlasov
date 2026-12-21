module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import KineticRiesz.Impl.LaneC.LemPairTime
public import KineticRiesz.Frozen.Shared.prodDensity
public import KineticRiesz.Frozen.Shared.logDerivAlong
public import KineticRiesz.Frozen.Shared.newtonField
public import KineticRiesz.Frozen.Shared.ustat

/-! Ordered-pair expansion of the material derivative of the product density. -/

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC

variable {d N : ℕ}

/-- Kernel contracted against the velocity score. -/
noncomputable def fluct (K : Pos d → Pos d) (f : Phase d → ℝ) (z y : Phase d) : ℝ :=
  fderiv ℝ f z (0, K (z.1-y.1) - vlasovForce K f z.1) / f z

noncomputable def meanField (K : Pos d → Pos d) (f : Phase d → ℝ) (Z : Config d N) : Config d N :=
  fun i => ((Z i).2, vlasovForce K f (Z i).1)

theorem fluct_sum (hN : 2 ≤ N) (K : Pos d → Pos d) (f : Phase d → ℝ) (Z : Config d N) :
    ustat (fluct K f) Z =
      ∑ i, fderiv ℝ f (Z i) ((newtonField K Z - meanField K f Z) i) / f (Z i) := by
  have h1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have h0 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr h1.ne'
  unfold ustat
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((N : ℝ) - 1)⁻¹ * (∑ j, if i ≠ j then fluct K f (Z i) (Z j) else 0) = _
  rw [← Finset.sum_filter, Finset.filter_ne]
  have e : (newtonField K Z - meanField K f Z) i = ((N : ℝ) - 1)⁻¹ •
      ∑ j ∈ Finset.univ.erase i, ((0 : Pos d), K ((Z i).1 - (Z j).1) -
        vlasovForce K f (Z i).1) := by
    ext1
    · simp [newtonField, pairField, meanField, Prod.fst_sum]
    change _ = ((N : ℝ) - 1)⁻¹ •
      (∑ j ∈ Finset.univ.erase i, ((0 : Pos d), K ((Z i).1 - (Z j).1) -
        vlasovForce K f (Z i).1)).2
    simp only [Pi.sub_apply, Prod.snd_sub, newtonField, pairField, meanField,
      Finset.filter_ne', Prod.snd_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_sub (by omega : 1 ≤ N),
      Nat.cast_one, inv_smul_smul₀ h0]
  rw [e, map_smul, map_sum, smul_eq_mul, mul_div_assoc, Finset.sum_div]
  rfl

variable {T : ℝ} {f : ℝ → Phase d → ℝ}

theorem spatial_product {t : ℝ} (hf : Differentiable ℝ (f t)) (Z U : Config d N)
    (h : DifferentiableAt ℝ (fun p : ℝ × Config d N => prodDensity (f p.1) p.2) (t,Z))
    (hne : prodDensity (f t) Z ≠ 0) :
    fderiv ℝ (fun p : ℝ × Config d N => prodDensity (f p.1) p.2) (t,Z) (0,U) /
      prodDensity (f t) Z = ∑ i, fderiv ℝ (f t) (Z i) (U i) / f t (Z i) := by
  have hd : HasDerivAt (fun r : ℝ => (t, Z + r • U)) (0,U) 0 := by
    simpa using HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) t)
      (((hasDerivAt_id' (0 : ℝ)).smul_const U).const_add Z)
  have hh := h.hasFDerivAt
  have hbase : ((fun r : ℝ => (t, Z + r • U)) 0) = (t,Z) := by simp
  rw [← hbase] at hh
  have hu := hh.comp_hasDerivAt (0 : ℝ) hd
  have hi (i : Fin N) : HasDerivAt (fun r : ℝ => f t (Z i + r • U i))
      (fderiv ℝ (f t) (Z i) (U i)) 0 := by
    have hv := ((hasDerivAt_id' (0 : ℝ)).smul_const (U i)).const_add (Z i)
    have hv' := (hf ((fun r : ℝ => Z i + r • U i) 0)).hasFDerivAt.comp_hasDerivAt 0 hv
    simpa [Function.comp_def] using hv'
  have hp := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hi i)
  have hh' := hu.unique hp
  simp only [zero_smul, add_zero, smul_eq_mul] at hh'
  rw [hh', Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hin := Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ _)
  rw [div_eq_div_iff hne hin, prodDensity, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  ring

variable {K : Pos d → Pos d} {w f₀ : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

theorem product_transport (hs : IsWeightedCharSol K w f₀ T f Φ)
    (hT : 0 < T) (htr : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, f t (Φ t z) = f 0 z)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hsur : Function.Surjective (Φ t))
    (Z : Config d N)
    (h : DifferentiableAt ℝ (fun p : ℝ × Config d N => prodDensity (f p.1) p.2) (t,Z)) :
    fderiv ℝ (fun p : ℝ × Config d N => prodDensity (f p.1) p.2) (t,Z)
      (1, meanField K (f t) Z) = 0 := by
  choose X hX using fun i => hsur (Z i)
  let γ : ℝ → Config d N := fun r i => Φ r (X i)
  have he : γ t = Z := funext hX
  have hd : HasDerivWithinAt γ (meanField K (f t) Z) (Icc 0 T) t := by
    rw [hasDerivWithinAt_pi]
    intro i
    simpa [hX, meanField, γ] using hs.flow_ode (X i) t ht
  have hh := h.hasFDerivAt
  have hbase : (fun r => (r, γ r)) t = (t,Z) := by simp [he]
  rw [← hbase] at hh
  have hp : HasDerivWithinAt (fun r => (r, γ r)) (1, meanField K (f t) Z) (Icc 0 T) t :=
    HasDerivWithinAt.prodMk (hasDerivWithinAt_id t _) hd
  have hc := hh.comp_hasDerivWithinAt t hp
  have hconst : HasDerivWithinAt
      ((fun p : ℝ × Config d N => prodDensity (f p.1) p.2) ∘ (fun r => (r, γ r)))
      0 (Icc 0 T) t := by
    refine (hasDerivWithinAt_const t _ (prodDensity (f 0) X)).congr ?_ ?_
    · intro r hr
      exact Finset.prod_congr (show (Finset.univ : Finset (Fin N)) = Finset.univ by rfl) fun i _ => htr r hr (X i)
    · exact Finset.prod_congr (show (Finset.univ : Finset (Fin N)) = Finset.univ by rfl) fun i _ => htr t ht (X i)
  have hu := uniqueDiffOn_Icc hT t ht
  simpa only [hbase] using (hc.derivWithin hu).symm.trans (hconst.derivWithin hu)

theorem log_product_eq (hs : IsWeightedCharSol K w f₀ T f Φ)
    (hT : 0 < T) (htr : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, f t (Φ t z) = f 0 z)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hsur : Function.Surjective (Φ t))
    (hN : 2 ≤ N) (Z : Config d N)
    (h : DifferentiableAt ℝ (fun p : ℝ × Config d N => prodDensity (f p.1) p.2) (t,Z))
    (hne : prodDensity (f t) Z ≠ 0) :
    logDerivAlong (newtonField K) (fun u => prodDensity (f u)) t Z =
      ustat (fluct K (f t)) Z := by
  have hp := product_transport hs hT htr ht hsur Z h
  rw [logDerivAlong, ite_eq_right hne, fluct_sum hN, ← spatial_product
      ((hs.regular t ht).1.differentiable (by simp)) _ _ h hne]
  have e : ((0 : ℝ), newtonField K Z - meanField K (f t) Z) =
      (1, newtonField K Z) - (1, meanField K (f t) Z) := by simp [Prod.mk_sub_mk]
  rw [e, map_sub, hp, sub_zero]

theorem abs_log_product_le (hs : IsWeightedCharSol K w f₀ T f Φ)
    (hT : 0 < T) (htr : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, f t (Φ t z) = f 0 z)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hsur : Function.Surjective (Φ t))
    (hN : 2 ≤ N) (Z : Config d N) :
    |logDerivAlong (newtonField K) (fun u => prodDensity (f u)) t Z| ≤
      |ustat (fluct K (f t)) Z| := by
  by_cases hne : prodDensity (f t) Z = 0
  · simp [logDerivAlong, hne]
  by_cases h : DifferentiableAt ℝ (fun p : ℝ × Config d N => prodDensity (f p.1) p.2) (t,Z)
  · rw [log_product_eq hs hT htr ht hsur hN Z h hne]
  simp [logDerivAlong, hne, fderiv_zero_of_not_differentiableAt h]

#print axioms abs_log_product_le
end KineticRiesz.Pro.MainC
