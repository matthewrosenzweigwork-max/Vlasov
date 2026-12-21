module
public import KineticRiesz.Ext.KRTraj.Pair
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Traj
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb
variable {d n : ℕ} {s lam h B R η c K ℓ A L : ℝ} {τ : Fin n → ℝ} {g : ℝ → Config d (2*n)}
local notation "J" => Fin (2*n)
local notation "P" => Pos d
local notation "Z" => Config d (2*n)
local notation "χ" => lam / (2*n : ℕ)

variable (H : Params d n s lam h B R η c K ℓ A L)
    (G : Free s lam h B R c ℓ τ g)
    {t u : ℝ} {X Y : Config d (2*n)}

open KineticRiesz.Impl.LaneG.Failure

variable {U V : ℝ} {q q' : Param d} {w w' : ℝ → Config d 2}

def coeff (s lam c : ℝ) := 1 + 3*err s lam c

include H in
theorem near_pos (hlh : ℓ ≤ h) (hU : 0 ≤ U) (hw : Pair s lam c ℓ U (2*n) q w)
    (i : Fin 2) (ht : |t| ≤ 2*h) :
    ‖(w t i).1 - t • pm i • sp q (decide (0 ≤ t))‖ ≤ coeff s lam c * U * h * loss s h ℓ := by
  rw [(hw.hasym t i).1,smul_comm t,←smul_sub,norm_smul,Real.norm_eq_abs,abs_pm,one_mul]
  by_cases h0 : 0 ≤ t
  · have hb := arc_poserr (x := fun u => (w u 0).1) (x' := fun _ => 0) (v := fun u => (w u 0).2) (v' := fun _ => 0) H.hs H.hlam H.hc H.hl hU hw.ap (zero_arc (d := d)) (by simpa using hw.hu)
      (by simpa using hw.hv 0) h0 H.hh hlh ((le_abs_self t).trans ht)
    simpa [h0,coeff] using hb
  · have h0' := le_of_not_ge h0
    have hb := arc_poserr (x := fun u => (w (-u) 0).1) (x' := fun _ => 0) (v := fun u => -(w (-u) 0).2) (v' := fun _ => 0) H.hs H.hlam H.hc H.hl hU hw.am (zero_arc (d := d)) (by simpa using hw.hu)
      (by simpa using hw.hv 0) (neg_nonneg.mpr h0') H.hh hlh ((neg_le_abs t).trans ht)
    simpa [h0,coeff,neg_smul] using hb

def origin (q : Fin n → Param d) (i : Fin n) := (q i).1.1
def boost (q : Fin n → Param d) (i : Fin n) := (q i).1.2
def shift (h : ℝ) (q : Fin n → Param d) (i : Fin n) := h*(q i).2.2
def reference (h : ℝ) (q : Fin n → Param d) (w : Fin n → ℝ → Config d 2) :=
  shifted (origin q) (boost q) w (shift h q)

variable {Q : Fin n → Param d} {W : Fin n → ℝ → Config d 2}

theorem ref_fst (a : Fin 2) (i : Fin n) :
    (reference h Q W t (finProdFinEquiv (a,i))).1 =
      (Q i).1.1 + (t-shift h Q i) • (Q i).1.2 + (W i (t-shift h Q i) a).1 := by
  rw [reference,shifted,grpOf_apply,grpConfig_fst]; rfl

theorem ref_snd (a : Fin 2) (i : Fin n) :
    (reference h Q W t (finProdFinEquiv (a,i))).2 =
      (Q i).1.2 + (W i (t-shift h Q i) a).2 := by
  rw [reference,shifted,grpOf_apply,grpConfig_snd]; rfl

structure Admissible (s lam h B R c ℓ U V : ℝ) (Q : Fin n → Param d)
    (W : Fin n → ℝ → Config d 2) : Prop where
  hlh : ℓ ≤ h
  hU : 0 ≤ U
  hV : 0 < V
  hnear : coeff s lam c * U * h * loss s h ℓ ≤ B
  hq : ∀ i, |(Q i).2.2| ≤ 1 / 4
  hC : ∀ i, ‖(Q i).1.1‖ + 2*h*V + 2*B ≤ R / 2
  hw : ∀ i, Pair s lam c ℓ U (2*n) (Q i) (W i)
  hv : ∀ i a o, ‖velocity (Q i) a o‖ ≤ V
  hs : ∀ i l, i ≠ l → compat h B V (Q i) (Q l)

variable (F : Admissible s lam h B R c ℓ U V Q W)
include H F

#print axioms near_pos

theorem valid_shift (i : Fin n) : |shift h Q i| ≤ h/3 := by
  rw [shift,abs_mul,abs_of_pos H.hh]
  linarith [mul_le_mul_of_nonneg_left (F.hq i) H.hh.le,H.hh]

theorem near_broken (a : Fin 2) (i : Fin n) (ht : t ∈ Icc (-h) h) :
    ‖(reference h Q W t (finProdFinEquiv (a,i))).1 - broken h (Q i) a t‖ ≤ B := by
  rw [ref_fst]
  have hu := shift_le (valid_shift H F) ht (finProdFinEquiv (a,i))
  rw [grpOf_apply] at hu
  have hm := near_pos H F.hlh F.hU (F.hw i) a hu
  simp only [sub_nonneg] at hm
  refine le_trans (Eq.le ?_) (hm.trans F.hnear)
  congr 1
  simp only [broken, velocity, shift, pm, sp, smul_add]
  abel

theorem reference_free : Free s lam h B R c ℓ (shift h Q) (reference h Q W) := by
  refine ⟨valid_shift H F, shifted_der (fun i => (F.hw i).horb), ?_, ?_, ?_⟩
  · intro t _ j k hk he
    obtain ⟨⟨a,i⟩,rfl⟩ := finProdFinEquiv.surjective j
    obtain ⟨⟨b,l⟩,rfl⟩ := finProdFinEquiv.surjective k
    rw [grpOf_apply,grpOf_apply] at he
    subst l
    have hn : a ≠ b := fun e => hk (by rw [e])
    rw [grpOf_apply,ref_fst,ref_fst,add_sub_add_left_eq_sub]
    set u := t-shift h Q i
    have hm := (F.hw i).hr u
    have hl : ‖(W i u 0).1 - -(W i u 0).1‖ = 2 * ‖(W i u 0).1‖ := by
      rw [sub_neg_eq_add,← two_smul ℝ,norm_smul]
      norm_num
    rw [((F.hw i).hasym u a).1, ((F.hw i).hasym u b).1]
    rcases fin_two_cases a with rfl|rfl <;> rcases fin_two_cases b with rfl|rfl
    · exact (hn rfl).elim
    · simp only [pm, ite_eq_left, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),one_smul,neg_one_smul]
      linarith
    · simp only [pm, ite_eq_left, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),one_smul,neg_one_smul]
      rw [norm_sub_rev]
      linarith
    · exact (hn rfl).elim

  · intro t ht j k hjk
    obtain ⟨⟨a,i⟩,rfl⟩ := finProdFinEquiv.surjective j
    obtain ⟨⟨b,l⟩,rfl⟩ := finProdFinEquiv.surjective k
    rw [grpOf_apply,grpOf_apply] at hjk
    have hsep := compat_separation F.hV H.hB (F.hs i l hjk) a b (F.hv i a) (F.hv l b) ht
    have hi := near_broken H F a i ht
    have hj := near_broken H F b l ht
    let X := (reference h Q W t (finProdFinEquiv (a,i))).1
    let Y := (reference h Q W t (finProdFinEquiv (b,l))).1
    let x := broken h (Q i) a t
    let y := broken h (Q l) b t
    linarith [norm_sub_le_norm_sub_add_norm_sub x X y, norm_sub_le_norm_sub_add_norm_sub X Y y,
      norm_sub_rev x X, H.hB]
  · intro t ht j
    obtain ⟨⟨a,i⟩,rfl⟩ := finProdFinEquiv.surjective j
    have hi := near_broken H F a i ht
    have hu := shift_le (valid_shift H F) ht (finProdFinEquiv (a,i))
    rw [grpOf_apply, shift] at hu
    have hb : ‖broken h (Q i) a t‖ ≤ ‖(Q i).1.1‖ + 2*h*V := by
      unfold broken
      refine (norm_add_le _ _).trans (by rw [norm_smul,Real.norm_eq_abs]; exact add_le_add_right (mul_le_mul hu (F.hv i a _) (norm_nonneg _) (by linarith [H.hh])) _)
    linarith [F.hC i,norm_le_norm_sub_add (reference h Q W t (finProdFinEquiv (a,i))).1 (broken h (Q i) a t)]

theorem uncut :
    ∃ x, Motion s lam h B R c K ℓ A (shift h Q) (reference h Q W) x :=
  exists_motion H (reference_free H F)

#print axioms uncut

