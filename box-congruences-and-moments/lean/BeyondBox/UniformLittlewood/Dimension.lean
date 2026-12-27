module

public import BeyondBox.UniformLittlewood.Paths
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import BeyondBox.UniformLittlewood.SparseCost

/-!
# C10. Full Hausdorff dimension of the sparse-height lower bound
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.UniformLittlewood

section Inverse

open scoped ENNReal NNReal
open Real

variable {A : Schedule} {u : Node A} {x x' : Input} {y y' : ℝ}

/-- A finite number of equal initial digits contributes a vanishing remainder. -/
theorem Follows.control (h : Follows u x y) (h' : Follows u x' y') (m : ℕ) :
    |(x:ℝ)-x'| ≤ 8 * (2^u.n * |y-y'|)^A.s + (1/2)^m := by
  induction m generalizing x x' u with
  | zero =>
    rw [pow_zero]
    have hh : |(x:ℝ)-x'| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [x.property.1,x.property.2,x'.property.1,x'.property.2]
    exact hh.trans (le_add_of_nonneg_left (by positivity))
  | succ m ih =>
    rcases lt_trichotomy (digit u.radix x) (digit u.radix x') with hi | hi | hi
    · exact (h.apart h' hi).trans (le_add_of_nonneg_right (by positivity))
    · have hn : u.next x = u.next x' := by unfold Node.next; congr 1
      have hh := h'.next
      rw [← hn] at hh
      have hp := ih h.next hh
      have hr : 2 ≤ (u.radix:ℝ) := by exact_mod_cast u.radix_two
      have ht : ((2:ℝ)^(A.L u.n))^A.s ≤ (u.radix:ℝ) := by
        simpa only [Node.radix, Nat.cast_pow,Nat.cast_ofNat] using A.ample u.n u.late
      have hm := mul_le_mul_of_nonneg_right ht
        (by positivity : (0:ℝ) ≤ (2^u.n * |y-y'|)^A.s)
      have hw := mul_le_mul_of_nonneg_right hr
        (by positivity : (0:ℝ) ≤ (1/2)^(m+1))
      apply le_of_mul_le_mul_left _ (by linarith : 0 < (u.radix:ℝ))
      rw [abs_mul_digit hi]
      change _ ≤ 8 * ((2:ℝ)^(u.n+A.L u.n) * |y-y'|)^A.s + (1/2)^m at hp
      rw [pow_add,mul_comm ((2:ℝ)^u.n),mul_assoc,Real.mul_rpow
        (by positivity) (by positivity)] at hp
      refine hp.trans ?_
      rw [pow_succ] at hw ⊢
      linarith
    · rw [abs_sub_comm (x:ℝ), abs_sub_comm y]
      exact (h'.apart h hi).trans (le_add_of_nonneg_right (by positivity))

theorem Follows.holder (h : Follows u x y) (h' : Follows u x' y') :
    |(x:ℝ)-x'| ≤ 8 * (2^u.n)^A.s * |y-y'|^A.s := by
  rw [mul_assoc,← Real.mul_rpow (by positivity) (by positivity)]
  by_contra! hn
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hn)
    (by norm_num : (1:ℝ)/2 < 1)
  linarith [h.control h' m]

def code (u : Node A) (x : Input) : ℝ := Classical.choose (follows_exists u x)

theorem code_follows (u : Node A) (x : Input) : Follows u x (code u x) :=
  Classical.choose_spec (follows_exists u x)

theorem code_injective (u : Node A) : Function.Injective (code u) := by
  intro x x' he
  have hh := (code_follows u x).holder (code_follows u x')
  rw [he,sub_self,abs_zero,Real.zero_rpow A.pos.ne',mul_zero] at hh
  exact Subtype.ext (sub_eq_zero.mp (abs_nonpos_iff.mp hh))

instance : Nonempty Input := ⟨⟨0,le_rfl,zero_lt_one⟩⟩

def decode (u : Node A) (y : ℝ) : ℝ := (Function.invFun (code u) y : Input).val

theorem decode_code (u : Node A) (x : Input) : decode u (code u x) = (x:ℝ) :=
  congrArg Subtype.val (Function.leftInverse_invFun (code_injective u) x)

theorem decode_image (u : Node A) : decode u '' Set.range (code u) = Set.Ico (0:ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨_,⟨w,rfl⟩,rfl⟩
    rw [decode_code]
    exact w.property
  · intro hx
    exact ⟨_,⟨⟨x,hx⟩,rfl⟩,decode_code _ _⟩

theorem decode_holder (u : Node A) :
    HolderOnWith ⟨8 * ((2:ℝ)^u.n)^A.s,by positivity⟩ ⟨A.s,A.pos.le⟩ (decode u)
      (Set.range (code u)) := by
  rintro _ ⟨x,rfl⟩ _ ⟨x',rfl⟩
  rw [decode_code,decode_code,edist_dist,edist_dist,Real.dist_eq,Real.dist_eq]
  let C : ℝ≥0 := ⟨8*((2:ℝ)^u.n)^A.s,by positivity⟩
  have he := ENNReal.ofReal_le_ofReal ((code_follows u x).holder (code_follows u x'))
  have hc : ENNReal.ofReal (8*((2:ℝ)^u.n)^A.s) = (C:ℝ≥0∞) :=
    ENNReal.ofReal_coe_nnreal (p := C)
  rw [ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) A.pos.le,hc] at he
  exact he

end Inverse

section Dimension

open Real Filter
open scoped ENNReal NNReal

theorem code_dimension {A : Schedule} (u : Node A) :
    A.s ≤ (dimH (Set.range (code u))).toReal := by
  have hh : dimH (Set.Ico (0:ℝ) 1) = 1 := by
    rw [Real.dimH_of_nonempty_interior,Module.finrank_self,Nat.cast_one]
    rw [interior_Ico]
    exact Set.nonempty_Ioo.mpr zero_lt_one
  let r : ℝ≥0 := ⟨A.s,A.pos.le⟩
  have hp : 0 < r := A.pos
  have h := (decode_holder u).dimH_image_le hp
  rw [decode_image,hh,ENNReal.le_div_iff_mul_le,one_mul] at h
  · have hr : (r:ℝ≥0∞) ≤ dimH (Set.range (code u)) := h
    have hh' := ENNReal.toReal_mono (Real.dimH_ne_top _) hr
    rw [ENNReal.coe_toReal] at hh'
    exact hh'
  · exact Or.inl (mt ENNReal.coe_eq_zero.mp hp.ne')
  · exact Or.inl ENNReal.coe_ne_top

private theorem width_ample {s : ℝ} (hs : s < 1) (d : ℕ) :
    ∃ M : ℕ, ∀ n ≥ M, ((2:ℝ)^(width d n)) ^ s ≤ 2^(width d n - 2) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2/(1-s))
  refine ⟨2^m,fun n hn => ?_⟩
  have hm' : m ≤ width d n := by
    have h := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
    unfold width
    nlinarith
  have hh := (div_lt_iff₀ (by linarith : 0 < 1-s)).mp
    (hm.trans_le (Nat.cast_le.mpr hm'))
  rw [← rpow_natCast_mul (by norm_num), ← rpow_natCast (2:ℝ) (width d n - 2)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_sub (by have := width_large d n; omega)]
  push_cast
  linarith

/-- Any sufficiently small cell can be used to begin the coding. -/
theorem cell_fits {a b : ℝ} (hab : a < b) :
    ∃ K : ℕ, ∀ n ≥ K, ∃ z : ℝ, tile n z ⊆ Set.Ioo a b := by
  obtain ⟨K,hK⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < (b-a)/2)
    (by norm_num : (1:ℝ)/2 < 1)
  refine ⟨K,fun n hn => ⟨2^n*((a+b)/2),?_⟩⟩
  have hh := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) hn).trans_lt hK
  rw [one_div,inv_pow,inv_lt_iff_one_lt_mul₀ (by positivity)] at hh
  rintro x ⟨hx,hx'⟩
  constructor <;> apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^n) <;>
    nlinarith [mul_lt_mul_of_pos_left hab (by positivity : (0:ℝ) < 2^n)]

def Slow (S : Finset ℕ) (x : ℝ) : Prop :=
  ∀ᶠ j : ℕ in atTop,
    slowConstant (S.card-1) / (log (stageHeight j)^(S.card-1) * log (log (stageHeight j)))
      ≤ U S (stageHeight j) x 0

/-- Every interval contains a full-dimensional set satisfying the lower bound
at all sufficiently late heights `2^(3^j)`. -/
theorem sparseHeights (S : Finset ℕ) (hS : 2 ≤ S.card) (hp : ∀ p ∈ S, Nat.Prime p)
    {a b : ℝ} (hab : a < b) :
    dimH {x ∈ Set.Ioo a b | Slow S x} = 1 := by
  let E := {x ∈ Set.Ioo a b | Slow S x}
  have hupper := (dimH_mono (Set.subset_univ E)).trans_eq Real.dimH_univ
  refine hupper.antisymm ?_
  by_contra! h
  change dimH E < 1 at h
  have hd : (dimH E).toReal < 1 := by
    simpa using ENNReal.toReal_strict_mono (by simp) h
  obtain ⟨s,hs,hs'⟩ := exists_between hd
  obtain ⟨p,hp'⟩ := card_pos.mp (by omega : 0 < S.card)
  let d := S.card - 1
  obtain ⟨M,hM⟩ := width_ample hs' d
  obtain ⟨K,hK⟩ := cell_fits hab
  let N := max (8*(d+4)) (max M K)
  obtain ⟨z,hz⟩ := hK N (by unfold N; omega)
  let A : Schedule :=
    { P := forbidden S p
      L := width d
      start := N
      s := s
      pos := ENNReal.toReal_nonneg.trans_lt hs
      small := hs'
      mono := width_mono d
      large := fun n _ => (by omega : 3 ≤ 8).trans (width_large d n)
      ample := fun n hn => hM n (by unfold N at hn; omega)
      sparse := fun _ hn => forbidden_scarce hp' (hp _ hp').pos ((le_max_left _ _).trans hn) }
  let u : Node A := ⟨N,z,∅,le_rfl,by simp [rejected]⟩
  have he : Set.range (code u) ⊆ E := by
    rintro _ ⟨x,rfl⟩
    have hx := code_follows u x
    exact ⟨hz hx.here,stage_eventually hp' hx.misses⟩
  exact hs.not_ge ((code_dimension u).trans
    (ENNReal.toReal_mono (Real.dimH_ne_top E) (dimH_mono he)))

end Dimension

end BeyondBox.UniformLittlewood
