module

public import BeyondBox.HyperTranslate.RowCount
public import BeyondBox.HyperTranslate.Spacing
public import BeyondBox.HyperTranslate.Period

/-!
# Orthogonality after restricting to one exact gcd
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open Pairs.Size (segmentN segment_card)
open Pairs.Targets (char progression addition at_zero progression_zero)
open HyperCompletion

variable {a : ℤ} {q Q g w : ℕ} [NeZero Q]

omit [NeZero Q] in
theorem reduced_entry (hg : 0 < g) (hfull : Q*g = q)
    (ha : IsCoprime a (Q:ℤ)) (hw : w.Coprime Q) (r y v : ℕ) :
    Pairs.Hyperbola.congr a (g*r : ℕ) q (g*w,y+v) ↔
      (y:ZMod Q)+(v:ZMod Q) = (r:ZMod Q) * inverse a w := by
  have he : a * ((g*w:ℕ):ℤ) * ((y+v:ℕ):ℤ) - ((g*r:ℕ):ℤ) =
      g * (a*w*((y+v:ℕ):ℤ)-r) := by push_cast; ring
  have hq : (q:ℤ) = (g:ℤ)*Q := by rw [← hfull, Nat.cast_mul, mul_comm]
  have hu := (multiplier_unit ha).mul ((ZMod.isUnit_iff_coprime _ _).mpr hw)
  have hv : (a:ZMod Q) * (w:ZMod Q) * ((r:ZMod Q) * inverse a w) = (r:ZMod Q) := by
    rw [mul_left_comm, inverse_eq ha hw, mul_one]
  unfold Pairs.Hyperbola.congr
  rw [he,hq,mul_dvd_mul_iff_left (by positivity : (g:ℤ) ≠ 0),
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_mul,
    Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, sub_eq_zero]
  exact ⟨fun h => hu.mul_left_cancel (h.trans hv.symm), fun h => by rw [h,hv]⟩

theorem delta_character (x : ZMod Q) :
    (if x = 0 then (1:ℂ) else 0) = (∑ k : ZMod Q, char (k*x))/Q := by
  simp_rw [mul_comm _ x]
  rw [orthogonal]
  split <;> simp [NeZero.ne (Q:ℂ)]

theorem entry_character (hg : 0 < g) (hfull : Q*g = q)
    (ha : IsCoprime a (Q:ℤ)) (hw : w.Coprime Q) (H K y : ℕ) :
    (entry a q H K y (g*w):ℂ) =
      (∑ k : ZMod Q, progression k H *
        (∑ r ∈ segmentN (K/g), char (-(k*(r:ZMod Q) * inverse a w))) * char (k*(y:ZMod Q))) / Q := by
  have hd : g ∣ q := ⟨Q, by rw [← hfull, mul_comm]⟩
  rw [entry_filter a _ _ _ _ _ g hd (dvd_mul_right _ _), sum_multiples hg]
  simp only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero, reduced_entry hg hfull ha hw]
  have he (r v : ℕ) :
      (if (y:ZMod Q)+(v:ZMod Q) = (r:ZMod Q) * inverse a w then (1:ℂ) else 0) =
      (∑ k : ZMod Q, char (k*(v:ZMod Q)) * char (-(k*(r:ZMod Q) * inverse a w)) * char (k*(y:ZMod Q)))/Q := by
    have heq : ((y:ZMod Q)+(v:ZMod Q) = (r:ZMod Q) * inverse a w) ↔
        (y:ZMod Q)+(v:ZMod Q)-(r:ZMod Q) * inverse a w = 0 := sub_eq_zero.symm
    simp only [heq, delta_character]
    congr 1
    exact sum_congr rfl fun k _ => by rw [← addition, ← addition]; congr 1; ring
  simp only [he, ← sum_div]
  congr 1
  simp_rw [sum_comm (s:=segmentN H) (t:=(univ : Finset (ZMod Q)))]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [progression, ← sum_mul, ← mul_sum]

def classAvg (a : ℤ) (q x y U H K g : ℕ) :=
  (∑ w ∈ unitsIn (q/g) x U g, entry a q H K y (g*w)) / K

def classMean (q x U H K g : ℕ) :=
  (unitsIn (q/g) x U g).card * (H:ℝ) * g * (K/g:ℕ) / (K*q)

def centered (a : ℤ) (q x y U H K g : ℕ) :=
  classAvg a q x y U H K g - classMean q x U H K g

theorem class_expansion (hg : 0 < g) (hfull : Q*g = q)
    (ha : IsCoprime a (Q:ℤ)) (x U H K y : ℕ) :
    (classAvg a q x y U H K g:ℂ) =
      ∑ k : ZMod Q, rowCoeff a x U H K g k * char (k*(y:ZMod Q)) := by
  have hd : q/g = Q := by rw [← hfull, Nat.mul_div_cancel _ hg]
  rw [classAvg, hd, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  have he (w : ℕ) (hw : w ∈ unitsIn Q x U g) :=
    entry_character hg hfull ha (w:=w) (mem_filter.mp hw).2 H K y
  rw [sum_congr rfl he]
  simp only [← sum_div, div_div]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [rowCoeff, dilates, div_mul_eq_mul_div, mul_comm (Q:ℂ) (K:ℂ)]
  unfold inverseSum
  rw [sum_comm (s:=segmentN (K/g)) (t:=unitsIn Q x U g), ← sum_mul, ← mul_sum]

theorem class_constant (hg : 0 < g) (hfull : Q*g = q) (a : ℤ) (x U H K : ℕ) :
    rowCoeff a x U H K g (0:ZMod Q) = (classMean q x U H K g : ℂ) := by
  have hd : q/g = Q := by rw [← hfull, Nat.mul_div_cancel _ hg]
  simp only [rowCoeff, progression_zero, dilates, inverseSum, zero_mul, neg_zero, at_zero,
    sum_const, nsmul_eq_mul, segment_card, classMean, hd, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  rw [← hfull, Nat.cast_mul]
  have hg' : (g:ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  field_simp

theorem centered_expansion (hg : 0 < g) (hfull : Q*g = q)
    (ha : IsCoprime a (Q:ℤ)) (x U H K y : ℕ) :
    (centered a q x y U H K g:ℂ) =
      ∑ k ∈ (univ : Finset (ZMod Q)).erase 0, rowCoeff a x U H K g k * char (k*(y:ZMod Q)) := by
  rw [centered, Complex.ofReal_sub, class_expansion hg hfull ha,
    ← sum_erase_add _ _ (mem_univ 0), class_constant hg hfull, zero_mul, at_zero, mul_one,
    add_sub_cancel_right]

end BeyondBox.HyperTranslate
