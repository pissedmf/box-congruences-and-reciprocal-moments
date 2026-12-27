module

public import BeyondBox.Size.Residue
public import BeyondBox.Size.Contact

/-!
# Gauss filtration from transcendental reduction
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D : Scale K} {A : Subfield K}
  {p : K[X]} {z : K} {t : ℝ}

def residue (D : Scale K) (A : Subfield K) (x : K) (hx : x ∈ A)
    (hi : D.high x 0) : ground D A :=
  ⟨D.red (D.inside hi),D.inside hi,hx,rfl⟩

theorem residue_one (h : (1:K) ∈ A) (hi : D.high 1 0) :
    residue D A 1 h hi = 1 :=
  Subtype.ext (map_one D.red)

theorem residue_zero (h : (0:K) ∈ A) (hi : D.high 0 0) :
    residue D A 0 h hi = 0 :=
  Subtype.ext (map_zero D.red)

structure Integral (D : Scale K) (A : Subfield K) (p : K[X]) : Prop where
  mem : ∀ i, p.coeff i ∈ A
  high : ∀ i, D.high (p.coeff i) 0

namespace Integral

variable (h : Integral D A p)

def reduce (h : Integral D A p) : Polynomial (ground D A) :=
  ∑ i ∈ p.support, C (residue D A (p.coeff i) (h.mem i) (h.high i)) * X ^ i

theorem coeff (i : ℕ) :
    h.reduce.coeff i = residue D A (p.coeff i) (h.mem i) (h.high i) := by
  rw [reduce,finsetSum_coeff,sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  intro hi
  have he := notMem_support_iff.mp hi
  simp only [coeff_C_mul_X_pow,ite_true]
  apply Subtype.ext
  change D.red (D.inside (h.high i)) = (0:D.Res)
  rw [show D.inside (h.high i) = 0 from Subtype.ext he,map_zero]

theorem evaluate (hz : D.high z 0) :
    ∃ y : D.ring, (y:K) = p.eval z ∧
      D.red y = aeval (D.red (D.inside hz)) h.reduce := by
  let y := ∑ j ∈ p.support, D.inside (h.high j) * D.inside hz ^ j
  refine ⟨y,?_,?_⟩
  · change D.ring.subtype y = _
    dsimp only [y]
    rw [map_sum,eval_eq_sum]
    unfold Polynomial.sum
    exact sum_congr rfl fun i _ => by rw [map_mul,map_pow]; rfl
  dsimp only [y]
  rw [map_sum,reduce,map_sum]
  exact sum_congr rfl fun i _ => by
    rw [map_mul,map_pow,map_mul,aeval_C,aeval_X_pow]
    rfl

end Integral

theorem eval_high (hz : D.high z 0) (h : ∀ i, D.high (p.coeff i) t) :
    D.high (p.eval z) t := by
  rw [eval_eq_sum]
  unfold Polynomial.sum
  apply D.sum
  intro i _
  exact D.lower (D.mul (h i) (D.pow i hz)) (by simp)

/-- The criterion works also for a higher rank ambient valuation as long
as the displayed real filtration has the stated reduction. -/
theorem gauss (hz : D.high z 0)
    (ht : Transcendental (ground D A) (D.red (D.inside hz)))
    (hp : ∀ i, p.coeff i ∈ A) :
    D.high (p.eval z) t ↔ ∀ i, D.high (p.coeff i) t := by
  refine ⟨?_,eval_high hz⟩
  intro h i
  by_contra hn
  have hi : i ∈ p.support := mem_support_iff.mpr fun he => hn (he ▸ D.zero _)
  obtain ⟨j,hj,hmax⟩ := exists_max_image p.support
    (fun j => D.ring.valuation (p.coeff j)) ⟨i,hi⟩
  let u := (p.coeff j)⁻¹
  have hj' := mem_support_iff.mp hj
  have hm (a : ℕ) (ha : a ∈ p.support) : D.high (u * p.coeff a) 0 := by
    obtain ⟨w,hw⟩ := (D.ring.valuation_le_iff _ _).mp (hmax a ha)
    dsimp only [u]
    rw [← hw,mul_comm (w:K),inv_mul_cancel_left₀ hj']
    exact D.nonnegative w
  have ht' : ¬ D.high (p.coeff j) t := by
    intro h'
    have he := D.mul h' (hm i hi)
    dsimp only [u] at he
    rw [mul_inv_cancel_left₀ hj',add_zero] at he
    exact hn he
  obtain ⟨b,hb,hb'⟩ := D.dual ht'
  let q := C u * p
  have hq : Integral D A q := by
    constructor
    · intro a
      rw [show q = C u * p from rfl,coeff_C_mul]
      exact A.mul_mem (A.inv_mem (hp _)) (hp _)
    intro a
    rw [show q = C u * p from rfl,coeff_C_mul]
    by_cases ha : a ∈ p.support
    · exact hm a ha
    rw [notMem_support_iff.mp ha,mul_zero]
    exact D.zero _
  obtain ⟨y,hy,hy'⟩ := hq.evaluate hz
  have hv : D.high (y:K) (-b+t) := by
    rw [hy,show q = C u * p from rfl,eval_mul,eval_C]
    exact D.mul hb' h
  have hr : hq.reduce ≠ 0 := by
    intro he
    have hj'' : q.coeff j = 1 := by
      rw [show q = C u * p from rfl,coeff_C_mul]
      exact inv_mul_cancel₀ hj'
    have hc := hq.coeff j
    rw [he,coeff_zero] at hc
    have hn' : (0:D.Res) = D.red (D.inside (hq.high j)) := congrArg Subtype.val hc
    rw [show D.inside (hq.high j) = 1 from Subtype.ext hj'',map_one] at hn'
    exact zero_ne_one hn'
  exact ht ⟨_,hr,hy'.symm.trans (D.vanishes y _ (by linarith) hv)⟩

end BeyondBox.FibreFamily
