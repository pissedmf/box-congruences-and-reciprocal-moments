module

public import BeyondBox.SignedTest.Rect
public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Spacing and divisibility in integer fibers
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SignedTest.Plane


variable {ι α : Type} {s : Finset ι} {d : ℕ} {X : ℝ}

theorem fibers [DecidableEq α] (f : ι → α) (t : Finset α) {C : ℝ}
    (h : ∀ x ∈ s, f x ∈ t)
    (h' : ∀ y ∈ t, ((s.filter fun x => f x = y).card : ℝ) ≤ C) :
    (s.card : ℝ) ≤ t.card*C := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := t) (fun _ hx => h _ hx),Nat.cast_sum]
  exact (sum_le_sum h').trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem quotient {n : ℤ} (hd : 0 < d) (h : (d:ℤ) ∣ n) :
    (((n / d : ℤ):ℝ)) = (n:ℝ) / d := by
  rw [eq_div_iff (by positivity)]
  exact_mod_cast Int.ediv_mul_cancel h

/-- Any separated progression, with arbitrary index set and arbitrary
starting point. -/
theorem spaced (x : ι → ℤ) (hd : 0 < d) (hX : 0 ≤ X)
    (hi : Set.InjOn x s)
    (hx : ∀ i ∈ s, ∀ j ∈ s, (x i : ℝ) - x j ≤ X)
    (hm : ∀ i ∈ s, ∀ j ∈ s, (d:ℤ) ∣ x i - x j) :
    (s.card : ℝ) ≤ X/d+1 := by
  rcases s.eq_empty_or_nonempty with he|hne
  · rw [he,card_empty,Nat.cast_zero]; positivity
  obtain ⟨j,hj,hj'⟩ := exists_min_image s x hne
  let f (i : ι) := (x i - x j) / (d:ℤ)
  have he (i) (h : i ∈ s) : (f i : ℝ) = ((x i:ℝ) - x j)/d := by
    rw [← Int.cast_sub]
    exact quotient hd (hm i h j hj)
  have hcard : s.card ≤ (Icc 0 ⌊X/d⌋).card := by
    apply card_le_card_of_injOn f
    · intro i h
      refine mem_Icc.mpr ⟨?_,Int.le_floor.mpr ?_⟩
      · exact Int.ediv_nonneg (sub_nonneg.mpr (hj' i h)) (by positivity)
      · rw [he i h]
        exact div_le_div_of_nonneg_right (hx i h j hj) (by positivity)
    · intro i h k hk heq
      have hm' := congrArg (fun n : ℤ => n * d) heq
      simp only [f,Int.ediv_mul_cancel (hm i h j hj), Int.ediv_mul_cancel (hm k hk j hj)] at hm'
      exact hi h hk (sub_left_inj.mp hm')
  have h0 := Int.floor_nonneg.mpr (show 0 ≤ X/d by positivity)
  apply (Nat.cast_le.mpr hcard).trans
  rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le (X/d)]

def punctured (X : ℝ) : Finset ℤ := (Icc (-⌊X⌋) ⌊X⌋).erase 0

theorem mem_punctured {i : ℤ} : i ∈ punctured X ↔ i ≠ 0 ∧ |(i:ℝ)| ≤ X := by
  rw [punctured,mem_erase,mem_Icc,abs_le,neg_le,Int.le_floor,Int.le_floor,Int.cast_neg,neg_le]

theorem card_punctured (hX : 0 ≤ X) : ((punctured X).card:ℝ) ≤ 2*X := by
  have h := Int.floor_nonneg.mpr hX
  have h0 : (0:ℤ) ∈ Icc (-⌊X⌋) ⌊X⌋ := mem_Icc.mpr ⟨by omega,h⟩
  have hc : (punctured X).card = (2*⌊X⌋).toNat := by
    rw [punctured,card_erase_of_mem h0,Int.card_Icc]
    omega
  rw [hc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le X]

theorem multiples (x : ι → ℤ) (hd : 0 < d) (hX : 0 ≤ X) (hi : Set.InjOn x s)
    (hx : ∀ i ∈ s, x i ≠ 0 ∧ |(x i : ℝ)| ≤ X ∧ (d:ℤ) ∣ x i) :
    (s.card:ℝ) ≤ 2*(X/d) := by
  let f (i : ι) := x i / (d:ℤ)
  have hcard : s.card ≤ (punctured (X/d)).card := by
    apply card_le_card_of_injOn f
    · intro i h
      obtain ⟨hne,hi',hm⟩ := hx i h
      refine mem_punctured.mpr ⟨?_,?_⟩
      · intro he
        exact hne ((Int.ediv_mul_cancel hm).symm.trans (by rw [show x i / d = 0 from he,zero_mul]))
      · unfold f
        rw [quotient hd hm,abs_div,abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
        exact div_le_div_of_nonneg_right hi' (by positivity)
    · intro i h j hj he
      have hm := congrArg (fun n : ℤ => n*d) he
      simp only [f,Int.ediv_mul_cancel (hx i h).2.2,Int.ediv_mul_cancel (hx j hj).2.2] at hm
      exact hi h hj hm
  exact (Nat.cast_le.mpr hcard).trans (card_punctured (by positivity))

variable {q : ℕ} {a m : ℤ} {U L t : ℝ} {S : Finset (ℤ × ℤ)}

theorem same_residue (ha : IsCoprime a (q:ℤ)) {x y : ℤ}
    (hx : a*x ≡ m [ZMOD q]) (hy : a*y ≡ m [ZMOD q]) : (q:ℤ) ∣ x-y := by
  apply ha.symm.dvd_of_dvd_mul_left
  rw [mul_sub]
  exact (hy.trans hx.symm).dvd

theorem in_fiber (hm : ∀ p ∈ S, p.2 = m) : Set.InjOn Prod.fst (S : Set (ℤ × ℤ)) :=
  fun p hp y hy he => Prod.ext he ((hm p hp).trans (hm y hy).symm)

/-- Nonzero vectors in the original congruence with nonzero first coordinate. -/
def short (q : ℕ) (a : ℤ) (U L t : ℝ) : Finset (ℤ × ℤ) :=
  (box U L t).filter fun p => p.1 ≠ 0 ∧ a*p.1 ≡ p.2 [ZMOD q]

theorem short_bound (hq : 0 < q) (ha : IsCoprime a (q:ℤ))
    (hU : 0 < U) (hL : 0 < L) (ht : 0 < t) :
    ((short q a U L t).card:ℝ) ≤ 4*L*(U/q)*t^2 + 2*(U/q+L)*t := by
  let V := short q a U L t
  let A := V.filter (fun p => p.2 = 0)
  let B := V.filter (fun p => p.2 ≠ 0)
  have hA : (A.card:ℝ) ≤ 2*((t*U)/q) := by
    refine multiples Prod.fst hq (by positivity) (in_fiber (m := 0) fun _ h => (mem_filter.mp h).2) ?_
    intro p hp
    obtain ⟨h,hz⟩ := mem_filter.mp hp
    obtain ⟨hb,hne,hc⟩ := mem_filter.mp h
    rw [hz,Int.modEq_zero_iff_dvd] at hc
    exact ⟨hne,(mem_box.mp hb).1,ha.symm.dvd_of_dvd_mul_left hc⟩
  have hB : (B.card:ℝ) ≤ (punctured (t*L)).card*(2*t*U/q+1) := by
    apply fibers Prod.snd (punctured (t*L))
    · intro p hp
      obtain ⟨h,hne⟩ := mem_filter.mp hp
      exact mem_punctured.mpr ⟨hne,(mem_box.mp (mem_filter.mp h).1).2⟩
    intro y _
    let T := B.filter (fun p => p.2 = y)
    have he (p) (hp : p ∈ T) : p.2 = y := (mem_filter.mp hp).2
    have hh (p) (hp : p ∈ T) : |(p.1:ℝ)| ≤ t*U ∧ a*p.1 ≡ y [ZMOD q] := by
      obtain ⟨h,he'⟩ := mem_filter.mp hp
      obtain ⟨hb,_,hc⟩ := mem_filter.mp (mem_filter.mp h).1
      rw [he'] at hc
      exact ⟨(mem_box.mp hb).1,hc⟩
    apply spaced Prod.fst hq (by positivity) (in_fiber he)
    · intro p hp r hr
      linarith [(abs_le.mp (hh p hp).1).2,(abs_le.mp (hh r hr).1).1]
    · exact fun p hp r hr => same_residue ha (hh p hp).2 (hh r hr).2
  have hB' := hB.trans (mul_le_mul_of_nonneg_right
    (card_punctured (show 0 ≤ t*L by positivity)) (by positivity))
  have he : (A.card:ℝ) + B.card = V.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := V) (fun p => p.2 = 0)
  change (V.card:ℝ) ≤ _
  rw [← he]
  apply (add_le_add hA hB').trans_eq
  ring

end BeyondBox.SignedTest.Plane
