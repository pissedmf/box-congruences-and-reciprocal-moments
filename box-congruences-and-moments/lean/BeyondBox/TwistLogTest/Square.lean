module

public import BeyondBox.TwistLogTest.Bounds
public import BeyondBox.TwistLogTest.Factors

/-!
# The squarefree sieve after excluding common divisors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLogTest

lemma grid_point {W H J : ℕ} {v : Quad} {r : ℕ → ℕ} (hr : Grid W H v r)
    {x : ℕ × ℕ} (hx : x ∈ primitiveGrid W H J (modulus v) r) :
    x.1 < H ∧ x.2 < J ∧
      Primitive W (row W H x.1) (col W H (modulus v) r x.1 x.2) := by
  obtain ⟨hh, hcop⟩ := mem_filter.mp hx
  obtain ⟨hi,hj⟩ := mem_product.mp hh
  exact ⟨mem_range.mp (mem_filter.mp hi).1,mem_range.mp hj,
    row_mod _ _ _,col_mod hr _ _,hcop⟩

def failed (W H J m : ℕ) (r : ℕ → ℕ) (k t : ℕ) : Finset (ℕ × ℕ) :=
  (primitiveGrid W H J m r).filter fun x =>
    ¬Squarefree ((col W H m r x.1 x.2 + k*row W H x.1) / t^2)

lemma square_count {W H J k t n : ℕ} {v : Quad} {r : ℕ → ℕ}
    (hW : SmallMod W) (h : Box W H J (modulus v)) (hr : Grid W H v r)
    (hk : k ∈ offsets) (ht : 0 < t) (he : modulus v = t*n)
    (hslot : ∀ u b, Primitive W u b → fits v u b →
      t^2 ∣ b+k*u ∧ (b+k*u).Coprime n) :
    ((failed W H J (modulus v) r k t).card : ℝ) ≤ (H:ℝ)*J/100 := by
  let m := modulus v
  let u := row W H
  let b := col W H m r
  let L := fun (i j : ℕ) => b i j + k*u i
  let s := primitiveGrid W H J m r
  let ps := largePrimes W (Nat.sqrt (26*W*H))
  let bad := fun (p : ℕ) => s.filter fun x => t^2 * p^2 ∣ L x.1 x.2
  have cov : ((failed W H J m r k t).card : ℝ) ≤ ∑ p ∈ ps, ((bad p).card:ℝ) := by
    refine card_cover_le bad fun x hx => ?_
    obtain ⟨hs,hbad⟩ := mem_filter.mp hx
    obtain ⟨hi,hj,hp⟩ := grid_point hr hs
    have h' := (hslot _ _ hp (hr.assigned _ _)).1
    rw [Nat.squarefree_iff_prime_squarefree] at hbad
    push Not at hbad
    obtain ⟨p,hpr,hdiv⟩ := hbad
    have hh : t^2 * p^2 ∣ L x.1 x.2 := by
      simpa only [sq,mul_comm] using (Nat.dvd_div_iff_mul_dvd h').mp hdiv
    have hd : p^2 ∣ L x.1 x.2 := (dvd_mul_left _ _).trans hh
    obtain ⟨hbig,hcop⟩ := hp.square_prime hW hk hpr hd
    have hlo : 0 < L x.1 x.2 := (Nat.mul_pos h.wpos h.hpos).trans_le
      ((h.col_range (i := x.1) hr hj).1.trans (Nat.le_add_right _ _))
    have hhi : L x.1 x.2 ≤ 26*W*H := by
      have h1 : b x.1 x.2 ≤ 2*W*H := (h.col_range hr hj).2
      have h2 := Nat.mul_le_mul (offset_spec hk).1 (h.row_range hi).2
      exact (Nat.add_le_add h1 h2).trans_eq (by ring)
    have hle : p ≤ Nat.sqrt (26*W*H) := Nat.le_sqrt.mpr
      (by simpa only [sq] using (Nat.le_of_dvd hlo hd).trans hhi)
    exact ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,hle⟩,hpr,hbig,hcop⟩,
      mem_filter.mpr ⟨hs,hh⟩⟩
  have each (p) (hp : p ∈ ps) :
      ((bad p).card : ℝ) ≤ H*((J:ℝ)*wt (p^2)+1) := by
    obtain ⟨hpr,_,hpW⟩ := (mem_filter.mp hp).2
    rcases (bad p).eq_empty_or_nonempty with hempty | ⟨x,hx⟩
    · rw [hempty, card_empty, Nat.cast_zero]
      have := wt_nonneg (p^2)
      positivity
    obtain ⟨hs,hx'⟩ := mem_filter.mp hx
    have hdiv : p ∣ L x.1 x.2 :=
      (dvd_pow_self p two_ne_zero).trans ((dvd_mul_left _ _).trans hx')
    have hcop : p.Coprime n := Nat.Coprime.of_dvd_left hdiv
      (hslot _ _ (grid_point hr hs).2.2 (hr.assigned _ _)).2
    let slice := fun i => (range J).filter fun j => t^2*p^2 ∣ L i j
    have hc : (p^2).Coprime (W*n^2) := (hpW.mul_right (hcop.pow_right 2)).pow_left 2
    have hslice (i) : ((slice i).card : ℝ) ≤ (J:ℝ)*wt (p^2)+1 := by
      have hstep : W*m^2 = t^2*(W*n^2) := by unfold m; rw [he]; ring
      refine progression_le (a := W*H+r i+k*u i) (pow_pos hpr.pos 2)
        (pow_pos ht 2) hstep hc fun j hj => ?_
      obtain ⟨hj',hdiv'⟩ := mem_filter.mp hj
      refine ⟨mem_range.mp hj', ?_⟩
      rw [add_right_comm]
      exact hdiv'
    have hsub : bad p ⊆ bundle (range H) slice := by
      intro y hy
      obtain ⟨hs',hd⟩ := mem_filter.mp hy
      obtain ⟨hi,hj,_⟩ := grid_point hr hs'
      exact mem_bundle.mpr ⟨mem_range.mpr hi, mem_filter.mpr ⟨mem_range.mpr hj, hd⟩⟩
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    rw [card_bundle_real]
    exact (sum_le_sum fun i _ => hslice i).trans_eq
      (by rw [sum_const, card_range, nsmul_eq_mul])
  have hmain := cov.trans (sum_le_sum each)
  rw [← Finset.mul_sum] at hmain
  exact hmain.trans ((mul_le_mul_of_nonneg_left h.square_sum (Nat.cast_nonneg H)).trans_eq
    (by ring))

def viable (W H J : ℕ) (v : Quad) (r : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (primitiveGrid W H J (modulus v) r).filter fun x =>
    sf (quotients v (row W H x.1) (col W H (modulus v) r x.1 x.2))

theorem viable_count {W Y H J : ℕ} {v : Quad} {r : ℕ → ℕ}
    (hW : SmallMod W) (hv : Pack W Y v)
    (h : Box W H J (modulus v)) (hr : Grid W H v r) :
    (H:ℝ)*J/2 ≤ (viable W H J v r).card := by
  obtain ⟨ha,hb,hc,hd⟩ := hv.factors_pos
  have ha' := square_count (n := v.2.1*v.2.2.1*v.2.2.2) hW h hr
    (by decide : 0 ∈ offsets) ha (by unfold modulus; ring)
    (fun _ _ hp hf => by
      simpa only [zero_mul,add_zero] using And.intro hf.1 (slots_coprime hW hp hf).1)
  have hb' := square_count (n := v.1*v.2.2.1*v.2.2.2) hW h hr
    (by decide : 4 ∈ offsets) hb (by unfold modulus; ring)
    (fun _ _ hp hf => ⟨hf.2.1,(slots_coprime hW hp hf).2.1⟩)
  have hc' := square_count (n := v.1*v.2.1*v.2.2.2) hW h hr
    (by decide : 6 ∈ offsets) hc (by unfold modulus; ring)
    (fun _ _ hp hf => ⟨hf.2.2.1,(slots_coprime hW hp hf).2.2.1⟩)
  have hd' := square_count (n := v.1*v.2.1*v.2.2.1) hW h hr
    (by decide : 12 ∈ offsets) hd (by unfold modulus; ring)
    (fun _ _ hp hf => ⟨hf.2.2.2,(slots_coprime hW hp hf).2.2.2⟩)
  let f := failed W H J (modulus v) r
  let s := primitiveGrid W H J (modulus v) r
  let A := viable W H J v r
  let B := f 0 v.1
  let C := f 4 v.2.1
  let D := f 6 v.2.2.1
  let E := f 12 v.2.2.2
  have hsub : s ⊆ A ∪ B ∪ C ∪ D ∪ E := by
    intro x hx
    have hA : x ∈ A ↔ sf (quotients v (row W H x.1)
        (col W H (modulus v) r x.1 x.2)) :=
      ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hx,h⟩⟩
    simp only [hA,B,C,D,E,f,failed,mem_union,mem_filter,show x ∈
      primitiveGrid W H J (modulus v) r from hx,true_and,sf,quotients,zero_mul,add_zero]
    tauto
  have hcard : (s.card:ℝ) ≤ A.card + (B.card:ℝ) + C.card + D.card + E.card := by
    exact_mod_cast (show s.card ≤ A.card + B.card + C.card + D.card + E.card by
      have hh := card_le_card hsub
      have h1 := card_union_le A B
      have h2 := card_union_le (A ∪ B) C
      have h3 := card_union_le (A ∪ B ∪ C) D
      have h4 := card_union_le (A ∪ B ∪ C ∪ D) E
      omega)
  linarith [primitive_count hW hv h r, show 0 ≤ (H:ℝ)*J by positivity]

end BeyondBox.TwistLogTest
