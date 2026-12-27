module

public import BeyondBox.AdjacentWeights.Scale

/-!
# The divided cross product and its quadratic obstruction
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.AdjacentWeights

section
variable {q : ℕ} [NeZero q] {c x y u : ZMod q}

/-- The four lifts define a congruence for the cross product after division by q. -/
private theorem lift {k z : ℤ} (h : (z : ZMod q) = x * k) :
    ∃ A : ℤ, z = (x.val : ℤ) * k + q * A := by
  have hd : (q : ℤ) ∣ z - x.val * k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,
      Int.cast_natCast,ZMod.natCast_zmod_val,h,sub_self]
  obtain ⟨A,e⟩ := hd
  exact ⟨A,by linarith⟩

def relation (c u : ZMod q) (h n m : ℤ) : Prop :=
  (h : ZMod q) * u * (u+1) + c * n * (u+1) + c * m * u = 0

theorem cross {k l z w v t : ℤ}
    (ex : u * x = c) (ey : (u+1) * y = c)
    (e₁ : (z : ZMod q) = x*k) (e₂ : (w : ZMod q) = x*l)
    (e₃ : (v : ZMod q) = y*k) (e₄ : (t : ZMod q) = y*l) :
    ∃ h n m : ℤ, q*h = z*t - w*v ∧ q*n = v*l - t*k ∧ q*m = k*w - l*z ∧
      relation c u h n m := by
  obtain ⟨A,rfl⟩ := lift e₁
  obtain ⟨B,rfl⟩ := lift e₂
  obtain ⟨C,rfl⟩ := lift e₃
  obtain ⟨D,rfl⟩ := lift e₄
  let n := C*l - D*k
  let m := k*B - l*A
  let h := -(x.val : ℤ) * n - (y.val : ℤ) * m + q * (A*D-B*C)
  refine ⟨h,n,m,?_,?_,?_,?_⟩
  · unfold h m n
    ring
  · unfold n
    ring
  · unfold m
    ring
  unfold relation h
  rw [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_natCast,
    ZMod.natCast_zmod_val,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,
    Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,add_zero]
  calc
    _ = -(u*x)*(n:ZMod q)*(u+1) - ((u+1)*y)*(m:ZMod q)*u +
         c*(n:ZMod q)*(u+1) + c*(m:ZMod q)*u := by ring
    _ = 0 := by rw [ex,ey]; ring

omit [NeZero q] in
private theorem minor_bound {k l v t n : ℤ} {A B P : ℝ}
    (h : (q : ℤ) * n = k*t - l*v)
    (hk : |(k : ℝ)| ≤ A) (hl : |(l : ℝ)| ≤ A) (hv : |(v : ℝ)| ≤ B)
    (ht : |(t : ℝ)| ≤ B) (hq : 0 < (q : ℝ)) (hP : 2*A*B ≤ (q : ℝ)*P) :
    |(n : ℝ)| ≤ P := by
  have hc : (q : ℝ) * (n : ℝ) = (k : ℝ)*t - (l : ℝ)*v := by exact_mod_cast h
  apply le_of_mul_le_mul_left _ hq
  rw [← abs_of_pos hq,← abs_mul,hc]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hq]
  have hA := (abs_nonneg _).trans hk
  exact (add_le_add (mul_le_mul hk ht (abs_nonneg _) hA)
    (mul_le_mul hl hv (abs_nonneg _) hA)).trans (by linarith)

/-- A nonparallel pair alone suffices. The coordinate ranges allow every
cross product, without selecting a least-area triangle. -/
theorem cross_bound {k l z w v t : ℤ} {P : ℝ}
    (hq : (q : ℝ) = P^31) (hp : (10 : ℝ)^12 ≤ P)
    (ex : u * x = c) (ey : (u+1) * y = c)
    (e₁ : (z : ZMod q) = x*k) (e₂ : (w : ZMod q) = x*l)
    (e₃ : (v : ZMod q) = y*k) (e₄ : (t : ZMod q) = y*l)
    (hk : |(k : ℝ)| ≤ P^11) (hl : |(l : ℝ)| ≤ P^11)
    (hz : |(z : ℝ)| ≤ 16*P^22) (hw : |(w : ℝ)| ≤ 16*P^22)
    (hv : |(v : ℝ)| ≤ 16*P^22) (ht : |(t : ℝ)| ≤ 16*P^22)
    (he : k*w ≠ l*z) :
    ∃ h n m : ℤ, |(h : ℝ)| ≤ 512*P^13 ∧ |(n : ℝ)| ≤ 32*P^2 ∧
        |(m : ℝ)| ≤ 32*P^2 ∧ (m : ZMod q) ≠ 0 ∧ relation c u h n m := by
  obtain ⟨h,n,m,eh,en,em,hr⟩ := cross ex ey e₁ e₂ e₃ e₄
  have hq' : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hm : |(m : ℝ)| ≤ 32*P^2 := minor_bound em hk hl hz hw hq' (by rw [hq]; exact le_of_eq (by ring))
  refine ⟨h,n,m,minor_bound eh hz hw hv ht hq' ?_,minor_bound en hv ht hk hl hq' ?_,hm,?_,hr⟩
  · rw [hq]; exact le_of_eq (by ring)
  · rw [hq]; exact le_of_eq (by ring)
  intro hm'
  have hp₁ : 1 ≤ P := by linarith
  have hp₂ : 32 < P^29 := by
    have := pow_le_pow_right₀ hp₁ (show 1 ≤ 29 by decide)
    rw [pow_one] at this
    linarith
  have ht' : |(m : ℝ)| < (q : ℝ) := by
    rw [hq,show P^31 = P^29 * P^2 by ring]
    exact hm.trans_lt (mul_lt_mul_of_pos_right hp₂ (by positivity))
  have hlt : m.natAbs < (q : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    have h' : (m.natAbs : ℝ) < q := by simpa using ht'
    exact_mod_cast h'
  have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm') hlt
  rw [hzero,mul_zero] at em
  exact he (sub_eq_zero.mp em.symm)

end

section
variable {q H : ℕ} [Fact q.Prime] {c : ZMod q} {h n m : ℤ} {P : ℝ}

private theorem difference_relation {x y : ZMod q} (he : x ≠ y)
    (hx : relation c x h n m) (hy : relation c y h n m) :
    (h : ZMod q) * (x+y+1) + c*n + c*m = 0 := by
  unfold relation at hx hy
  apply (mul_eq_zero.mp (show (x-y)*((h : ZMod q)*(x+y+1)+c*n+c*m) = 0 by
    linear_combination hx - hy)).resolve_left (sub_ne_zero.mpr he)

private theorem two_roots (hc : c ≠ 0) (hm : (m : ZMod q) ≠ 0) {x y z : ZMod q}
    (hx : relation c x h n m) (hy : relation c y h n m) (hz : relation c z h n m)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  have e := difference_relation hxy hx hy
  have f := difference_relation hxz hx hz
  have hh : (h : ZMod q) = 0 := (mul_eq_zero.mp
    (show (h : ZMod q)*(y-z) = 0 by linear_combination e - f)).resolve_right
      (sub_ne_zero.mpr hyz)
  unfold relation at hx
  rw [hh,zero_mul,zero_mul,zero_add] at hx
  rw [hh,zero_mul,zero_add] at e
  have hd : c * (n : ZMod q) = 0 := by linear_combination hx - x * e
  rw [hd,zero_add] at e
  exact hm ((mul_eq_zero.mp e).resolve_left hc)

def zeros (c : ZMod q) (H : ℕ) (p : ℤ × ℤ × ℤ) :=
  (Icc 1 H).filter fun u : ℕ => (p.2.2 : ZMod q) ≠ 0 ∧ relation c u p.1 p.2.1 p.2.2

theorem zeros_card (hc : c ≠ 0) (hH : H < q) (p : ℤ × ℤ × ℤ) :
    (zeros c H p).card ≤ 2 := by
  let s := zeros c H p
  have inj : Set.InjOn (fun u : ℕ => (u : ZMod q)) ↑s := by
    intro i hi j hj e
    have hi' := (mem_Icc.mp (mem_filter.mp hi).1).2.trans_lt hH
    have hj' := (mem_Icc.mp (mem_filter.mp hj).1).2.trans_lt hH
    simpa only [ZMod.val_natCast_of_lt hi',ZMod.val_natCast_of_lt hj'] using congrArg ZMod.val e
  by_cases he : ∃ x ∈ s, ∃ y ∈ s, x ≠ y
  · obtain ⟨x,hx,y,hy,hxy⟩ := he
    have hs : s ⊆ {x,y} := by
      intro z hz
      rw [mem_insert,mem_singleton]
      by_contra! hn
      apply two_roots hc (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2
        (mem_filter.mp hy).2.2 (mem_filter.mp hz).2.2
      · exact fun e => hxy (inj hx hy e)
      · exact fun e => hn.1 (inj hz hx e.symm)
      · exact fun e => hn.2 (inj hz hy e.symm)
    exact (card_le_card hs).trans card_le_two
  have ht : s.card ≤ 1 := card_le_one.mpr fun x hx y hy =>
    by_contradiction fun hn => he ⟨x,hx,y,hy,hn⟩
  exact ht.trans (by decide)

def band (T : ℝ) : Finset ℤ := Icc (-(⌊T⌋₊ : ℤ)) ⌊T⌋₊

theorem mem_band {z : ℤ} {T : ℝ} (h : |(z : ℝ)| ≤ T) : z ∈ band T := by
  have ht : (z.natAbs : ℝ) ≤ T := by simpa using h
  have := Nat.le_floor ht
  rw [band,mem_Icc]
  omega

theorem band_bound {T : ℝ} (hT : 0 ≤ T) : ((band T).card : ℝ) ≤ 2*T + 1 := by
  have he : (band T).card = 2 * ⌊T⌋₊ + 1 := by
    rw [band,Int.card_Icc]
    omega
  rw [he]
  push_cast
  linarith [Nat.floor_le hT]

def exceptional (c : ZMod q) (H : ℕ) (P : ℝ) :=
  (band (512*P^13) ×ˢ band (32*P^2) ×ˢ band (32*P^2)).biUnion (zeros c H)

theorem exceptional_card (hc : c ≠ 0) (hH : H < q) (hp : 1 ≤ P) :
    ((exceptional c H P).card : ℝ) ≤ 10000000 * P^17 := by
  have hb : 0 < P := by linarith
  have hh : ((band (512*P^13)).card : ℝ) ≤ 1025*P^13 := by
    linarith [band_bound (show 0 ≤ 512*P^13 by positivity),one_le_pow₀ hp (n := 13)]
  have hl : ((band (32*P^2)).card : ℝ) ≤ 65*P^2 := by
    linarith [band_bound (show 0 ≤ 32*P^2 by positivity),one_le_pow₀ hp (n := 2)]
  refine (cover_bound _ (band (512*P^13) ×ˢ band (32*P^2) ×ˢ band (32*P^2)) (zeros c H)
    (fun _ h => mem_biUnion.mp h) (B := 2) (fun p _ => by exact_mod_cast zeros_card hc hH p)).trans ?_
  rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  calc
    _ ≤ (1025*P^13 * (65*P^2 * (65*P^2))) * 2 := by gcongr
    _ ≤ _ := by nlinarith [show 0 ≤ P^17 by positivity]

end

end BeyondBox.AdjacentWeights
