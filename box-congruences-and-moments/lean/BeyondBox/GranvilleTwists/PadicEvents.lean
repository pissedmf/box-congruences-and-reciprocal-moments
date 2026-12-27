module

public import BeyondBox.GranvilleTwists.PadicReduction
public import BeyondBox.GranvilleCount.Forms
public import BeyondBox.GranvilleCount.Events

/-!
# The divisibility and primitivity tests on p-adic points
-/

@[expose] public section

noncomputable section

open Finset PadicInt Polynomial BeyondBox.GranvilleCount
open scoped Classical

namespace BeyondBox.GranvilleTwists

namespace PadicReduction

variable (p : ℕ) [Fact p.Prime]

def lineEvent (f : ℤ[X]) (h : ℕ) : Set ℤ_[p] :=
  {x | (p:ℤ_[p])^(2*h) ∣ f.eval₂ (Int.castRingHom ℤ_[p]) x}

def planeEvent (f : ℤ[X]) (n h : ℕ) : Set (ℤ_[p] × ℤ_[p]) :=
  {x | (p:ℤ_[p])^(2*h) ∣ form f n x.1 x.2 ∧ ¬ ((p:ℤ_[p]) ∣ x.1 ∧ (p:ℤ_[p]) ∣ x.2)}

variable {p} {e : ℕ}

theorem line_eval (f : ℤ[X]) {x : ℤ_[p]} {a : ℤ}
    (he : toZModPow e x = (a:ZMod (p^e))) :
    toZModPow e (f.eval₂ (Int.castRingHom ℤ_[p]) x) = ((f.eval a : ℤ) : ZMod (p^e)) := by
  rw [eval₂_eq_sum_range,eval_eq_sum_range]
  simp only [map_sum,map_mul,map_pow,Int.coe_castRingHom,map_intCast,he,
    Int.cast_sum,Int.cast_mul,Int.cast_pow]

theorem plane_eval (f : ℤ[X]) (n : ℕ) {x y : ℤ_[p]} {z : ℤ × ℤ}
    (hx : toZModPow e x = (z.1:ZMod (p^e))) (hy : toZModPow e y = (z.2:ZMod (p^e))) :
    toZModPow e (form f n x y) = (formZ f n z:ZMod (p^e)) := by
  rw [form_cast]
  simp only [form,map_sum,map_mul,map_pow,map_intCast,hx,hy]

theorem line_test (f : ℤ[X]) (h : ℕ) {x : ℤ_[p]} {a : ℤ}
    (he : red p (max 1 (2*h)) x = a) :
    x ∈ lineEvent p f h ↔ event (fun t ↦ f.eval t) (fun _ ↦ 1) p h a := by
  have hx := reduce_le (le_max_right 1 (2*h)) (x := x) (a := a) he
  have htest := divides (line_eval f hx)
  exact ⟨fun h ↦ ⟨htest.mp h, Nat.coprime_one_left p⟩,fun h ↦ htest.mpr h.1⟩

theorem plane_test (f : ℤ[X]) (n h : ℕ) {x : ℤ_[p] × ℤ_[p]} {z : ℤ × ℤ}
    (he : pair p (max 1 (2*h)) x = reduce (place p h) z) :
    x ∈ planeEvent p f n h ↔ event (formZ f n) content p h z := by
  have hx : toZModPow (max 1 (2*h)) x.1 = z.1 := congrArg Prod.fst he
  have hy : toZModPow (max 1 (2*h)) x.2 = z.2 := congrArg Prod.snd he
  have hxy := divides (plane_eval f n (z := z) (reduce_le (le_max_right _ _) hx)
    (reduce_le (le_max_right _ _) hy))
  have hp : Nat.Prime p := Fact.out
  simp only [planeEvent,Set.mem_ofPred_eq,event]
  rw [hxy,prime_divides (le_max_left _ _) hx,prime_divides (le_max_left _ _) hy,
    Nat.coprime_comm,hp.coprime_iff_not_dvd,dvd_content]

end PadicReduction

end BeyondBox.GranvilleTwists
