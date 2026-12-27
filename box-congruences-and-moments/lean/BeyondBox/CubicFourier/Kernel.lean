module

public import BeyondBox.CubicFourier.Orthogonality
public import BeyondBox.SquareAlgebra.Lift

/-!
# Exact implicit differentiation modulo a prime square
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open SquareAlgebra Icosahedron

variable {p : ℕ} [Fact p.Prime]

/-- A function on the residue plane with affine variation in the square-zero ideal. -/
def Affine (f : Plane p → ZMod (p ^ 2)) : Prop :=
  ∃ a : Plane p, ∀ z, f z = f 0 + SquareAlgebra.step p (pairing z a)

namespace Affine

variable {f g : Plane p → ZMod (p ^ 2)}

theorem const (c : ZMod (p ^ 2)) : Affine (fun _ : Plane p => c) :=
  ⟨0, fun z => by simp [pairing]⟩

theorem add (hf : Affine f) (hg : Affine g) : Affine (fun z => f z + g z) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a + b, fun z => ?_⟩
  have e : pairing z (a + b) = pairing z a + pairing z b := by
    simp only [pairing, Prod.fst_add, Prod.snd_add]; ring
  dsimp only
  rw [ha z, hb z, e, map_add]
  ring

theorem sub (hf : Affine f) (hg : Affine g) : Affine (fun z => f z - g z) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a - b, fun z => ?_⟩
  have e : pairing z (a - b) = pairing z a - pairing z b := by
    simp only [pairing, Prod.fst_sub, Prod.snd_sub]; ring
  dsimp only
  rw [ha z, hb z, e, map_sub]
  ring

theorem mul (hf : Affine f) (hg : Affine g) : Affine (fun z => f z * g z) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  let u := reduce p (g 0)
  let v := reduce p (f 0)
  let c : Plane p := (a.1 * u + b.1 * v, a.2 * u + b.2 * v)
  refine ⟨c, fun z => ?_⟩
  have e : pairing z c = pairing z a * reduce p (g 0) + pairing z b * reduce p (f 0) := by
    simp only [c, u, v, pairing]; ring
  dsimp only
  rw [ha z, hb z, e, map_add, add_mul, mul_add, mul_add,
    mul_comm (f 0) (SquareAlgebra.step _ _), step_mul, step_mul, step_mul,
    reduce_step, mul_zero, map_zero]
  ring

theorem pow (hf : Affine f) (n : ℕ) : Affine (fun z => f z ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

end Affine

set_option maxHeartbeats 500000 in
theorem affine_R (x : Plane (p ^ 2)) (v : ZMod (p ^ 2)) :
    Affine (fun z => R (displace x z).1 (displace x z).2 v) := by
  have hD : Affine (fun z => (displace x z).1) :=
    ⟨(1,0), fun z => by simp [displace, pairing]⟩
  have hU : Affine (fun z => (displace x z).2) :=
    ⟨(0,1), fun z => by simp [displace, pairing]⟩
  unfold R
  repeat' first | exact hD | exact hU | apply Affine.const | apply Affine.add
                | apply Affine.sub | apply Affine.mul | apply Affine.pow

def slope (x : Plane (p ^ 2)) (v : ZMod (p ^ 2)) : Plane p :=
  let a := (affine_R x v).choose
  let b := Rv (reduce p x.1) (reduce p x.2) (reduce p v)
  (-a.1 / b, -a.2 / b)

theorem transport_R (hp : 5 ≤ p) (x : Plane (p ^ 2)) (v : ZMod (p ^ 2))
    (hx : reduce p (x.1 * J x.1 x.2) ≠ 0) (hv : R x.1 x.2 v = 0) (z : Plane p) :
    R (displace x z).1 (displace x z).2
      (v + SquareAlgebra.step p (pairing z (slope x v))) = 0 := by
  have hd : Rv (reduce p x.1) (reduce p x.2) (reduce p v) ≠ 0 := by
    rw [map_mul, reduce_J] at hx
    exact R_simple _ _ _ (two_ne_zero hp) hx (by rw [← reduce_R, hv, map_zero])
  have he : pairing z (slope x v) * Rv (reduce p x.1) (reduce p x.2) (reduce p v) =
      -pairing z (affine_R x v).choose := by
    simp only [slope, pairing]
    rw [add_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ hd, div_mul_cancel₀ _ hd]
    ring
  have ha := (affine_R x v).choose_spec z
  dsimp only at ha
  rw [R_add_step, ha]
  simp only [displace, Prod.fst_zero, Prod.snd_zero, map_zero, add_zero, map_add, reduce_step,
    hv, zero_add, he, map_neg, add_neg_cancel]

end BeyondBox.CubicFourier

namespace BeyondBox.CubicFourier

open SquareAlgebra Icosahedron

variable {p : ℕ} [Fact p.Prime]

def valid (x : Plane (p ^ 2)) : Prop := reduce p (x.1 * J x.1 x.2) ≠ 0

def roots (x : Plane (p ^ 2)) : Finset (ZMod (p ^ 2)) :=
  univ.filter fun v => valid x ∧ R x.1 x.2 v = 0

def G (x : Plane (p ^ 2)) (c : ZMod (p ^ 2)) : ℂ :=
  ∑ v ∈ roots x, ZMod.stdAddChar (v * c)

@[simp] theorem roots_mem (x : Plane (p ^ 2)) (v : ZMod (p ^ 2)) :
    v ∈ roots x ↔ valid x ∧ R x.1 x.2 v = 0 := by simp [roots]

@[simp] theorem valid_displace (x : Plane (p ^ 2)) (z : Plane p) :
    valid (displace x z) ↔ valid x := by simp [valid, displace]

theorem G_bound (hp : 5 ≤ p) (x : Plane (p ^ 2)) (c : ZMod (p ^ 2)) :
    ‖G x c‖ ≤ 3 := by
  have hc : #(roots x) ≤ 3 := by
    by_cases h : valid x
    · simpa [roots, h] using roots_card hp x.1 x.2 h
    · simp [roots, h]
  refine (norm_sum_le _ _).trans ?_
  simpa [ZMod.stdAddChar_apply] using (show (#(roots x) : ℝ) ≤ 3 by exact_mod_cast hc)

def move (x : Plane (p ^ 2)) (z : Plane p) (v : ZMod (p ^ 2)) :=
  v + SquareAlgebra.step p (pairing z (slope x v))

@[simp] theorem reduce_move (x : Plane (p ^ 2)) (z : Plane p) (v : ZMod (p ^ 2)) :
    reduce p (move x z v) = reduce p v := by simp [move]

theorem move_mem (hp : 5 ≤ p) {x : Plane (p ^ 2)} {v : ZMod (p ^ 2)}
    (z : Plane p) (hv : v ∈ roots x) : move x z v ∈ roots (displace x z) := by
  rw [roots_mem] at hv
  rw [roots_mem, valid_displace]
  exact ⟨hv.1, transport_R hp x v hv.1 hv.2 z⟩

theorem root_unique (hp : 5 ≤ p) {x : Plane (p ^ 2)} {v w : ZMod (p ^ 2)}
    (hv : v ∈ roots x) (hw : w ∈ roots x) (h : reduce p v = reduce p w) : v = w := by
  rw [roots_mem] at hv hw
  have h0 : R (reduce p x.1) (reduce p x.2) (reduce p w) = 0 := by rw [← reduce_R, hw.2, map_zero]
  exact (unique_R_lift hp x.1 x.2 hv.1 _ h0).unique ⟨h,hv.2⟩ ⟨rfl,hw.2⟩

theorem move_surj (hp : 5 ≤ p) {x : Plane (p ^ 2)} {z : Plane p} {w : ZMod (p ^ 2)}
    (hw : w ∈ roots (displace x z)) : ∃ v ∈ roots x, move x z v = w := by
  have h := (roots_mem _ _).mp hw
  have hx := (valid_displace x z).mp h.1
  have h0 : R (reduce p x.1) (reduce p x.2) (reduce p w) = 0 := by
    have h' := congrArg (reduce p) h.2
    simpa [displace] using h'
  obtain ⟨v,⟨hv,hr⟩,_⟩ := unique_R_lift hp x.1 x.2 hx _ h0
  have hv' := (roots_mem x v).mpr ⟨hx,hr⟩
  exact ⟨v,hv',root_unique hp (move_mem hp z hv') hw (by rwa [reduce_move])⟩

theorem G_displace (hp : 5 ≤ p) (x : Plane (p ^ 2)) (c : ZMod (p ^ 2)) (z : Plane p) :
    G (displace x z) c = ∑ v ∈ roots x, ZMod.stdAddChar (move x z v * c) := by
  symm
  refine sum_bij (fun v _ => move x z v) (fun _ => move_mem hp z) ?_
    (fun w hw => by
      obtain ⟨v,hv,e⟩ := move_surj hp hw
      exact ⟨v,hv,e⟩) (fun _ _ => rfl)
  intro v hv w hw he
  exact root_unique hp hv hw (by simpa using congrArg (reduce p) he)

end BeyondBox.CubicFourier

namespace BeyondBox.CubicFourier

open SquareAlgebra
open scoped ComplexConjugate

abbrev Quad (X : Type*) := (X × X) × (X × X)

variable {p : ℕ} [Fact p.Prime]

def K (b : Quad (Plane (p ^ 2))) (c : ZMod (p ^ 2)) (x : Plane (p ^ 2)) : ℂ :=
  (G (x + b.1.1) c * G (x + b.1.2) (-c)) *
  (G (x + b.2.1) (-c) * G (x + b.2.2) c)

def translated (b : Quad (Plane (p ^ 2))) (x : Plane p) : Quad (Plane (p ^ 2)) :=
  ((baseLift x + b.1.1, baseLift x + b.1.2), (baseLift x + b.2.1, baseLift x + b.2.2))

def rootPacket (b : Quad (Plane (p ^ 2))) (c : ZMod (p ^ 2)) :
    Packet p (Quad (ZMod (p ^ 2))) where
  roots x :=
    let y := translated b x
    (roots y.1.1 ×ˢ roots y.1.2) ×ˢ (roots y.2.1 ×ˢ roots y.2.2)
  phase _ v := (v.1.1 - v.1.2 - v.2.1 + v.2.2) * c
  target x v :=
    let y := translated b x
    let a := slope y.1.1 v.1.1 - slope y.1.2 v.1.2 - slope y.2.1 v.2.1 + slope y.2.2 v.2.2
    (-a.1 * reduce p c, -a.2 * reduce p c)

theorem displace_add (x b : Plane (p ^ 2)) (z : Plane p) :
    displace x z + b = displace (x + b) z := by
  ext <;> simp only [displace, Prod.fst_add, Prod.snd_add] <;> ring

theorem phase_identity (b : Quad (Plane (p ^ 2))) (c : ZMod (p ^ 2))
    (x z : Plane p) (v : Quad (ZMod (p ^ 2))) :
    let y := translated b x
    (move y.1.1 z v.1.1 * c + move y.1.2 z v.1.2 * (-c)) +
      (move y.2.1 z v.2.1 * (-c) + move y.2.2 z v.2.2 * c) =
      (rootPacket b c).phase x v - SquareAlgebra.step p (pairing z ((rootPacket b c).target x v)) := by
  let y := translated b x
  have e : pairing z ((rootPacket b c).target x v) =
      -(pairing z (slope y.1.1 v.1.1) * reduce p c) +
      pairing z (slope y.1.2 v.1.2) * reduce p c +
      pairing z (slope y.2.1 v.2.1) * reduce p c -
      pairing z (slope y.2.2 v.2.2) * reduce p c := by
    simp only [pairing, rootPacket, y, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ring
  dsimp only
  rw [e]
  simp only [move, add_mul, mul_neg, step_mul, map_add, map_neg, map_sub, rootPacket, y]
  ring

private theorem product_sums {I J : Type*} (s : Finset I) (t : Finset J) (f : I → ℂ) (g : J → ℂ) :
    (∑ i ∈ s, f i) * (∑ j ∈ t, g j) = ∑ x ∈ s ×ˢ t, f x.1 * g x.2 := by
  rw [sum_product, sum_mul_sum]

theorem rootPacket_realizes (hp : 5 ≤ p) (b : Quad (Plane (p ^ 2))) (c : ZMod (p ^ 2)) :
    (rootPacket b c).realizes (K b c) := by
  intro x z
  simp only [K, displace_add, G_displace hp, product_sums]
  refine sum_congr rfl fun v _ => ?_
  simp only [← AddChar.map_add_eq_mul]
  exact congrArg ZMod.stdAddChar (phase_identity b c x z v)

end BeyondBox.CubicFourier
