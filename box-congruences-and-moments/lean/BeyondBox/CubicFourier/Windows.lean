module

public import BeyondBox.CubicFourier.Scales
public import BeyondBox.CubicFourier.Orthogonality
public import Mathlib.Tactic.Abel

/-!
# Realizing the shifts by integer squares on a dilated residue plane
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open SquareAlgebra

abbrev Lattice := ℤ × ℤ

def place (m n : ℕ) : Lattice →+ Plane n where
  toFun x := ((m : ZMod n) * x.1, (m : ZMod n) * x.2)
  map_zero' := by simp
  map_add' := by intros; simp [mul_add]

def shift (b : ℕ) (x : ℕ × ℕ) : Lattice := ((b * x.1 : ℕ), (b * x.2 : ℕ))

def box (b T : ℕ) : Finset Lattice := (range T ×ˢ range T).image (shift b)

theorem box_count {b : ℕ} (hb : 0 < b) (T : ℕ) : #(box b T) = T ^ 2 := by
  have hinj : Function.Injective (shift b) := by
    rintro ⟨a,c⟩ ⟨x,y⟩ h
    simp only [shift, Prod.mk.injEq, Nat.cast_inj] at h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hb h.1) (Nat.eq_of_mul_eq_mul_left hb h.2)
  rw [box, card_image_of_injective _ hinj, card_product, card_range, sq]

theorem place_shift (m n b : ℕ) (x : ℕ × ℕ) :
    place m n (shift b x) = ((m * b : ZMod n) * x.1, (m * b : ZMod n) * x.2) := by
  simp [place, shift, mul_assoc]

theorem red_place (p m : ℕ) (x : Lattice) : red (place m (p ^ 2) x) = place m p x := by
  simp [red, place]

theorem place_period (m n T : ℕ) (t : Lattice) (h : t ∈ box n T) : place m n t = 0 := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  rw [place_shift]
  simp

variable {p : ℕ} [Fact p.Prime]

theorem box_injective {m b T : ℕ} (hb : (m : ZMod p) * b ≠ 0) (hT : T ≤ p) :
    Set.InjOn (place m p) ↑(box b T) := by
  intro x hx y hy e
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
  rw [place_shift, place_shift, Prod.mk.injEq] at e
  have en {s t : ℕ} (hs : s ∈ range T) (ht : t ∈ range T)
      (he : (m * b : ZMod p) * s = (m * b : ZMod p) * t) : s = t := by
    have hv := congrArg ZMod.val (mul_left_cancel₀ hb he)
    rwa [ZMod.val_natCast_of_lt ((mem_range.mp hs).trans_le hT),
      ZMod.val_natCast_of_lt ((mem_range.mp ht).trans_le hT)] at hv
  exact congrArg (shift b) (Prod.ext
    (en (mem_product.mp ha).1 (mem_product.mp hc).1 e.1)
    (en (mem_product.mp ha).2 (mem_product.mp hc).2 e.2))

def Padded (S : Finset Lattice) (w : Lattice → ℂ) (L : ℝ) : Prop :=
  ∀ x, w x ≠ 0 → ∀ t : Lattice, 0 ≤ t.1 → 0 ≤ t.2 → (t.1 : ℝ) ≤ 2 * L →
    (t.2 : ℝ) ≤ 2 * L → x - t ∈ S

theorem box_small {L : ℝ} {b T : ℕ} (h : (b : ℝ) * T ≤ L) {t : Lattice}
    (ht : t ∈ box b T) : 0 ≤ t.1 ∧ 0 ≤ t.2 ∧ (t.1 : ℝ) ≤ L ∧ (t.2 : ℝ) ≤ L := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hx₁,hx₂⟩ := mem_product.mp hx
  have h₁ := (mem_range.mp hx₁).le
  have h₂ := (mem_range.mp hx₂).le
  simp only [shift]
  refine ⟨by positivity, by positivity, ?_, ?_⟩ <;> push_cast
  · exact le_trans (by gcongr) h
  · exact le_trans (by gcongr) h

/-- The window package follows from a padded physical box and scalar inequalities.
The maps reduce the progression modulo the final prime. -/
def boxed {S : Finset Lattice} {w : Lattice → ℂ} {L M δ : ℝ} {m b c T U : ℕ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hd : 0 ≤ δ) (hs : (#S : ℝ) ≤ M * L ^ 2)
    (pad : Padded S w L) (hb : 0 < b) (hc : 0 < c)
    (hb' : (m : ZMod p) * b ≠ 0) (hc' : (m : ZMod p) * c ≠ 0) (ht : T ≤ p) (hu : U ≤ p)
    (ht' : (b : ℝ) * T ≤ L) (hu' : (c : ℝ) * U ≤ L)
    (hT : 1 ≤ 64 * (T : ℝ) ^ 2 * δ ^ 2) (hU : 1 ≤ 64 * (U : ℝ) ^ 2 * (δ ^ 2) ^ 2) :
    Windows Lattice (Plane p) S w M (L ^ 2) δ where
  T := box b T
  U := box c U
  π := place m p
  hM := hM
  hA := sq_nonneg _
  hd := hd
  hS := hs
  hT := by rw [box_count hb, Nat.cast_pow]; exact hT
  hU := by rw [box_count hc, Nat.cast_pow]; exact hU
  injT := box_injective hb' ht
  injU := box_injective hc' hu
  roomT := by
    intro t h x hx
    obtain ⟨e,f,g,i⟩ := box_small ht' h
    exact ⟨by simpa using pad x hx 0 le_rfl le_rfl (by simp; linarith) (by simp; linarith),
      pad x hx t e f (by linarith) (by linarith)⟩
  roomU := by
    intro t h u j x hx
    obtain ⟨e,f,g,i⟩ := box_small ht' h
    obtain ⟨v,z,a,k⟩ := box_small hu' j
    rw [show x - t - u = x - (t + u) by abel]
    exact pad x hx (t + u) (add_nonneg e v) (add_nonneg f z)
      (by rw [Prod.fst_add, Int.cast_add]; linarith)
      (by rw [Prod.snd_add, Int.cast_add]; linarith)

theorem hard_sizes {H m l a b : ℝ} (hH : 1 ≤ H) (hm : 0 < m) (hm' : m ≤ H ^ l)
    (hl : 0 < l) (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 2 * H ^ (7 / 16 : ℝ))
    (hb' : b ≤ 2 * H ^ (3 / 8 : ℝ)) (hf : 1 ≤ H / m / a ^ 2) (hg : 1 ≤ H / m / b ^ 2) :
    1 ≤ 64 * (⌊H / m / a ^ 2⌋₊ : ℝ) ^ 2 * delta H l ^ 2 ∧
      1 ≤ 64 * (⌊H / m / b ^ 2⌋₊ : ℝ) ^ 2 * (delta H l ^ 2) ^ 2 := by
  have h : 0 < H := by linarith
  unfold delta
  refine ⟨shifts_size hH hm hm' ha ha' (by linarith) hf,?_⟩
  rw [sq (H ^ (-1 / 8 + l)), ← Real.rpow_add h]
  exact shifts_size hH hm hm' hb hb' (by linarith) hg

theorem ordinary_sizes {H : ℝ} (hH : 1 ≤ H) :
    1 ≤ 64 * (⌊H ^ (1/16 : ℝ)⌋₊ : ℝ) ^ 2 * zeroDelta H ^ 2 ∧
    1 ≤ 64 * (⌊H ^ (1/16 : ℝ)⌋₊ : ℝ) ^ 2 * (zeroDelta H ^ 2) ^ 2 := by
  have h : 0 < H := by linarith
  let x := H ^ (1/16 : ℝ)
  let t : ℝ := ⌊x⌋₊
  have hx : 1 ≤ x := Real.one_le_rpow hH (by norm_num)
  have ht : 1 ≤ t := by
    have : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    dsimp [t]; exact_mod_cast this
  have hxt : x ≤ 8 * t := by
    have : x < t + 1 := Nat.lt_floor_add_one x
    linarith
  have hd : 0 ≤ zeroDelta H := by unfold zeroDelta; positivity
  have hi : zeroDelta H ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hH (by norm_num)
  have he : x * zeroDelta H ^ 2 = 1 := by
    unfold x zeroDelta
    rw [sq, ← Real.rpow_add h, ← Real.rpow_add h]
    norm_num
  have h₁ := mul_le_mul_of_nonneg_right hxt (sq_nonneg (zeroDelta H))
  rw [he] at h₁
  have h₂ : 1 ≤ 8 * t * zeroDelta H :=
    h₁.trans (mul_le_mul_of_nonneg_left (show zeroDelta H ^ 2 ≤ zeroDelta H by nlinarith) (by linarith))
  constructor
  · exact (one_le_pow₀ h₂ (n := 2)).trans_eq (by dsimp [t,x]; ring)
  · exact (one_le_pow₀ h₁ (n := 2)).trans_eq (by dsimp [t,x]; ring)

end BeyondBox.CubicFourier
