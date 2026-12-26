module

public import BeyondBox.Thin.Exceptional

/-!
# Bounding multiplicity when the moved prime depends on one coordinate
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins
open Tail (top gap)

namespace Thin

variable {A B C D X J V U H P β Δ δ ε K W R b k t : ℝ}
  {s : Finset Point} {r : ℚ} {p i n j : ℕ} {v : Point}

open BeyondBox.Pairs.Dilation (sample tile)
open scoped Topology

variable {c u F Z Y q : ℝ} {S T E M : Finset ℕ} {w m d : ℕ}
  {L : Finset (ℕ × ℕ)}

variable {i' j' : ℕ}

abbrev Pair := ℕ × ℕ

def shift (p : ℕ) (x : Pair) : Pair := (x.1/p,p*x.2)

theorem shift_prod {x : Pair} (h : p ∣ x.1) :
    (shift p x).1 * (shift p x).2 = x.1*x.2 := by
  change x.1/p*(p*x.2) = x.1*x.2
  rw [← mul_assoc,Nat.div_mul_cancel h]

theorem shift_inj {x y : Pair} (h : p ∣ x.1) (h' : p ∣ y.1)
    (hp : 0 < p) (he : shift p x = shift p y) : x = y := by
  refine Prod.ext ?_ (Nat.eq_of_mul_eq_mul_left hp (congrArg Prod.snd he))
  exact (Nat.div_mul_cancel h).symm.trans
    ((congrArg (fun z => z.1*p) he).trans (Nat.div_mul_cancel h'))

theorem bounded (hw : 0 < w) (h : (w.divisors.card:ℝ) ≤ exp (20*J)) :
    (w.primeFactors.card:ℝ) ≤ 40*J := by
  have hp : 0 < (w.divisors.card:ℝ) := by
    exact_mod_cast card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hw.ne'⟩
  have he := (factors hw).trans ((log_le_log hp h).trans_eq (log_exp _))
  nlinarith [log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) w.primeFactors.card]

theorem inverse {f : Pair → ℕ} (hp : ∀ x ∈ L, Nat.Prime (f x) ∧ f x ∣ x.1)
    (ht : ∀ x ∈ L, 0 < x.1*x.2 ∧ ((x.1*x.2).divisors.card:ℝ) ≤ exp (20*J)) :
    (L.card:ℝ) ≤ 40*J * (L.image (fun x => shift (f x) x)).card := by
  let g (x : Pair) := shift (f x) x
  have hh := sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem g hx) (fun _ => (1:ℝ))
    (s:=L)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  rw [← hh,mul_comm (40*J),← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro y hy
  have hm (x) (hx : x ∈ L.filter fun x => g x = y) : y.1*y.2 = x.1*x.2 := by
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rw [← he]; exact shift_prod (hp x hx).2
  have hi : (L.filter fun x => g x = y).card ≤ (y.1*y.2).primeFactors.card := by
    apply card_le_card_of_injOn f
    · intro x hx
      rw [hm x hx]
      obtain ⟨hx,_⟩ := mem_filter.mp hx
      exact Nat.mem_primeFactors.mpr ⟨(hp _ hx).1,dvd_mul_of_dvd_left (hp _ hx).2 _,
        (ht _ hx).1.ne'⟩
    intro x hx z hz he
    obtain ⟨hx,h₁⟩ := mem_filter.mp hx
    obtain ⟨hz,h₂⟩ := mem_filter.mp hz
    have he' := h₁.trans h₂.symm
    unfold g at he'
    rw [he] at he'
    exact shift_inj (he ▸ (hp _ hx).2) (hp _ hz).2 (hp _ hz).1.pos he'
  refine (Nat.cast_le.mpr hi).trans ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  rw [show (g x).1*(g x).2 = x.1*x.2 from shift_prod (hp x hx).2]
  exact bounded (ht x hx).1 (ht x hx).2

end Thin

end BeyondBox.Pairs
