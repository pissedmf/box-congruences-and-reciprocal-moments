module

public import BeyondBox.MultiplierMoment.Family
public import BeyondBox.MultiplierMoment.Initial

/-!
# Trilinear interval observables, prefixes and selected maxima
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment

variable {M N K H q : ℕ} {α : Type*}

def value (w : ℤ → ℤ → ℤ → ℝ) (I J L : Finset ℤ) :=
  ∑ u ∈ I, ∑ v ∈ J, ∑ r ∈ L, w u v r

def indicator (q : ℕ) (a u v r : ℤ) : ℝ :=
  if a * u * v ≡ r [ZMOD q] then 1 else 0

def fluctuation (q : ℕ) (a : ℤ) (u v r : ℤ) : ℝ :=
  indicator q a u v r - (∑ b ∈ units q, indicator q b u v r) / q.totient

def discrepancy (q : ℕ) (a u v r : ℤ) : ℝ :=
  indicator q a u v r - 1 / q

theorem value_raw (q : ℕ) (a : ℤ) (I J L : Finset ℤ) :
    value (indicator q a) I J L = F q a I J L := by
  rw [F, ← sum_boole]
  simp only [value, indicator, sum_product]

theorem value_fluctuation (q : ℕ) (a : ℤ) (I J L : Finset ℤ) :
    value (fluctuation q a) I J L = F q a I J L - mean q I J L := by
  simp only [value, fluctuation, sum_sub_distrib, ← sum_div]
  rw [← value_raw, mean]
  simp_rw [← value_raw]
  unfold value
  rw [sum_comm (s := units q) (t := I)]
  simp_rw [sum_comm (s := units q) (t := J), sum_comm (s := units q) (t := L)]

theorem value_discrepancy (q : ℕ) (a : ℤ) (I J L : Finset ℤ) :
    value (discrepancy q a) I J L = F q a I J L - D q I.card J.card L.card := by
  rw [← value_raw]
  simp only [value, discrepancy, sum_sub_distrib, sum_const, nsmul_eq_mul, D]
  ring

theorem prefix_sum {g : Finset ℤ → ℝ} (w : ℤ → ℝ) (he : ∀ I, g I = ∑ z ∈ I, w z) :
    Prefixes g := by
  constructor
  · rw [he, sum_empty]
  intro l r hl
  have hu : Ioc (l : ℤ) r ∪ initial l = initial r := by
    ext x; rw [mem_union, mem_Ioc, mem_initial, mem_initial]; omega
  have hd : Disjoint (Ioc (l : ℤ) r) (initial l) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have := mem_Ioc.mp hx
    have := mem_initial.mp hy
    omega
  rw [he, he, he, ← hu, sum_union hd, add_sub_cancel_right]

theorem value_left (w : ℤ → ℤ → ℤ → ℝ) (J L : Finset ℤ) :
    Prefixes (fun I => value w I J L) :=
  prefix_sum (fun u => ∑ v ∈ J, ∑ r ∈ L, w u v r) (fun _ => rfl)

theorem value_middle (w : ℤ → ℤ → ℤ → ℝ) (I L : Finset ℤ) :
    Prefixes (fun J => value w I J L) :=
  prefix_sum (fun v => ∑ u ∈ I, ∑ r ∈ L, w u v r) (fun _ => sum_comm)

theorem value_right (w : ℤ → ℤ → ℤ → ℝ) (I J : Finset ℤ) :
    Prefixes (fun L => value w I J L) := by
  refine prefix_sum (fun r => ∑ u ∈ I, ∑ v ∈ J, w u v r) ?_
  intro L
  rw [value, sum_comm (s := L) (t := I)]
  simp_rw [sum_comm (s := L) (t := J)]

theorem prefix_control {I : Finset ℤ} {B : ℝ} {g : Finset ℤ → ℝ} (hg : Prefixes g)
    (hI : Interval I) (hi : I ⊆ initial M) (hh : ∀ n ≤ M, |g (initial n)| ≤ B) :
    |g I| ≤ 2 * B := by
  obtain ⟨l, r, h1, h2, rfl⟩ := endpoints hI hi
  rw [hg.add _ _ h1, two_mul]
  exact (abs_sub _ _).trans (add_le_add (hh r h2) (hh l (h1.trans h2)))

theorem all_intervals (w : ℤ → ℤ → ℤ → ℝ) {B : ℝ}
    (h : ∀ m ≤ M, ∀ n ≤ N, ∀ k ≤ K, |value w (initial m) (initial n) (initial k)| ≤ B)
    {I J L : Finset ℤ} (hI : Interval I) (hi : I ⊆ initial M)
    (hJ : Interval J) (hj : J ⊆ initial N) (hL : Interval L) (hl : L ⊆ initial K) :
    |value w I J L| ≤ 8 * B := by
  rw [show 8 * B = 2 * (2 * (2 * B)) by ring]
  refine prefix_control (g := fun I => value w I J L) (value_left w J L) hI hi fun m hm => ?_
  refine prefix_control (g := fun J => value w (initial m) J L) (value_middle w (initial m) L) hJ hj fun n hn => ?_
  exact prefix_control (value_right w (initial m) (initial n)) hL hl (h m hm n hn)

def InWindow (I : Finset ℤ) (M : ℕ) := Interval I ∧ I ⊆ initial M

theorem three_max (w : α → ℤ → ℤ → ℤ → ℝ) (s : Finset α) {B : ℝ}
    (hM : M < 2 ^ H) (hN : N < 2 ^ H) (hK : K < 2 ^ H)
    (h : ∀ S A, Family M S A → ∀ U C, Family N U C → ∀ V E, Family K V E →
      (∑ i ∈ S, ∑ j ∈ U, ∑ k ∈ V, ∑ a ∈ s, value (w a) (A i) (C j) (E k) ^ 2) ≤ B)
    (I J L : α → Finset ℤ)
    (hI : ∀ a ∈ s, InWindow (I a) M) (hJ : ∀ a ∈ s, InWindow (J a) N)
    (hL : ∀ a ∈ s, InWindow (L a) K) :
    (∑ a ∈ s, value (w a) (I a) (J a) (L a) ^ 2) ≤ (4 * (H : ℝ)^2)^3 * B := by
  let C := 4 * (H : ℝ)^2
  rw [show (4 * (H : ℝ)^2)^3 * B = C * (C * (C * B)) by unfold C; ring]
  refine maximal_lift s (fun a A => value (w a) A (J a) (L a))
    (fun a => value_left _ _ _) hM ?_ I hI
  intro S A hs
  rw [← sum_product S s (fun p => value (w p.2) (A p.1) (J p.2) (L p.2) ^ 2)]
  refine maximal_lift (S ×ˢ s) (fun p D => value (w p.2) (A p.1) D (L p.2))
    (fun _ => value_middle _ _ _) hN ?_ (fun p => J p.2)
    (fun p hp => hJ p.2 (mem_product.mp hp).2)
  intro U D hu
  rw [← sum_product U (S ×ˢ s) (fun p => value (w p.2.2) (A p.2.1) (D p.1) (L p.2.2) ^ 2)]
  refine maximal_lift (U ×ˢ (S ×ˢ s)) (fun p E => value (w p.2.2) (A p.2.1) (D p.1) E)
    (fun _ => value_right _ _ _) hK ?_ (fun p => L p.2.2)
    (fun p hp => hL p.2.2 (mem_product.mp (mem_product.mp hp).2).2)
  intro V E hv
  simp only [sum_product]
  rw [sum_comm (s := V) (t := U)]
  simp_rw [sum_comm (s := V) (t := S)]
  rw [sum_comm (s := U) (t := S)]
  exact h S A hs U D hu V E hv

end BeyondBox.MultiplierMoment
