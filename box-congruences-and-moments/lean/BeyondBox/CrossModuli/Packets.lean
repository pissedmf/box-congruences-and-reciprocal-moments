module

public import BeyondBox.CrossModuli.Ranges

/-!
# Summing the root counts and separating boxes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossModuli

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open BeyondBox.TwistCensus.Branch BeyondBox.TwistEuler

open BeyondBox.TwistCensus BeyondBox.CrossBase

variable {A B : ℤ} (hd : 4*A^3 + 27*B^2 ≠ 0)

def packet (L : ℕ) (s : Scale) (u : Sides A B) : Finset Triple :=
  ((survivors L (scales s u)).sigma seeds).image fun y => triple y.1 y.2

variable {s : Scale} {u : Sides A B} {L : ℕ} (hL : Large A B L)

theorem packet_mem {z : Triple} : z ∈ packet L s u ↔
    ∃ x ∈ survivors L (scales s u), ∃ r ∈ seeds x, triple x r = z := by
  rw [packet,mem_image]
  constructor
  · rintro ⟨⟨x,r⟩,h,he⟩
    exact ⟨x,(mem_sigma.mp h).1,r,(mem_sigma.mp h).2,he⟩
  · rintro ⟨x,hx,r,hr,he⟩
    exact ⟨⟨x,r⟩,mem_sigma.mpr ⟨hx,hr⟩,he⟩

include hd hL in
theorem packet_size :
    ((packet L s u).card:ℝ) =
      ∑ x ∈ survivors L (scales s u), mass (rootsAt hd) x := by
  rw [packet,card_image_of_injOn,card_sigma,Nat.cast_sum]
  · exact sum_congr rfl fun _ hx => seed_weight hd (eligible hx)
  · rintro ⟨x,r⟩ hx ⟨y,t⟩ hy he
    obtain ⟨hx,hr⟩ := mem_sigma.mp hx
    obtain ⟨hy,ht⟩ := mem_sigma.mp hy
    obtain ⟨rfl,rfl⟩ := recover hd hL (eligible hx) hr (eligible hy) ht he
    rfl

include hd hL in
theorem packet_bound (F : Family (rootsAt hd) L) (hu : Aligned s u)
    (hj : F.M ≤ s.J) (hm : ∀ i, F.M ≤ u i) :
    (∏ i, F.c i) * (s.J*s.R) / 2 ≤ (packet L s u).card := by
  have hs : ∀ i, F.M ≤ scales s u i := by
    rintro (_|i)
    · exact hj
    · exact hm i
  rw [packet_size hd hL,← hu.prod]
  exact F.lower hs hu.all_pos (slot_card hd)

def Apart (I : Finset (Sides A B)) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ∀ z : Label A B → ℕ,
    (∀ i, x i ≤ (z i:ℝ) ∧ (z i:ℝ) < 2*x i) →
    (∀ i, y i ≤ (z i:ℝ) ∧ (z i:ℝ) < 2*y i) → x = y

include hd hL in
theorem packets_disjoint (s : Scale) {I : Finset (Sides A B)} (hi : Apart I) :
    (↑I : Set (Sides A B)).PairwiseDisjoint (packet L s) := by
  intro u hu v hv hne
  apply disjoint_left.mpr
  intro z h₁ h₂
  obtain ⟨x,hx,r,hr,he⟩ := packet_mem.mp h₁
  obtain ⟨y,hy,t,ht,he'⟩ := packet_mem.mp h₂
  obtain ⟨hxy,_⟩ := recover hd hL (eligible hx) hr (eligible hy) ht (he.trans he'.symm)
  subst y
  exact hne (hi u hu v hv (fun i => x (some i))
    (fun i => bounds hx (some i)) (fun i => bounds hy (some i)))

end BeyondBox.CrossModuli
