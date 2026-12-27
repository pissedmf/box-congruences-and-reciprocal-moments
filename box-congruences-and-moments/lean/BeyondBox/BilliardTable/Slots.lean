module

public import BeyondBox.BilliardTable.Factors

/-!
# The two-to-one map from admissible triples to products
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw BeyondBox.Pairs BeyondBox.Pairs.PrimeBins

abbrev Triple := (_ : ℕ) × (_ : ℕ) × ℕ

def slots (i a : ℕ) (D F : Finset ℕ) : Finset Triple :=
  D.sigma fun d => (choices i d \ F).sigma fun p => choices i (a / d) \ insert p F

def value (a : ℕ) (t : Triple) := a * (t.2.1 * t.2.2)

def pieces (i a : ℕ) (D F : Finset ℕ) : Finset ℕ := (slots i a D F).image (value a)

variable {i a n d p q : ℕ} {D F : Finset ℕ} {z : ℝ}

theorem mem_slots :
    (⟨d, p, q⟩ : Triple) ∈ slots i a D F ↔
      d ∈ D ∧ p ∈ choices i d ∧ p ∉ F ∧ q ∈ choices i (a / d) ∧ q ≠ p ∧ q ∉ F := by
  simp [slots, and_assoc]

theorem pieces_spec (ha : Small i z a) (hs : Scale i z) (hD : Selection a D)
    (hn : n ∈ pieces i a D F) :
    Balanced i n ∧ ∃ p q : ℕ, n = a * (p*q) ∧ p.Prime ∧ q.Prime ∧
      z < p ∧ z < q ∧ p ∉ F ∧ q ∉ F := by
  obtain ⟨⟨d,p,q⟩, ht, rfl⟩ := mem_image.mp hn
  obtain ⟨hd,hp,hpF,hq,_,hqF⟩ := mem_slots.mp ht
  have hd' := hD.divides d hd
  obtain ⟨pp,hl₁,h₁⟩ := ha.spec hs hd' hp
  obtain ⟨pq,hl₂,h₂⟩ := ha.spec hs (Nat.div_dvd_of_dvd hd') hq
  refine ⟨⟨d*p, a/d*q, ?_, h₁.1, h₁.2, h₂⟩, p, q, rfl, pp, pq, hl₁, hl₂, hpF, hqF⟩
  change a * (p*q) = _
  rw [mul_mul_mul_comm d p (a / d) q, Nat.mul_div_cancel' hd']

theorem pieces_mono (i a : ℕ) (D F : Finset ℕ) : pieces i a D F ⊆ pieces i a D ∅ := by
  apply image_mono
  rintro ⟨d,p,q⟩ ht
  obtain ⟨hd,hp,_,hq,hn,_⟩ := mem_slots.mp ht
  exact mem_slots.mpr ⟨hd,hp,notMem_empty _,hq,hn,notMem_empty _⟩

theorem slots_bound (ha : Small i z a) (hs : Scale i z) (hD : Selection a D)
    (F : Finset ℕ) :
    (slots i a D F).card ≤ (pieces i a D F).card * 2 := by
  let f (t : Triple) := (value a t, decide (t.2.1 < t.2.2))
  have hm : Set.MapsTo f ↑(slots i a D F) ↑(pieces i a D F ×ˢ (univ : Finset Bool)) :=
    fun t ht => mem_product.mpr ⟨mem_image_of_mem (value a) ht, mem_univ _⟩
  suffices Set.InjOn f ↑(slots i a D F) by
    simpa using card_le_card_of_injOn f hm this
  rintro ⟨d,p,q⟩ ht ⟨e,r,s⟩ hu he
  obtain ⟨hd,hp,_,hq,hn,_⟩ := mem_slots.mp ht
  obtain ⟨he',hr,_,hs',hn',_⟩ := mem_slots.mp hu
  have pp := (ha.spec hs (hD.divides d hd) hp).1
  have pr := (ha.spec hs (hD.divides e he') hr).1
  have ps := (ha.spec hs (Nat.div_dvd_of_dvd (hD.divides e he')) hs').1
  have hprod : p * q = r * s := Nat.eq_of_mul_eq_mul_left ha.pos (congrArg Prod.fst he)
  have hdir : decide (p < q) = decide (r < s) := congrArg Prod.snd he
  have hpr : p = r := by
    have hdv : p ∣ r*s := hprod ▸ dvd_mul_right p q
    rcases pp.dvd_mul.mp hdv with h | h
    · exact (Nat.prime_dvd_prime_iff_eq pp pr).mp h
    obtain rfl : p = s := (Nat.prime_dvd_prime_iff_eq pp ps).mp h
    rw [mul_comm r] at hprod
    obtain rfl : q = r := Nat.eq_of_mul_eq_mul_left pp.pos hprod
    simp only [decide_eq_decide] at hdir
    omega
  subst r
  obtain rfl : q = s := Nat.eq_of_mul_eq_mul_left pp.pos hprod
  obtain rfl := hD.unique ha hd he' hp hr
  rfl

end BeyondBox.BilliardTable
