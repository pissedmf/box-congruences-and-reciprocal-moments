module

public import BeyondBox.CrossModuli.Modulus

/-!
# Assigned projective roots and their exact weights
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

def agrees (x : Choice A B) (p : ℕ) (r : Root) : Prop :=
  ∀ i, p ∈ (x (some i)).primeFactors → paint A B p r = label A B i

def seeds (x : Choice A B) := restricted A B (agrees x) (modulus x)

variable {L p : ℕ} {x : Choice A B} {i : Label A B} {r : Root}
  (h : Eligible L x)

include h in
theorem eligible_factor (hp : p ∈ (x (some i)).primeFactors) :
    p ∈ (modulus x).primeFactors :=
  Nat.primeFactors_mono (dvd_prod_of_mem (fun j => x (some j)) (mem_univ i)) h.pos.ne' hp

include h in
theorem seed_at (hr : r ∈ seeds x) (hp : p ∈ (x (some i)).primeFactors) :
    paint A B p (down p r) = label A B i :=
  (restricted_mem.mp hr).2 p (eligible_factor h hp) i hp

include h in
theorem seed_prime (hp : p ∈ (x (some i)).primeFactors) :
    (restricted A B (agrees x) p).card = (colors hd).r p (label A B i) := by
  have hpp := (Nat.mem_primeFactors.mp hp).1
  apply congrArg Finset.card
  ext t
  rw [restricted_mem,mem_filter,root_mem]
  refine and_congr_right fun ht => ?_
  have hdown : down p t = t := by
    simp [down,Nat.gcd_eq_right ht.2.1,Nat.mod_eq_of_lt ht.2.2.2.1]
  simp only [hpp.primeFactors,mem_singleton,forall_eq,hdown]
  constructor
  · exact fun he => he i hp
  · intro he j hj
    rw [Option.some.inj (h.distinct hj hp)]
    exact he

include h in
theorem seed_weight : ((seeds x).card:ℝ) = mass (rootsAt hd) x := by
  have hs : (↑(univ : Finset (Label A B)) : Set (Label A B)).PairwiseDisjoint
      (fun i => (x (some i)).primeFactors) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj => hij (Option.some.inj (h.distinct hi hj))
  have he : (seeds x).card =
      ∏ p ∈ (modulus x).primeFactors, (restricted A B (agrees x) p).card := by
    rw [seeds,restricted_factorization A B _ h.pos]
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.factorization_eq_one_of_squarefree h.split.2.2
      (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1,pow_one]
  have hu := product_primes (fun i => x (some i)) (fun i => (h.rough (some i)).pos)
  change (modulus x).primeFactors = _ at hu
  rw [he,hu,prod_biUnion hs,Nat.cast_prod,mass,Fintype.prod_option]
  have hj : value (rootsAt hd none) (x none) = 1 := by simp [value,rootsAt]
  rw [hj,one_mul]
  refine prod_congr rfl fun i _ => ?_
  rw [value]
  exact congrArg Nat.cast (prod_congr rfl fun p hp => seed_prime hd h hp)

end BeyondBox.CrossModuli
