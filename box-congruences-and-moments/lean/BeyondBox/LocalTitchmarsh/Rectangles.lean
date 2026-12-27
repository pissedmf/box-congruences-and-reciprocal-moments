module

public import BeyondBox.LocalTitchmarsh.Enlarge
public import BeyondBox.LocalTitchmarsh.Hull

/-!
# Forgetting latent Euler factors while retaining all observed exponents
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open BeyondBox.SiftTuples

variable {U V : Finset ℕ}

def includePrime (h : U ⊆ V) (p : U) : V := ⟨p.val, h p.prop⟩

/-- Independence over all primes in V, followed by the exact marginal at the subset U.
The unobserved columns may include the small cutoff needed to tilt the integer model. -/
theorem project_columns {α : Type*} [Fintype α] (h : U ⊆ V)
    (w : V → α → ℝ) (hw : ∀ p, ∑ z, w p z = 1) (y : U → α) :
    (∑ x : V → α, if x ∘ includePrime h = y then ∏ p, w p (x p) else 0) =
      ∏ p, w (includePrime h p) (y p) := by
  let g (p : V) (z : α) := if ht : p.val ∈ U then
    (if z = y ⟨p.val, ht⟩ then w p z else 0) else w p z
  have he (x : V → α) : (if x ∘ includePrime h = y then ∏ p, w p (x p) else 0) =
      ∏ p, g p (x p) := by
    split
    next hxy =>
      refine prod_congr rfl fun p _ => ?_
      by_cases ht : p.val ∈ U
      · have hz : x p = y ⟨p.val, ht⟩ := congrFun hxy ⟨p.val, ht⟩
        simp [g, ht, hz]
      · simp [g, ht]
    next hxy =>
      obtain ⟨p, hp⟩ := Function.ne_iff.mp hxy
      symm
      apply prod_eq_zero (mem_univ (includePrime h p))
      have ht : (includePrime h p).val ∈ U := p.prop
      change x (includePrime h p) ≠ y ⟨(includePrime h p).val, ht⟩ at hp
      simp [g, ht, hp]
  simp_rw [he]
  rw [← Fintype.prod_sum]
  let T := univ.filter fun p : V => p.val ∈ U
  have hrest : ∏ p ∈ T, ∑ z, g p z = ∏ p, ∑ z, g p z := by
    refine prod_subset (filter_subset _ _) fun p hp ht => ?_
    have hu : p.val ∉ U := fun hm => ht (mem_filter.mpr ⟨hp, hm⟩)
    simp [g, hu, hw]
  rw [← hrest]
  symm
  refine prod_bij (fun p _ => includePrime h p) ?_ ?_ ?_ ?_
  · exact fun p _ => mem_filter.mpr ⟨mem_univ _, p.prop⟩
  · exact fun _ _ _ _ he => Subtype.ext (congrArg (fun v : V => v.val) he)
  · exact fun p hp => ⟨⟨p.val, (mem_filter.mp hp).2⟩, mem_univ _, rfl⟩
  · intro p _
    have ht : (includePrime h p).val ∈ U := p.prop
    simp [g, ht]
    rfl

variable {ι : Type*} {C : ℕ} {a b : ι → ℕ}

def restrictCap (h : U ⊆ V) (z : Capped ι V C) : Capped ι U C :=
  (z.1 ∘ includePrime h, z.2)

theorem restrict_clip (h : U ⊆ V) (x : ι → ℕ) :
    restrictCap h (clip C (valuationOf V x)) = clip C (valuationOf U x) := rfl

variable [Fintype ι] [Nonempty ι]

theorem marginal_atom (h : U ⊆ V) (hp : ∀ p ∈ V, Nat.Prime p)
    (hc : 0 < C) (k : V → Kind) {y : Valuations ι U} (hy : belowCap C y) :
    push univ (fun z => liftCap (restrictCap h z))
      (jointLaw (C := C) k (fun _ => True)) y = exponentLaw (k ∘ includePrime h) y := by
  have he (x : V → ι → Fin (C+1)) (b : ι → Bool) :
      liftCap (restrictCap h (x, b)) = y ↔
        x ∘ includePrime h = (clip C y).1 ∧ b = y.2 := by
    rw [lift_iff hy, Prod.ext_iff]
    rfl
  rw [push, Fintype.sum_prod_type]
  simp only [he, jointLaw, independent, phaseLaw, ite_true]
  have hi (x : V → ι → Fin (C+1)) (b : ι → Bool) (f : ℝ) :
      (if x ∘ includePrime h = (clip C y).1 ∧ b = y.2 then f else 0) =
        (if b = y.2 then if x ∘ includePrime h = (clip C y).1 then f else 0 else 0) := by
    split_ifs <;> first | rfl | tauto
  have hmul (P : Prop) [Decidable P] (u v : ℝ) :
      (if P then u * v else 0) = (if P then u else 0) * v := by split <;> simp
  simp_rw [hi, Fintype.sum_ite_eq', hmul, ← sum_mul]
  have ht := project_columns h (fun p : V => tilted (ι := ι) (k p) p.val C)
    (fun p => tilted_sum (hp p p.prop) hc (k p)) (clip C y).1
  unfold exponentLaw
  refine congrArg (· * fairSigns y.2) (Eq.trans ?_ (ht.trans (prod_congr rfl fun p _ => ?_)))
  · exact sum_congr rfl fun x _ => by split_ifs <;> rfl
  · exact tilt_clip hy _ p

theorem LocalInput.marginal {k : V → Kind} {v : (ι → ℕ) → ℝ}
    (d : LocalInput a b V C k v) (h : U ⊆ V)
    (S : ℝ) (A : Finset (Valuations ι U)) :
    (∑ y ∈ A, |push (box a b) (valuationOf U) v y -
      volume a b * S * exponentLaw (k ∘ includePrime h) y|) ≤ d.atomCost S := by
  obtain ⟨D, hd, ha⟩ := cap_exists A C
  let e := d.enlarge hd.le
  have hp : ∀ p ∈ V, Nat.Prime p := fun p h => d.primes (Classical.arbitrary ι) p (d.covers _ h)
  have ht := small_model e.primes e.ordered e.positive e.coord e.covers k e.keep e.allShift
    S A (fun z => liftCap (restrictCap h z)) v e.nonneg e.weight e.truncation
  refine le_trans (le_of_eq (sum_congr rfl fun y hy => ?_)) ht
  rw [marginal_atom h hp e.positive k (ha y hy)]
  refine congrArg (fun x => |x - _|) ?_
  refine sum_congr rfl fun x hx => ?_
  have hx' : ∀ i, 0 < x i := fun i => (Nat.zero_le _).trans_lt
    (mem_Ioc.mp (Fintype.mem_piFinset.mp hx i)).1
  by_cases hi : valuationOf U x = y <;>
    simp [clipped_record e.covers x hx', restrict_clip, lift_clip_iff (ha y hy), hi]

end BeyondBox.LocalTitchmarsh

end

/-!
# Ordered tuples, true interval volumes and the model on a real rectangle
-/

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open BeyondBox.SiftTuples

variable {ι : Type*} [Fintype ι] {J : ι → Segment} {Ω : Finset (Option ι → ℕ)} {q : ℕ}

theorem atom_at_modulus {γ : Type*} (hΩ : ∀ x, inside J x → place q x ∈ Ω)
    (w : (Option ι → ℕ) → ℝ) (label : (ι → ℕ) → γ) (y : γ) :
    (∑ t : Ω, if t.val none = q ∧ inside J (sides t.val) ∧ label (sides t.val) = y
      then w t.val else 0) =
      push (box (lower J) (upper J)) label (fun x => w (place q x)) y := by
  refine Eq.trans ?_ (sum_at_modulus hΩ fun t =>
    if label (sides t) = y then w t else 0)
  exact sum_congr rfl fun t _ => by split_ifs <;> first | rfl | tauto

/-- Changing the box volume in the model costs at most the scalar error, independently
of the number of observed valuation atoms. -/
theorem atom_volume_error {γ : Type*} {p : γ → ℝ} (hp : ∀ y, 0 ≤ p y)
    (hs : HasSum p 1) (A : Finset γ) (V W S : ℝ) :
    (∑ y ∈ A, |V * S * p y - W * S * p y|) ≤ |V - W| * |S| := by
  have h : ∑ y ∈ A, p y ≤ 1 := (hs.summable.sum_le_tsum A (fun y _ => hp y)).trans_eq hs.tsum_eq
  simp only [← sub_mul, abs_mul, abs_of_nonneg (hp _), ← mul_sum]
  exact mul_le_of_le_one_right (by positivity) h

variable [Nonempty ι] {C : ℕ} {U : Finset ℕ} {k : U → Kind} {w : (Option ι → ℕ) → ℝ}

theorem rectangular_atoms {V : Finset ℕ} {l : V → Kind} (h : U ⊆ V) (hΩ : ∀ x, inside J x → place q x ∈ Ω)
    (hp : ∀ p ∈ U, Nat.Prime p)
    (d : LocalInput (lower J) (upper J) V C l (fun x => w (place q x)))
    (A : Finset (Valuations ι U)) (S : ℝ) :
    (∑ y ∈ A, |(∑ t : Ω, if t.val none = q ∧ inside J (sides t.val) ∧
        valuationOf U (sides t.val) = y then w t.val else 0) -
      realVolume J * S * exponentLaw (l ∘ includePrime h) y|) ≤ d.atomCost S +
        |volume (lower J) (upper J) - realVolume J| * |S| := by
  have he (y : Valuations ι U) : (∑ t : Ω, if t.val none = q ∧ inside J (sides t.val) ∧
      valuationOf U (sides t.val) = y then w t.val else 0) =
      push (box (lower J) (upper J)) (valuationOf U) (fun x => w (place q x)) y := by
    refine Eq.trans ?_ (atom_at_modulus hΩ w (valuationOf U) y)
    exact sum_congr rfl fun t _ => by split_ifs <;> rfl
  simp_rw [he]
  refine le_trans ?_ (add_le_add (d.marginal h S A)
    (atom_volume_error (exponentLaw_nonneg (ι := ι) hp (l ∘ includePrime h)) (exponentLaw_mass hp (l ∘ includePrime h)) A
      (volume (lower J) (upper J)) (realVolume J) S))
  rw [← sum_add_distrib]
  exact sum_le_sum fun y _ => abs_sub_le _ _ _

theorem rectangular_mass (hΩ : ∀ x, inside J x → place q x ∈ Ω)
    (d : LocalInput (lower J) (upper J) U C k (fun x => w (place q x))) (S : ℝ) :
    |(∑ t : Ω, if t.val none = q ∧ inside J (sides t.val) then w t.val else 0) -
      realVolume J * S| ≤ d.massCost S + |volume (lower J) (upper J) - realVolume J| * |S| := by
  rw [sum_at_modulus hΩ]
  refine (abs_sub_le _ _ _).trans (add_le_add (d.mass S) ?_)
  rw [← sub_mul, abs_mul]

end BeyondBox.LocalTitchmarsh
