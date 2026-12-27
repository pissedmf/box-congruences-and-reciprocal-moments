module

public import BeyondBox.GranvilleCount.Separate
public import BeyondBox.GranvilleCount.Fraction
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.ZMod.Basic

/-!
# Uniform bounds at every prime, using only finite congruences
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.GranvilleCount

def modPoly (f : ℤ[X]) (q : ℕ) := f.map (Int.castRingHom (ZMod q))

def modRoots (f : ℤ[X]) (q : ℕ) : Finset (ZMod q) :=
  if h : q = 0 then ∅ else
    let : NeZero q := ⟨h⟩
    univ.filter (fun z ↦ (modPoly f q).eval z = 0)

variable {p c s q : ℕ} {x : ℤ} {f : ℤ[X]}

theorem int_eval (R : Type*) [CommRing R] (f : ℤ[X]) (x : ℤ) :
    (f.map (Int.castRingHom R)).eval (x:R) = ((f.eval x:ℤ):R) :=
  eval_map_apply (p := f) (Int.castRingHom R) x

theorem int_eval_zero (f : ℤ[X]) (q : ℕ) (x : ℤ) :
    (modPoly f q).eval (x:ZMod q) = 0 ↔ (q:ℤ) ∣ f.eval x := by
  rw [modPoly, int_eval, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem mem_modRoots [NeZero q] (z : ZMod q) :
    z ∈ modRoots f q ↔ (modPoly f q).eval z = 0 := by
  rw [modRoots, dite_eq_right (NeZero.ne q), mem_filter, and_iff_right (mem_univ _)]

theorem cast_modRoots (hp : p.Prime) (s : ℕ) (x : ℤ) :
    (x : ZMod (p^s)) ∈ modRoots f (p^s) ↔ (p:ℤ)^s ∣ f.eval x := by
  let : NeZero (p^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [mem_modRoots, int_eval_zero, Nat.cast_pow]

theorem DerivativeCap.bound (h : DerivativeCap f p c) (hp : p.Prime) (hs : c < s)
    (U : Finset (ZMod (p^(c+1))))
    (hU : ∀ x : ℤ, (p:ℤ)^s ∣ f.eval x → (x:ZMod (p^(c+1))) ∈ U) :
    (modRoots f (p^s)).card ≤ U.card * p^c := by
  have nz (i : ℕ) : NeZero (p^i) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let hd : p^(s-c) ∣ p^s := pow_dvd_pow p (Nat.sub_le s c)
  let F := (ZMod.castHom hd (ZMod (p^(s-c)))).toAddMonoidHom
  let S := modRoots f (p^s)
  let T := S.image F
  have ht (z : ZMod (p^(s-c))) (hz : z ∈ T) :
      ∃ x : ℤ, (p:ℤ)^s ∣ f.eval x ∧ (x:ZMod (p^(s-c))) = z := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨x,rfl⟩ := ZMod.intCast_surjective x
    exact ⟨x,(cast_modRoots hp s x).mp hx,(map_intCast (ZMod.castHom hd (ZMod (p^(s-c)))) x).symm⟩
  choose! lift hl he using ht
  have hu : T.card ≤ U.card := by
    refine card_le_card_of_injOn (fun z ↦ (lift z:ZMod (p^(c+1))))
      (fun z hz ↦ hU (lift z) (hl z hz)) ?_
    intro z hz w hw heq
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd, Nat.cast_pow] at heq
    rw [← he z hz, ← he w hw, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd, Nat.cast_pow]
    exact h.separate hp hs (hl z hz) (hl w hw) heq
  let B := (univ : Finset (ZMod (p^s))).filter (fun z ↦ F z ∈ T)
  have hb : S ⊆ B := fun z hz ↦ mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ hz⟩
  have heq := card_projection F (ZMod.castHom_surjective hd)
    (s := B) (t := T) (fun z ↦ by simp [B])
  rw [ZMod.card, ZMod.card] at heq
  refine (card_le_card hb).trans (Nat.le_of_mul_le_mul_right ?_ (pow_pos hp.pos (s-c)))
  rw [heq, mul_assoc, ← pow_add, Nat.add_sub_of_le hs.le]
  exact Nat.mul_le_mul_right _ hu

theorem DerivativeCap.uniform (h : DerivativeCap f p c) (hp : p.Prime) (s : ℕ) :
    (modRoots f (p^s)).card ≤ p^(2*c+1) := by
  have nz (i : ℕ) : NeZero (p^i) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases hs : c < s
  · have h' := h.bound hp hs univ (fun _ _ ↦ mem_univ _)
    rw [card_univ, ZMod.card, ← pow_add, show c+1+c = 2*c+1 by omega] at h'
    exact h'
  · refine (card_le_univ _).trans ?_
    rw [ZMod.card]
    exact Nat.pow_le_pow_right hp.pos (by omega)

theorem Simple.mod_nonzero (h : Simple f p) : modPoly f p ≠ 0 := by
  intro he
  apply h 0
  · rw [← int_eval_zero, he, eval_zero]
  · rw [← int_eval_zero, modPoly, ← derivative_map]
    change (modPoly f p).derivative.eval _ = _
    rw [he, derivative_zero, eval_zero]

theorem Simple.prime_bound (h : Simple f p) (hp : p.Prime) :
    (modRoots f p).card ≤ f.natDegree := by
  let : Fact p.Prime := ⟨hp⟩
  have hsub : modRoots f p ⊆ (modPoly f p).roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, mem_roots h.mod_nonzero]
    exact (mem_modRoots z).mp hz
  exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    ((modPoly f p).card_roots'.trans natDegree_map_le))

theorem Simple.upper (h : Simple f p) (hp : p.Prime) (hs : 0 < s) :
    (modRoots f (p^s)).card ≤ (modRoots f p).card := by
  have h' := (simple_iff.mp h).bound hp hs (modRoots f (p^(0+1))) (fun x hx ↦
    (cast_modRoots hp (0+1) x).mpr (dvd_trans (pow_dvd_pow _ hs) hx))
  have he : (fun q ↦ (modRoots f q).card) (p^(0+1)) = (modRoots f p).card :=
    congrArg (fun q ↦ (modRoots f q).card) (pow_one p)
  rw [pow_zero,mul_one] at h'
  exact h'.trans_eq he

end BeyondBox.GranvilleCount
