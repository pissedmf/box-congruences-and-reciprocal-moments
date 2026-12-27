module

public import BeyondBox.GranvilleCount.Reverse
public import BeyondBox.GranvilleCount.ModRoots
public import Mathlib.Data.Nat.Totient

/-!
# The two disjoint primitive charts over a prime-power ring
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.GranvilleCount

variable {q n p s : ℕ} {f : ℤ[X]}

def down (p : ℕ) (hs : 0 < s) : ZMod (p^s) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p)

theorem unit_iff_down (hp : p.Prime) (hs : 0 < s) (z : ZMod (p^s)) :
    IsUnit z ↔ down p hs z ≠ 0 := by
  let : NeZero (p^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_natCast_iff_not_dvd_pow hp hs, map_natCast,
    ne_eq, ZMod.natCast_eq_zero_iff]

theorem unit_times (u : (ZMod q)ˣ) (z : ZMod q) :
    IsUnit ((u:ZMod q)*z) ↔ IsUnit z := by
  refine ⟨fun h ↦ ?_,u.isUnit.mul⟩
  simpa only [← mul_assoc,Units.inv_mul,one_mul] using (u⁻¹).isUnit.mul h

theorem charts_card [NeZero q] (f : ℤ[X]) (F : ZMod q → ZMod q → ZMod q)
    (P : ZMod q → Prop) [DecidablePred P]
    (he : ∀ (u : (ZMod q)ˣ) (z : ZMod q), F ((u:ZMod q)*z) u = 0 ↔ (modPoly f q).eval z = 0)
    (hp : ∀ (u : (ZMod q)ˣ) (z : ZMod q), P ((u:ZMod q)*z) ↔ P z) :
    ((univ : Finset (Residue q)).filter
      (fun v ↦ F v.1 v.2 = 0 ∧ IsUnit v.2 ∧ P v.1)).card =
      ((modRoots f q).filter P).card * q.totient := by
  rw [← ZMod.card_units_eq_totient, ← card_univ, ← card_product]
  symm
  refine card_bij (fun z _ ↦ ((z.2:ZMod q)*z.1,(z.2:ZMod q))) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hm,hP⟩ := mem_filter.mp (mem_product.mp hz).1
    exact mem_filter.mpr ⟨mem_univ _, (he z.2 z.1).mpr ((mem_modRoots _).mp hm),z.2.isUnit,
      (hp z.2 z.1).mpr hP⟩
  · rintro ⟨a,u⟩ _ ⟨b,v⟩ _ h
    have huv : u = v := Units.ext (congrArg Prod.snd h)
    subst v
    have he : (u:ZMod q)*a = (u:ZMod q)*b := congrArg Prod.fst h
    have hab := congrArg (fun t ↦ (↑(u⁻¹):ZMod q)*t) he
    simp only [← mul_assoc,Units.inv_mul,one_mul] at hab
    exact Prod.ext hab rfl
  · rintro ⟨a,b⟩ hz
    obtain ⟨-,h₀,hu,hP⟩ := mem_filter.mp hz
    change IsUnit b at hu
    obtain ⟨u,rfl⟩ := hu
    let z : ZMod q := (↑(u⁻¹):ZMod q)*a
    have h : (u:ZMod q)*z = a := by unfold z; rw [← mul_assoc,Units.mul_inv,one_mul]
    refine ⟨(z,u), mem_product.mpr ⟨mem_filter.mpr ⟨(mem_modRoots _).mpr ((he u z).mp ?_),
      (hp u z).mp ?_⟩, mem_univ _⟩,Prod.ext h rfl⟩
    · rw [h]
      exact h₀
    · rw [h]
      exact hP

theorem unit_mul_zero (u : (ZMod q)ˣ) (n : ℕ) (z : ZMod q) :
    (u:ZMod q)^n * z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have he := congrArg (fun t ↦ (↑(u⁻¹):ZMod q)^n*t) h
  simpa only [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul, mul_zero] using he

def primitiveRoots (f : ℤ[X]) (n q : ℕ) [NeZero q] : Finset (Residue q) :=
  univ.filter fun v ↦ form f n v.1 v.2 = 0 ∧ (IsUnit v.1 ∨ IsUnit v.2)

/-- The first chart uses every affine root. The second uses precisely roots
which reduce to zero in the reversed chart. -/
theorem primitiveRoots_card [NeZero q] (hd : f.natDegree ≤ n) :
    (primitiveRoots f n q).card = ((modRoots f q).card +
      ((modRoots (turn f n) q).filter (fun z ↦ ¬ IsUnit z)).card) * q.totient := by
  let S := primitiveRoots f n q
  let P := fun v : Residue q ↦ IsUnit v.2
  have h₁ : (S.filter P).card = (modRoots f q).card * q.totient := by
    have he (u : (ZMod q)ˣ) (z : ZMod q) :
        form f n ((u:ZMod q)*z) u = 0 ↔ (modPoly f q).eval z = 0 := by
      have he := form_homogeneous hd (u:ZMod q) z 1
      rw [mul_one] at he
      rw [he,unit_mul_zero,modPoly,direct_eval f n]
    have h := charts_card (q := q) f (form f n) (fun _ ↦ True) he (fun _ _ ↦ Iff.rfl)
    have hs : S.filter P = (univ : Finset (Residue q)).filter
        (fun v ↦ form f n v.1 v.2 = 0 ∧ IsUnit v.2 ∧ True) := by
      ext v
      simp only [S,P,primitiveRoots,mem_filter,mem_univ,true_and,and_true]
      tauto
    simpa only [hs, filter_true] using! h
  have h₂ : (S.filter (fun v ↦ ¬ P v)).card =
      ((modRoots (turn f n) q).filter (fun z ↦ ¬ IsUnit z)).card * q.totient := by
    have he (u : (ZMod q)ˣ) (z : ZMod q) :
        form f n (u:ZMod q) ((u:ZMod q)*z) = 0 ↔ (modPoly (turn f n) q).eval z = 0 := by
      have he := form_homogeneous hd (u:ZMod q) 1 z
      rw [mul_one] at he
      rw [he,unit_mul_zero,modPoly,turn_eval]
    rw [← charts_card (q := q) (turn f n) (fun x y ↦ form f n y x)
      (fun z ↦ ¬ IsUnit z) he
      (fun u z ↦ not_congr (unit_times u z))]
    refine card_bij (fun v _ ↦ v.swap) ?_ (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_
    · intro v hv
      obtain ⟨hv,h'⟩ := mem_filter.mp hv
      obtain ⟨-,hF,hU⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_univ _,hF,hU.resolve_right h',h'⟩
    · intro v hv
      obtain ⟨-,hF,hU,hN⟩ := mem_filter.mp hv
      exact ⟨v.swap,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hF,Or.inl hU⟩,hN⟩,rfl⟩
  rw [add_mul,← h₁,← h₂,card_filter_add_card_filter_not]

end BeyondBox.GranvilleCount
