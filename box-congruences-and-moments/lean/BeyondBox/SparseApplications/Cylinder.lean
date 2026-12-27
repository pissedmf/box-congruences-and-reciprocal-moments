module

public import BeyondBox.Slicing.Higher
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Order.Interval.Finset.Nat

/-!
# A geometrically integral cylinder attaining the grid exponent
-/

@[expose] public section

noncomputable section

open Finset BoxMoments MvPolynomial
open scoped Classical

namespace BeyondBox.SparseApplications

open scoped Pointwise

namespace Cylinder

variable {n d p N t : ℕ} {F : Type*} [Field F]

/-- The first option adds the dependent coordinate. The other coordinates
consist of one parameter and n freely variable components. -/
abbrev Idx (n : ℕ) := Option (Option (Fin n))

def equation (F : Type*) [Field F] (n d : ℕ) : MvPolynomial (Idx n) F :=
  X none - X (some none) ^ d

theorem geometric (F : Type*) [Field F] (n d : ℕ) : Prime (equation F n d) := by
  apply (MulEquiv.prime_iff (optionEquivLeft F (Option (Fin n)))).mp
  simpa [equation] using Polynomial.prime_X_sub_C
    ((X none : MvPolynomial (Option (Fin n)) F) ^ d)

theorem degree (F : Type*) [Field F] (n : ℕ) (hd : 1 ≤ d) :
    (equation F n d).totalDegree = d := by
  have hu := totalDegree_sub (X none : MvPolynomial (Idx n) F) (X (some none) ^ d)
  rw [totalDegree_X,totalDegree_X_pow,max_eq_right hd] at hu
  apply le_antisymm hu
  by_cases h : d = 1
  · subst d
    apply Nat.pos_of_ne_zero
    intro h0
    have h' := totalDegree_eq_zero_iff_eq_C.mp h0
    have h₁ := congrArg (eval (fun _ => (0 : F))) h'
    have h₂ := congrArg (eval (fun i => if i = none then (1 : F) else 0)) h'
    simp at h₁ h₂
  have hl := totalDegree_sub (X none : MvPolynomial (Idx n) F) (equation F n d)
  have he : X none - equation F n d = X (some none) ^ d := sub_sub_cancel _ _
  rw [he,totalDegree_X_pow,totalDegree_X] at hl
  unfold equation at hl
  omega

theorem graph (x : Idx n → F) :
    eval x (equation F n d) = 0 ↔ x none = x (some none) ^ d := by
  simp [equation,sub_eq_zero]

def interval (p N : ℕ) : Finset (ZMod p) :=
  (Icc 1 N).image (fun a : ℕ => (a : ZMod p))

theorem size (hp : N < p) : (interval p N).card = N := by
  have hin : Set.InjOn (fun a : ℕ => (a : ZMod p)) ↑(Icc 1 N) := by
    intro a ha b hb e
    have h := congrArg ZMod.val e
    rwa [ZMod.val_natCast_of_lt ((mem_Icc.mp ha).2.trans_lt hp),
      ZMod.val_natCast_of_lt ((mem_Icc.mp hb).2.trans_lt hp)] at h
  rw [interval,card_image_iff.mpr hin,Nat.card_Icc]
  omega

theorem doubling (hp : N < p) :
    (interval p N + interval p N).card ≤ 2 * (interval p N).card := by
  have h : interval p N + interval p N ⊆ interval p (2*N) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    simp only [mem_Icc] at ha hb
    exact mem_image.mpr ⟨a+b,mem_Icc.mpr (by omega),Nat.cast_add a b⟩
  refine (card_le_card h).trans (card_image_le.trans ?_)
  rw [size hp,Nat.card_Icc]
  omega

variable [Fact p.Prime]

def grid (p n d N : ℕ) [Fact p.Prime] : Finset (Idx n → ZMod p) :=
  (box (fun _ => interval p N)).filter fun x => eval x (equation (ZMod p) n d) = 0

theorem lower (n : ℕ) (hd : 1 ≤ d) (hp : N < p) (ht : t^d ≤ N) :
    N^n * t ≤ (grid p n d N).card := by
  let A := interval p N
  let f (z : (Fin n → A) × Fin t) : Idx n → ZMod p :=
    fun i => match i with
    | none => ((z.2.val + 1 : ℕ) : ZMod p)^d
    | some none => ((z.2.val + 1 : ℕ) : ZMod p)
    | some (some j) => z.1 j
  have hb (i : Fin t) : i.val+1 ≤ N :=
    (le_self_pow₀ (Nat.succ_pos _) (Nat.ne_of_gt hd)).trans ((Nat.pow_le_pow_left i.isLt d).trans ht)
  have hf : Function.Injective f := by
    intro x y e
    apply Prod.ext
    · exact funext fun i => Subtype.ext (congrFun e (some (some i)))
    have h : ((x.2.val + 1 : ℕ) : ZMod p) = ((y.2.val + 1 : ℕ) : ZMod p) :=
      congrFun e (some none)
    have hh := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt ((hb _).trans_lt hp),
      ZMod.val_natCast_of_lt ((hb _).trans_lt hp)] at hh
    exact Fin.ext (Nat.succ.inj hh)
  have hs : univ.image f ⊆ grid p n d N := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨mem_box.mpr ?_,(graph _).mpr rfl⟩
    rintro (_|(_|j))
    · exact mem_image.mpr ⟨(z.2.val+1)^d,mem_Icc.mpr ⟨one_le_pow₀ (Nat.succ_pos _),
        (Nat.pow_le_pow_left z.2.isLt d).trans ht⟩,Nat.cast_pow _ _⟩
    · exact mem_image.mpr ⟨z.2.val+1,mem_Icc.mpr ⟨Nat.succ_pos _,hb _⟩,rfl⟩
    · exact (z.1 j).property
  have h := card_le_card hs
  simpa [card_image_of_injective _ hf,Fintype.card_fun,A,size hp] using h

end Cylinder

end BeyondBox.SparseApplications
