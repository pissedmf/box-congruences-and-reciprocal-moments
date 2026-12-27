module

public import BeyondBox.SpecializationFields.Comparison

/-!
# Rational descent of a graph from three pairs of integral representatives
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SpecializationFields

open SplitForm

variable {K : Type*} [Field K]

def intBracket (u v : Plane ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

lemma bracket_cast (u v : Plane ℤ) :
    (intBracket u v : K) = wedge (liftInt K u) (liftInt K v) := by
  simp [wedge,liftInt,intBracket]

lemma lift_linear (a b : ℤ) (u v : Plane ℤ) :
    liftInt K (a • u + b • v) = (a : K) • liftInt K u + (b : K) • liftInt K v := by
  ext <;> simp [liftInt]

/-- Up to a single nonzero projective scaling, an integral matrix represents
the transformation. Evaluating at the two standard basis vectors gives its columns. -/
def RationalBase (M : Transform K) : Prop :=
  ∃ c d : K, c ≠ 0 ∧ d ≠ 0 ∧ ∀ z : Plane ℤ, ∃ Z : Plane ℤ, c • M (liftInt K z) = d • liftInt K Z

lemma image_independent (M : Transform K) {u v : Plane K}
    (h : wedge u v ≠ 0) : wedge (M u) (M v) ≠ 0 := by
  intro hz
  have hn : M u ≠ 0 := by
    intro he
    have ha : u = 0 := M.injective (he.trans (map_zero M).symm)
    apply h
    rw [wedge_swap,ha,wedge_zero,neg_zero]
  obtain ⟨t,ht⟩ := proportional hn hz
  have hv : v = t • u := M.injective (by rw [map_smul]; exact ht)
  exact h (by rw [hv,wedge_smul,wedge_self,mul_zero])

lemma scalar_of_graph (M : Transform K) {u U : Plane K}
    (hu : u ≠ 0) (hU : U ≠ 0) (h : wedge (M u) U = 0) :
    ∃ a : K, a ≠ 0 ∧ M u = a • U := by
  obtain ⟨a,ha⟩ := proportional hU
    (show wedge U (M u) = 0 by rw [wedge_swap,h,neg_zero])
  refine ⟨a, ?_, ha⟩
  intro hz
  apply hu
  exact M.injective (by rw [ha,hz,zero_smul,map_zero])

private theorem descent_identity (M : Transform K) (u v w U V W : Plane K)
    {a b : K} (ha : M u = a • U) (hb : M v = b • V) (hw : wedge (M w) W = 0)
    (z : Plane K) :
    (wedge u w * wedge W V * wedge u v) • M z =
      a • ((wedge z v * wedge u w * wedge W V) • U +
           (-(wedge u z * wedge w v * wedge W U)) • V) := by
  have coord (t : Plane K) : wedge u v • M t =
      (wedge t v * a) • U + (wedge u t * b) • V := by
    rw [← map_smul,basis_identity,map_add,map_smul,map_smul,ha,hb,smul_smul,smul_smul]
  have hw' : wedge W (M w) = 0 := by rw [wedge_swap,hw,neg_zero]
  have rel := congrArg (wedge W) (coord w)
  rw [wedge_smul,hw',mul_zero,wedge_add,wedge_smul,wedge_smul] at rel
  have hh : wedge u w * b * wedge W V = -(wedge w v * a * wedge W U) := by
    rw [eq_neg_iff_add_eq_zero,add_comm]
    exact rel.symm
  rw [mul_smul, coord, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 2
  · ring
  · calc
      _ = wedge u z * (wedge u w * b * wedge W V) := by ring
      _ = _ := by rw [hh]; ring

theorem rational_of_three (M : Transform K) (u v w U V W : Plane ℤ)
    (hu : liftInt K u ≠ 0) (hv : liftInt K v ≠ 0)
    (hU : liftInt K U ≠ 0) (hV : liftInt K V ≠ 0) (hW : liftInt K W ≠ 0)
    (huv : wedge (liftInt K u) (liftInt K v) ≠ 0)
    (huw : wedge (liftInt K u) (liftInt K w) ≠ 0)
    (hwv : wedge (liftInt K w) (liftInt K v) ≠ 0)
    (h₁ : wedge (M (liftInt K u)) (liftInt K U) = 0)
    (h₂ : wedge (M (liftInt K v)) (liftInt K V) = 0)
    (h₃ : wedge (M (liftInt K w)) (liftInt K W) = 0) :
    RationalBase M := by
  obtain ⟨a,ha,ha'⟩ := scalar_of_graph M hu hU h₁
  obtain ⟨b,_,hb'⟩ := scalar_of_graph M hv hV h₂
  have hWV : wedge (liftInt K W) (liftInt K V) ≠ 0 := by
    intro hz
    apply image_independent M hwv
    apply wedge_trans hW h₃
    apply wedge_trans hV hz
    rw [wedge_swap,h₂,neg_zero]
  refine ⟨_,a,mul_ne_zero (mul_ne_zero huw hWV) huv,ha,?_⟩
  intro z
  refine ⟨(intBracket z v * intBracket u w * intBracket W V) • U +
    (-(intBracket u z * intBracket w v * intBracket W U)) • V,?_⟩
  rw [lift_linear]
  simp only [Int.cast_mul,Int.cast_neg,bracket_cast]
  exact descent_identity M _ _ _ _ _ _ ha' hb' h₃ _

variable {τ υ : Type*} {r : ℕ} {F G : SplitForm K r} {H : τ → ℝ} {J : υ → ℝ}
    {n : τ → ℕ} {m : υ → ℕ} {A : PrimitiveChart F H n} {B : PrimitiveChart G J m}

lemma PrimitiveChart.pt_ne (A : PrimitiveChart F H n) (hr : 3 ≤ r) (x : τ) : A.pt x ≠ 0 := by
  intro hz
  apply A.nonzero x
  apply (F.eval_zero_iff _).mpr
  exact ⟨⟨0,by omega⟩,by change wedge _ (A.pt x) = 0; rw [hz,wedge_zero]⟩

theorem threePairs.rational {M : Transform K} (ht : threePairs A B M) (hr : 3 ≤ r) :
    RationalBase M := by
  obtain ⟨S,hS,hs⟩ := ht
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp hS
  have hi := graph_injective A B hr M S hs
  exact rational_of_three M (A.vec x.1) (A.vec y.1) (A.vec z.1)
    (B.vec x.2) (B.vec y.2) (B.vec z.2) (A.pt_ne hr _) (A.pt_ne hr _)
    (B.pt_ne hr _) (B.pt_ne hr _) (B.pt_ne hr _)
    (A.independent _ _ (fun h => hxy (hi hx hy h)))
    (A.independent _ _ (fun h => hxz (hi hx hz h)))
    (A.independent _ _ (fun h => hyz (hi hy hz (Eq.symm h))))
    (hs x hx) (hs y hy) (hs z hz)

end BeyondBox.SpecializationFields
