module

public import BeyondBox.FieldParameters.Register

/-!
# Assembling the correction and all prime conditions by finite restriction
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open ArithmeticFunction
open scoped Moebius

namespace Register
variable {τ ν X : Type*} {k d n : ℕ} {A : Parameters τ ν}
    {F : Local X} {D : DepthRows F} {S : Finset Nat.Primes} (E : Register ν X)

theorem label_iff (hS : E.Z.U ⊆ S) (n : ℕ) (x : S → X)
    {good : E.Z.Tuple → Prop} (i : ℕ) (hi : i ∈ E.Z.labels good) :
    E.Z.encode (E.restrict hS n x) = i ↔ ∀ p : S, E.compatible n i p.val (x p) := by
  constructor
  · intro h p hp
    rw [← h, E.Z.decode_encode]
    rfl
  · intro h
    have he : E.restrict hS n x = E.Z.decode i := by
      funext p
      exact h ⟨p.val, hS p.property⟩ p.property
    rw [he, (E.Z.of_label hi).1]

theorem row_correction (R : E.Prime A D n k d)
    (hq : E.Z.q = A.bad * k ^ 3 * d ^ 2) (hS : E.Z.U ⊆ S)
    (x : S → X) (hx : x ∈ F.sample S n)
    (hv : E.H.valid A.bad k d (E.restrict hS n x)) :
    F.partialR S n A.bad x k =
    (E.H.amount A.bad k (E.restrict hS n x)) ^ (2 / A.degree) := by
  let j : E.Z.U → S := fun p ↦ ⟨p.val, hS p.property⟩
  let f := fun p : S ↦ if p.val.val ∣ A.bad*k then F.R p.val n (x p) else 1
  have hj : Function.Injective j := fun _ _ h ↦ Subtype.ext (congrArg (fun x : S ↦ x.val) h)
  have he : (∏ p ∈ univ.image j, f p) = ∏ p : S, f p := by
    refine prod_subset (subset_univ _) fun p _ hn ↦ ?_
    have h : ¬ p.val.val ∣ A.bad*k := by
      intro hp
      have hm := Modulus.include_primes hq p.val (.inl hp)
      exact hn (mem_image.mpr ⟨⟨p.val, hm⟩, mem_univ _, Subtype.ext rfl⟩)
    exact ite_eq_right h
  let g := fun p : E.Z.U ↦ if p.val.val ∣ A.bad*k then
    E.H.charge p (E.restrict hS n x p) else 1
  have hg (p : E.Z.U) : 0 ≤ g p := by
    unfold g
    split
    · exact (E.H.pos _ _).le
    · exact zero_le_one
  change (∏ p : S, f p) = (∏ p : E.Z.U, g p) ^ (2 / A.degree)
  rw [← he, prod_image hj.injOn, ← Real.finsetProd_rpow _ g (fun p _ ↦ hg p)]
  refine prod_congr rfl fun p _ ↦ ?_
  by_cases hp : p.val.val ∣ A.bad*k
  · unfold f g
    have hh := R.charge p hp _ (F.sample_mem S n hx (j p)) ((hv.2 p).2.1 hp)
    rw [ite_eq_left (show (j p).val.val ∣ A.bad*k from hp), ite_eq_left hp]
    exact hh
  · unfold f g
    rw [ite_eq_right (show ¬(j p).val.val ∣ A.bad*k from hp), ite_eq_right hp, Real.one_rpow]

def local_labels (R : E.Prime A D n k d) (hq : E.Z.q = A.bad * k ^ 3 * d ^ 2)
    (hk : 0 < k) (hd : μ d ≠ 0) (hS : E.Z.U ⊆ S) :
    (E.chart A.bad k d).LocalReadings A F S n k d where
  label := fun x ↦ E.Z.encode (E.restrict hS n x)
  digit := E.compatible n
  one_prime := fun i hi p _ ↦ E.row_mass R i hi p
  crt := fun x _ i hi ↦ E.label_iff hS n x (good := E.H.valid A.bad k d) i hi
  test := fun x hx ↦ (E.Z.mem_labels _ _).trans (E.row_valid R hq hk hd hS x hx)
  correction := by
    intro x hx hi
    have hv := (E.Z.mem_labels (E.H.valid A.bad k d) _).mp hi
    rw [E.row_correction R hq hS x hx hv]
    simp only [Chart.ratio, chart, E.Z.decode_encode]

end Register

end BeyondBox.FieldParameters
