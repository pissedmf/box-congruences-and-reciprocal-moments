module

public import BeyondBox.Taylor.Parameters

/-!
# Power coordinates on truncated parameters
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BeyondBox.Taylor
open scoped Classical

namespace BeyondBox.Eliminant

variable {F E : Type} [Field F] [Field E] {m J N : ℕ}

variable {A B : Type} [CommRing A] [CommRing B]

def arc (z : Fin J → A) : A[X] :=
  Osculation.jet (fun _ : Unit => 0) (fun j : Cone.Index Unit J => z j.2 ^ (j.2.val+1)) ()

theorem push (f : A →+* B) (z : Fin J → A) : (arc z).map f = arc (f ∘ z) := by
  have he := congrFun (Osculation.push_jet f (fun _ : Unit => 0)
    (fun j : Cone.Index Unit J => z j.2 ^ (j.2.val+1))) ()
  simpa [Generic.push,arc,Function.comp_def] using he

@[simp] theorem arc_zero (z : Fin J → A) : (arc z).eval 0 = 0 :=
  Osculation.origin _ _ ()

theorem at_succ (z : Fin J → A) (i : Fin J) :
    (arc z).coeff (i.val+1) = z i ^ (i.val+1) := Path.paths_coeff _ _ i.succ

theorem arc_nonzero {z : Fin J → E} (hz : z ≠ 0) : ¬ Same J (arc z) 0 := by
  intro h
  apply hz
  funext i
  have he := same_iff.mp h (i.val+1) i.isLt
  rw [at_succ,coeff_zero] at he
  exact eq_zero_of_pow_eq_zero he

theorem arc_exists [IsAlgClosed E] (p : E[X]) (hp : p.eval 0 = 0) (hn : ¬ Same J p 0) :
    ∃ z : Fin J → E, z ≠ 0 ∧ Same J (arc z) p := by
  choose z hz using fun i : Fin J =>
    IsAlgClosed.exists_pow_nat_eq (p.coeff (i.val+1)) (Nat.succ_pos i.val)
  have he : Same J (arc z) p := by
    rw [same_iff]
    rintro (_|i) hi
    · rw [coeff_zero_eq_eval_zero,arc_zero,coeff_zero_eq_eval_zero,hp]
    exact (at_succ z ⟨i,hi⟩).trans (hz ⟨i,hi⟩)
  refine ⟨z,?_,he⟩
  intro h
  apply hn
  apply he.symm.trans
  rw [same_iff]
  rintro (_|i) hi
  · simp [coeff_zero_eq_eval_zero]
  rw [at_succ z ⟨i,hi⟩,h,Pi.zero_apply,zero_pow (Nat.succ_ne_zero _),coeff_zero]

theorem arc_scale (z : Fin J → E) (a : E) :
    arc (fun i => a*z i) = (arc z).comp (C a*X) := by
  have he := Osculation.change (fun _ : Unit => 0)
    (fun j : Cone.Index Unit J => z j.2 ^ (j.2.val+1)) a
  have hh : (fun j : Cone.Index Unit J => (a*z j.2)^(j.2.val+1)) =
      Cone.scale (fun j : Cone.Index Unit J => z j.2^(j.2.val+1)) a := by
    funext j
    rw [Cone.scale,mul_comm a,mul_pow]
  rw [arc,hh,he]
  rfl

end BeyondBox.Eliminant
