module

public import BeyondBox.Eliminant.High

/-!
# Changing the source coordinate preserves the projective test
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BeyondBox.Taylor
open scoped Classical

namespace BeyondBox.Eliminant

variable {F E : Type} [Field F] [Field E] {m J N : ℕ}

variable [CharZero E] [IsAlgClosed E]
variable (f : Fin 2 → E[X]) {v : E[X]}

def compose (f : Fin 2 → E[X]) (v : E[X]) := fun i => (f i).comp v

omit [CharZero E] in
theorem movable (hv : v.eval 0 = 0) (ha : v.coeff 1 ≠ 0)
    (z : Fin J → E) (hz : z ≠ 0) :
    ∃ w : Fin J → E, w ≠ 0 ∧ ∀ k : Tags m J,
      high (readPair J (compose f v)) k z = high (readPair J f) k w := by
  obtain ⟨w,hw,he⟩ := arc_exists (v.comp (arc z)) (by rw [eval_comp,arc_zero,hv])
    (survives hv ha (arc_zero z) (arc_nonzero hz))
  refine ⟨w,hw,?_⟩
  intro k
  rw [high_read,high_read,compose,comp_assoc]
  exact same_iff.mp (Same.inside _ he.symm) _ (mem_Ioc.mp k.2.property).2

theorem preserve (a : Fin J → Tags m J → E)
    (h : (system E m J).avoids N a (readPair J f))
    (hv : v.eval 0 = 0) (ha : v.coeff 1 ≠ 0) :
    (system E m J).avoids N a (readPair J (compose f v)) := by
  intro z hz
  obtain ⟨w,hw,he⟩ := movable (m := m) f hv ha z hz
  obtain ⟨i,hi⟩ := h w hw
  refine ⟨i,?_⟩
  simpa only [system,he] using hi

omit [CharZero E] [IsAlgClosed E] in
theorem diagonal (a : E) (b : Fin J → E) (hb : ∀ i, b i ^ (i.val+1) = a)
    (k : Tags m J) (z : Fin J → E) :
    high (readPair J (compose f (C a*X))) k z =
      high (readPair J f) k (fun i => b i * z i) := by
  rw [high_read,high_read,compose,comp_assoc,mul_comp,C_comp,X_comp]
  have he : C a * arc z = arc (fun i => b i*z i) := by
    apply sub_eq_zero.mp
    apply Same.exact_of_degree (n := J)
    · rw [same_iff]
      rintro (_|i) hi
      · simp [coeff_zero_eq_eval_zero]
      rw [coeff_zero,coeff_sub,coeff_C_mul,at_succ z ⟨i,hi⟩,
        at_succ _ ⟨i,hi⟩,mul_pow,hb,sub_self]
    refine natDegree_sub_le _ _ |>.trans (max_le ?_ (Path.paths_degree _ _))
    exact natDegree_C_mul_le _ _ |>.trans (Path.paths_degree _ _)
  rw [he]

end BeyondBox.Eliminant
