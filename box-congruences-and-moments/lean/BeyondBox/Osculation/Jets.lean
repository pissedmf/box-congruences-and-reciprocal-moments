module

public import BeyondBox.Osculation.Bound
public import BeyondBox.Cone.Chart

/-!
# Polynomial tables with a prescribed constant term
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Generic BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.Osculation

variable {R F : Type*} [CommRing R] [Field F] {e n : ℕ}

open BoxMoments

variable {ι : Type} {K : ℕ}

def slots (z : ι → R) (a : Cone.Index ι K → R) : Path.Slots ι K → R :=
  fun j => Fin.cases (z j.1) (fun k => a (j.1,k)) j.2

def jet (z : ι → R) (a : Cone.Index ι K → R) := Path.paths (slots z a)

theorem origin (z : ι → R) (a : Cone.Index ι K → R) (i : ι) :
    (jet z a i).eval 0 = z i := by
  rw [← coeff_zero_eq_eval_zero]
  exact Path.paths_coeff _ _ 0

theorem change (z : ι → F) (a : Cone.Index ι K → F) (t : F) :
    jet z (Cone.scale a t) = fun i => compRingHom (C t * X) (jet z a i) := by
  have he : slots z (Cone.scale a t) = fun s => slots z a s * t ^ s.2.val := by
    funext ⟨i,k⟩
    induction k using Fin.cases with
    | zero => simp [slots]
    | succ k => rfl
  funext i
  rw [jet,he]
  exact Systems.change_parameter _ _ _

theorem push_jet {S : Type*} [CommRing S] (u : R →+* S)
    (z : ι → R) (a : Cone.Index ι K → R) :
    push u (jet z a) = jet (u ∘ z) (u ∘ a) := by
  funext i
  have he : u ∘ slots z a = slots (u ∘ z) (u ∘ a) := by
    funext ⟨j,k⟩
    induction k using Fin.cases <;> rfl
  rw [push,jet,Path.map_paths,he]
  rfl

theorem represent (f : ι → F[X]) (hf : ∀ i, (f i).natDegree ≤ K)
    {z : ι → F} (hz : ∀ i, (f i).eval 0 = z i) :
    ∃ a : Cone.Index ι K → F, jet z a = f := by
  let a : Cone.Index ι K → F := fun j => (f j.1).coeff (j.2.val+1)
  have he : slots z a = fun j => (f j.1).coeff j.2.val := by
    funext ⟨i,k⟩
    induction k using Fin.cases with
    | zero => simp [slots,coeff_zero_eq_eval_zero,hz]
    | succ k => rfl
  exact ⟨a,by rw [jet,he,Path.paths_surjective f hf]⟩

theorem nonconstant (z : ι → F) (a : Cone.Index ι K → F) :
    (∃ j, a j ≠ 0) ↔ ∃ i, (jet z a i).natDegree ≠ 0 := by
  simp only [jet,Ne,Path.paths_constant,not_forall]
  exact ⟨fun ⟨⟨i,k⟩,h⟩ => ⟨i,k,h⟩,fun ⟨i,k,h⟩ => ⟨(i,k),h⟩⟩

end BeyondBox.Osculation
