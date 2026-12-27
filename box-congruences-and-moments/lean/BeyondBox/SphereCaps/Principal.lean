module

public import BeyondBox.SphereCaps.Comparison
public import BeyondBox.SphereCaps.PrimeCone

/-!
# Common principal opens away from the diagonal
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.SphereCaps

variable {t : ℕ} {Q : Form}

theorem ProperForm.mul {P G : Multi t} (hp : ProperForm Q P) (hg : ProperForm Q G) :
    ProperForm Q (P * G) := by
  obtain ⟨⟨m,hm⟩,x,a,hx,hp⟩ := hp
  obtain ⟨⟨n,hn⟩,y,b,hy,hg⟩ := hg
  obtain ⟨v,⟨c,hv⟩,he⟩ :=
    Q.intersect_opens (P := P) (G := G) ⟨x,⟨a,hx⟩,hp⟩ ⟨y,⟨b,hy⟩,hg⟩
  exact ⟨⟨_,hm.mul hn⟩,v,c,hv,he⟩

/-- One difference of entries already cuts out an open disjoint from the
diagonal. A sign change in one block witnesses properness over the cone. -/
theorem off_diagonal (Q : Form) (j : Fin t) (ht : 1 < t) :
    ∃ P : Multi t, ProperForm Q P ∧ ∀ v : Tuple t ℤ,
      eval (fun i => (v i : ℂ)) P ≠ 0 → diff j v ≠ 0 := by
  let _ : Nontrivial (Fin t) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; exact ht)
  obtain ⟨k,hk⟩ := exists_ne j
  let P : Multi t := X (k,0) - X (j,0)
  let y : Tuple t ℂ := fun i => if i.1 = j then 1 else -1
  refine ⟨P,⟨⟨1,(isHomogeneous_X _ _).sub (isHomogeneous_X _ _)⟩,
    y,Q.q (fun _ : Fin 3 => (1 : ℂ)),?_,?_⟩,?_⟩
  · intro i
    by_cases he : i = j <;> simp [y,he,Form.q]
  · norm_num [P,y,hk]
  intro v hv he
  have ht : v (k,0) = v (j,0) := sub_eq_zero.mp (congrFun he (k,0))
  exact hv (by simp [P,ht])

/-- Homogeneous integer coordinates for the rational inverse. -/
structure Coordinates (t n : ℕ) where
  p : Fin (n+1) → MvPolynomial (Fin t × Fin 3) ℤ
  degree : ℕ
  homogeneous : ∀ i, (p i).IsHomogeneous degree

namespace Coordinates

variable {n : ℕ} (c : Coordinates t n)

def forms (i : Fin (n+1)) : Multi t := (c.p i).map (Int.castRingHom ℂ)

def image (v : Tuple t ℂ) : Fin (n+1) → ℂ := fun i => eval v (c.forms i)

def pull (G : MvPolynomial (Fin (n+1)) ℂ) : Multi t := eval₂Hom C c.forms G

theorem eval_pull (G : MvPolynomial (Fin (n+1)) ℂ) (v : Tuple t ℂ) :
    eval v (c.pull G) = eval (c.image v) G := by
  unfold pull image
  rw [BeyondBox.SphereBands.eval_section]

theorem proper {G : MvPolynomial (Fin (n+1)) ℂ} {d : ℕ} (hg : G.IsHomogeneous d)
    (he : ∃ v ∈ Q.cone t, eval (c.image v) G ≠ 0) :
    ProperForm Q (c.pull G) := by
  obtain ⟨v,⟨a,hv⟩,hn⟩ := he
  refine ⟨⟨c.degree*d,?_⟩,v,a,hv,?_⟩
  · exact hg.eval₂ _ _ (fun _ => isHomogeneous_C _ _)
      (fun i => (c.homogeneous i).map (Int.castRingHom ℂ))
  rwa [eval_pull]

end Coordinates

end BeyondBox.SphereCaps
