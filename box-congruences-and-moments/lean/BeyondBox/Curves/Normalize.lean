module

public import BeyondBox.Curves.Equations

/-!
# From normalization to a rigid tuple

The geometric input is the lifting of individual paths through the smooth
points. The lifted degree bound follows from composition. A moving tuple
would give a motion on one of the fixed polynomial sums.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.Curves

variable {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
  {Λ : Finset (ι → ℕ)} {p k : ℕ} [Fact p.Prime]

variable {α : Type*} {F : Equations ι p} {x : α → ι → ZMod p}
  {u : α → Closure p} {P : ι → Poly p}

/-- Normalization data on the retained labelled sites. -/
structure Parametrized (F : Equations ι p) (k : ℕ) (x : α → ι → ZMod p)
    (u : α → Closure p) (P : ι → Poly p) : Prop where
  root : ∀ a, Root F (x a)
  image : ∀ a j, algebraMap (ZMod p) (Closure p) (x a j) = (P j).eval (u a)
  lift : ∀ a f, OnPath F k (x a) f →
    ∃ g : Poly p, g.eval 0 = u a ∧ ∀ j, f j = (P j).comp g

def tuple (x : α → ι → ZMod p) (v : μ → α) (j : μ × ι) := x (v j.1) j.2

omit [Fintype ι] [DecidableEq ι] [DecidableEq μ] in
theorem rigid {i : ι} {y : ZMod p} {v : μ → α} (h : Parametrized F k x u P)
    (hi : 0 < (P i).natDegree) (hr : ¬ Moves (P i) k (u ∘ v)) :
    Rigid (system μ F i y) k (tuple x v) := by
  intro f hf
  obtain ⟨hh,he⟩ := unstack hf
  choose g hg hv using fun r => h.lift (v r) (f ∘ Prod.mk r) (hh r)
  have he' (r) (j) : f (r,j) = (P j).comp (g r) := hv r j
  have hd (r) : (g r).natDegree ≤ k := by
    have hl := hf.1 (r,i)
    rw [he',Polynomial.natDegree_comp] at hl
    exact (Nat.le_mul_of_pos_left _ hi).trans hl
  rintro ⟨r,j⟩
  have hz : (g r).natDegree = 0 := by
    by_contra hn
    apply hr
    refine ⟨g,algebraMap (ZMod p) (Closure p) y,hd,hg,?_,r,hn⟩
    simpa only [he'] using he
  rw [he',Polynomial.natDegree_comp,hz,mul_zero]

omit [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] [Fact p.Prime] in
theorem tuple_injective (hi : Function.Injective x) :
    Function.Injective (tuple (μ := μ) x) := by
  intro v w h
  exact funext fun r => hi (funext fun j => congrFun h (r,j))

variable {S : ι → Finset (ZMod p)} {n : ℕ} {B : ℝ}

/-- The fixed-sum estimate is obtained from the sparse comparison
on the explicitly constructed copy window. -/
theorem scaled_slices (h : Parametrized F k x u P)
    (hin : Function.Injective x) (hx : ∀ a, x a ∈ box S)
    (hw : Path.Window Λ) (hf : ∀ Q ∈ F, BoxMoments.Grid.Supported Λ Q)
    (hs : ∀ i, (S i).Nonempty) {L : ι → ℝ}
    (hp : ∀ i, 1 ≤ L i) (hv : ∀ i, L i ≤ (S i).card) (hl : Path.Fits Λ L p)
    (hc : Sparse.Comparison p (fun j : Fin (n+1) × ι => lifts (S j.2))
      (copies (Fin (n+1)) Λ) k B)
    {i : ι} (hi : 0 < (P i).natDegree) :
    Slices (P i) k (n+1) u (fun a => x a i) (B * penalty S L ^ (n+1)) := by
  have ht : penalty (fun j : Fin (n+1) × ι => S j.2) (fun j => L j.2) =
      penalty S L ^ (n+1) := by simp [penalty,Fintype.prod_prod_type,div_pow]
  rw [← ht]
  intro y E hy he
  let f := tuple (μ := Fin (n+1)) x
  rw [← card_image_of_injective E (show Function.Injective f from tuple_injective hin)]
  refine scaled (F := system (Fin (n+1)) F i y) (S := fun j => S j.2)
    hc (fun j => hs _) (fun j => hp j.2) (fun j => hv j.2) (copy_fits hl) (supported hw hf) _ ?_ ?_ ?_
  · intro z hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    exact mem_box.mpr fun j => mem_box.mp (hx (w j.1)) j.2
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact root_system (fun r => h.root (w r)) (hy _ hw)
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact rigid h hi (he _ hw)

theorem slices (h : Parametrized F k x u P)
    (hin : Function.Injective x) (hx : ∀ a, x a ∈ box S)
    (hw : Path.Window Λ) (hf : ∀ Q ∈ F, BoxMoments.Grid.Supported Λ Q)
    (hs : ∀ i, (S i).Nonempty) (hl : Path.Fits Λ (lengths S) p)
    (hc : Sparse.Comparison p (fun j : Fin (n+1) × ι => lifts (S j.2))
      (copies (Fin (n+1)) Λ) k B)
    {i : ι} (hi : 0 < (P i).natDegree) :
    Slices (P i) k (n+1) u (fun a => x a i) B := by
  have hp (i) : 1 ≤ lengths S i := Nat.one_le_cast.mpr (hs i).card_pos
  simpa only [penalty_exact hs,one_pow,mul_one] using
    scaled_slices h hin hx hw hf hs hp (fun _ => le_rfl) hl hc hi

end BeyondBox.Curves
