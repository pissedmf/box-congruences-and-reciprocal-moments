module

public import BeyondBox.Generic.Uniform
public import BeyondBox.Smooth.Critical

/-!
# Uniform exception for smooth complete intersections

Every projection of the moving locus to h coordinates lies on a
hypersurface of bounded degree. When h coordinates are independent on
the variety this cuts out a proper closed subset.
-/

@[expose] public section

noncomputable section

open Finset Matrix Polynomial
open scoped Classical

namespace BeyondBox.Smooth

variable {σ η F : Type*} [Fintype σ] [Fintype η] [DecidableEq σ] [DecidableEq η]
  [Field F] {G : σ → MvPolynomial (σ ⊕ η) F} {d : σ → ℕ}
  {f : (σ ⊕ η) → F[X]} {a : ℕ}

def Moving (G : σ → MvPolynomial (σ ⊕ η) F) (k : ℕ) (x : (σ ⊕ η) → F) : Prop :=
  ∃ f, On G f ∧ (∀ i, (f i).natDegree ≤ k) ∧
    (∀ i, (f i).eval 0 = x i) ∧ ∃ i, (f i).natDegree ≠ 0

theorem projects [IsAlgClosed F] (hG : SmoothData G d) (π : η → σ ⊕ η)
    {k : ℕ} (hF : ∀ a : ℕ, 0 < a → a ≤ k → (a : F) ≠ 0)
    {x} (hx : Moving G k x) :
    ∃ a ≤ k, x ∘ π ∈ Generic.Critical G π a := by
  obtain ⟨f,he,hb,hx,l,hl⟩ := hx
  obtain ⟨r,_,hr⟩ := exists_max_image univ (fun i => (f i).natDegree) ⟨l,mem_univ _⟩
  let a := (f r).natDegree
  have ha : 0 < a := (Nat.pos_of_ne_zero hl).trans_le (hr l (mem_univ _))
  have h (i) : (f i).natDegree ≤ a := hr i (mem_univ _)
  refine ⟨a,hb r,f,h,he,fun i => hx _,?_⟩
  rintro ⟨b,hb',hp,ht⟩
  let B := Matrix.of (fun i j => b j i)
  apply critical hG he (hF _ ha (hb r)) h ⟨r,rfl⟩ π B (fun i j => hb' j i)
    (fun i j => by by_cases e : i = j <;> simpa [B,e] using hp j i)
  ext s j : 1
  exact ht j s

universe v

theorem exceptional (d : σ → ℕ) (π : η → σ ⊕ η) (k : ℕ) :
    ∃ b : ℕ, ∀ (L : Type v) [Field L] [IsAlgClosed L],
      (∀ m : ℕ, 0 < m → m ≤ b → (m : L) ≠ 0) →
      ∀ G : σ → MvPolynomial (σ ⊕ η) L, SmoothData G d →
      ∃ H : MvPolynomial η L, H ≠ 0 ∧ H.totalDegree ≤ b ∧
        ∀ x, Moving G k x → MvPolynomial.eval (x ∘ π) H = 0 := by
  obtain ⟨b,hb⟩ := Generic.uniform.{v} d π k
  refine ⟨b+k,fun L _ _ hL G hG => ?_⟩
  obtain ⟨H,hH,hd,ht⟩ := hb L (fun m hm hl => hL m hm (by omega)) G hG.degree
  refine ⟨H,hH,by omega,fun x hx => ?_⟩
  obtain ⟨a,ha,hu⟩ := projects hG π (fun m hm hl => hL m hm (by omega)) hx
  exact ht a ha _ hu

end BeyondBox.Smooth
