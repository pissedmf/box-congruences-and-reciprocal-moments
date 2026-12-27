module

public import BeyondBox.MomentGeometry.Blowup
public import BeyondBox.Contact.Expense

/-!
# Additional polynomial equations through the unperturbed point
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Clustered BoxMoments.Dimension BoxMoments.Normalization BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.MomentGeometry.Contact

variable {ι F α : Type*} [Fintype ι] {k σ : Type} [Field k] [Field F] [Algebra k F]
  {Λ : Finset (ι → ℕ)} {K N : ℕ} {S : Site k F α Λ K N} {p : Fin S.s}
  {d : Λ → ℕ} {θ : ℝ}

def Supports (S : Site k F α Λ K N) (d : Λ → ℕ) :=
  ∀ j e : Λ, d j < ∑ i, e.val i → S.c (j,e) = 0

theorem compatible [Infinite k] (h : Supports S d) :
    ∃ T : Conditions S, ∀ p (j e : Λ), d j < ∑ i, e.val i → (T.T p).c (j,e) = 0 := by
  obtain ⟨C⟩ := conditions S
  let c p l := if S.c l = 0 then 0 else (C.T p).c l
  have hc (p) (l) : (S.parameter p).Trace (C.T p).H
      ((S.parameter p).t ^ S.A p * S.c l) (c p l) := by
    unfold c
    split
    · rename_i he
      rw [he,mul_zero]
      exact Poles.Place.Parameter.Trace.zero
    exact (C.T p).coeffs l
  let T (p) : Table S p := { C.T p with c := c p, coeffs := hc p }
  refine ⟨{ C with T := T }, fun p j e hd => ?_⟩
  change c p (j,e) = 0
  simp [c,h j e hd]

abbrev Cuts (S : Site k F α Λ K N) (d : Λ → ℕ) (θ : ℝ) :=
  Σ p : Fin S.s, Σ j : Λ, Fin (extras θ (d j) (S.m p))

def coeffAt (C : Conditions S) (b : Variables S.n → Normalization.Ring σ k)
    (i : Cuts S d θ) :=
  ((C.T i.1).output MvPolynomial.C b i.2.1).coeff
    (S.m i.1 + S.A i.1 * (Cluster.degree Λ + 1) + i.2.2.val)

def cut (C : Conditions S) (x : σ → k) (b : Variables S.n → Normalization.Ring σ k)
    (i : Cuts S d θ) := center x (coeffAt C b) i

theorem cut_zero (C : Conditions S) (x : σ → k) (b : Variables S.n → Normalization.Ring σ k)
    (i : Cuts S d θ) : MvPolynomial.eval x (cut C x b i) = 0 :=
  center_zero _ _ _

open Polynomial

variable {L : Type} [Field L] {I : Ideal (Normalization.Ring σ k)} {x : σ → k}
  {b : Variables S.n → Normalization.Ring σ k} {C : Conditions S}

theorem cut_value (G : Normalization.Generic I x) (hb : MvPolynomial.eval x ∘ b = S.initial)
    (h : ∀ a : Cuts S d θ, G.a (cut C x b a) = 0) (j : Λ) (n : ℕ)
    (hn : n < S.m p + extras θ (d j) (S.m p) + S.A p * (Cluster.degree Λ + 1))
    (hl : S.m p + S.A p * (Cluster.degree Λ + 1) ≤ n) :
    ((C.T p).output G.constants (G.a ∘ b) j).coeff n =
      ((C.T p).output G.constants (G.constants ∘ S.initial) j).coeff n := by
  let u := S.m p + S.A p * (Cluster.degree Λ + 1)
  let l : Fin (extras θ (d j) (S.m p)) := ⟨n-u,by unfold u; omega⟩
  have he : S.m p + S.A p * (Cluster.degree Λ + 1) + l.val = n :=
    Nat.add_sub_of_le hl
  have h' := h ⟨p,j,l⟩
  rw [cut,center,map_sub,sub_eq_zero,coeffAt,he] at h'
  let Q := ((C.T p).output MvPolynomial.C b j).coeff n
  change G.a Q = G.constants (MvPolynomial.eval x Q) at h'
  have hg : G.constants ∘ S.initial = (G.constants.comp (MvPolynomial.eval x)) ∘ b := by
    rw [← hb]
    rfl
  have hh : (G.constants.comp (MvPolynomial.eval x)).comp MvPolynomial.C = G.constants :=
    RingHom.ext fun u => by simp
  change G.a Q = (G.constants.comp (MvPolynomial.eval x)) Q at h'
  unfold Q at h'
  rw [← coeff_map,Table.output_map,← coeff_map,Table.output_map,hh] at h'
  rw [hg]
  exact h'

theorem rows (G : Normalization.Generic I x) {D : Scale G.L}
    (hf : D.Constants G.constants) (hb : MvPolynomial.eval x ∘ b = S.initial)
    (hs : ∀ p (j e : Λ), d j < ∑ i, e.val i → (C.T p).c (j,e) = 0)
    (h₀ : OnLocus S.locus G.constants (G.constants ∘ S.initial))
    (hx : OnLocus S.locus G.constants (G.a ∘ b))
    (h : ∀ a : Cuts S d θ, G.a (cut C x b a) = 0)
    (hy : ∀ i, D.high (G.a (center x b i)) (-1)) (p : Fin S.s) :
    Rows D (S.A p) (S.m p) θ d ((C.T p).scaled G.constants)
      ((C.T p).read G.constants (G.constants ∘ S.initial))
      ((C.T p).read G.constants (G.a ∘ center x b)) := by
  refine ⟨?_,?_,?_,?_,(C.T p).holds h₀,?_⟩
  · intro j e he
    rw [Table.scaled,hs p j e he,Polynomial.map_zero]
  · intro l n
    rw [Table.scaled,coeff_map]
    exact hf.high _
  · intro i n
    rw [← Table.read_base,coeff_map]
    exact hf.high _
  · intro i n
    exact linear_high _ hf (fun j => hy ⟨i,j⟩) n
  intro j n hn
  rw [← Table.read_add,center_point G b hb,coeff_sub,sub_eq_zero]
  by_cases hl : S.m p + S.A p * (Cluster.degree Λ + 1) ≤ n
  · exact cut_value G hb h j n hn hl
  exact ((C.T p).holds hx j n (lt_of_not_ge hl)).trans
    ((C.T p).holds h₀ j n (lt_of_not_ge hl)).symm

end BeyondBox.MomentGeometry.Contact
