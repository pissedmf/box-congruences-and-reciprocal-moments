module

public import BeyondBox.MomentGeometry.Higher

/-!
# Marked directions force a forbidden path on some scalar block
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Clustered BoxMoments.Dimension BoxMoments.Normalization BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.MomentGeometry.Contact

variable {ι F α : Type*} [Fintype ι] {k σ : Type} [Field k] [Field F] [Algebra k F]
  {Λ : Finset (ι → ℕ)} {K N : ℕ} {S : Site k F α Λ K N} {p : Fin S.s}
  {d : Λ → ℕ} {θ r v : ℝ} {I : Ideal (Normalization.Ring σ k)} {x : σ → k}
  {b : Variables S.n → Normalization.Ring σ k} {C : Conditions S}

open BeyondBox.Contact in
theorem blocked [IsAlgClosed k] [DecidableEq ι]
    (hr : Rates θ r v) (P : Buffer Λ K N θ r v)
    (G : Normalization.Generic I x) {D : Scale G.L}
    (hf : D.Constants G.constants) (hb : MvPolynomial.eval x ∘ b = S.initial)
    (hs : ∀ p (j e : Λ), d j < ∑ i, e.val i → (C.T p).c (j,e) = 0)
    (h₀ : OnLocus S.locus G.constants (G.constants ∘ S.initial))
    (hx : OnLocus S.locus G.constants (G.a ∘ b))
    (h : ∀ a : Cuts S d θ, G.a (cut C x b a) = 0)
    (hy : ∀ i, D.high (G.a (center x b i)) (-1))
    (hu : ∃ i, D.Exact (G.a (center x b i)) (-1))
    {μ : ι → ℝ} (A : Marked S id (fun _ => v) μ)
    (hm : OnLocus (LinearMap.range A.project : Set _) G.constants (G.a ∘ center x b))
    (t : Fin S.s → G.L) (ht : ∀ p, D.Exact (t p) (r / S.m p))
    (hv : ∀ p l i, ((C.T p).read G.constants (G.a ∘ center x b) i).eval
        (t p * G.constants (C.z p l)) = 0) : False := by
  let f := fun e : Λ => Cluster.weight e.val (fun _ => v)
  let ρ := -(∑ e, max 0 (f e))
  have budget (e : Λ) : f e < 1-ρ := by
    have hl := single_le_sum (f := fun l => max 0 (f l))
      (fun l _ => le_max_left _ _) (mem_univ e)
    unfold ρ
    linarith [le_max_right 0 (f e)]
  let B := A.measured (fun _ => hr.base) budget
  obtain ⟨w,hw,hn,hl⟩ := BeyondBox.Contact.descend hf hm (u := 1) hy hu
  obtain ⟨i,p,l,n,ha,hd,he,hz⟩ := BeyondBox.Contact.detect B C.T hw hn
  have hread := BeyondBox.Contact.read hl (C.T p) i n hz
  exact contradiction hr P ha (ht p) (rows G hf hb hs h₀ hx h hy p) ((C.T p).detected hf ha)
    (z := hf.lift ∘ C.z p) (hf.reduce.injective.comp (C.distinct p))
    (fun l => hf.exact (C.nonzero p l)) (hv p) hread he hd

variable {J : Type*} [Fintype J] {R : J → Site k F α Λ K N}

theorem select (G : Normalization.Generic I x) (b : Coordinates σ R)
    (hb : ∃ j i, G.a (center x (b j) i) ≠ 0) {l : ℕ} (hl : 0 < l) :
    ∃ (D : Scale G.L), D.Constants G.constants ∧ D.Exact (G.t^l) 1 ∧
      ∃ j, (∀ i, D.high (G.a (center x (b j) i)) (-1)) ∧
        ∃ i, D.Exact (G.a (center x (b j) i)) (-1) := by
  let vec := fun u : Σ j, Variables (R j).n => center x (b u.1) u.2
  have hn : ∃ u, G.a (vec u) ≠ G.constants (MvPolynomial.eval x (vec u)) := by
    obtain ⟨j,i,hi⟩ := hb
    refine ⟨⟨j,i⟩,?_⟩
    simpa only [vec,center_zero,map_zero] using hi
  obtain ⟨D,hf,ht,hw,⟨j,i⟩,he⟩ := G.normalized vec hn hl
  refine ⟨D,hf,ht,j,fun k => ?_,i,?_⟩
  · simpa only [zero_sub] using ht.cancel (hw ⟨j,k⟩)
  have hh := ht.inv.mul he
  rwa [inv_mul_cancel_left₀ ht.nz,add_zero] at hh

/-- All required positive rational slopes share one integral base parameter. -/
theorem steps {r : ℚ} (hr : 0 < r) {m : J → ℕ} (hm : ∀ j, 0 < m j) :
    ∃ (l : ℕ) (e : J → ℕ), 0 < l ∧
      ∀ (L : Type) [Field L] (D : Scale L) (t : L), D.Exact (t^l) 1 →
        ∀ j, D.Exact (t^(e j)) (r / (m j : ℝ)) := by
  obtain ⟨l,hl,h⟩ := common (fun j => r / (m j:ℚ)) (fun j =>
    div_pos hr (Nat.cast_pos.mpr (hm j)))
  choose e he using h
  refine ⟨l,e,hl,fun _ _ _ _ ht j => ?_⟩
  have h' := he j
  push_cast at h'
  apply Scale.Exact.root l hl
  rw [← pow_mul,Nat.mul_comm,pow_mul,← h']
  simpa only [mul_one] using ht.pow (e j)

end BeyondBox.MomentGeometry.Contact
