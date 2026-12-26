module

public import BeyondBox.Contact.Factor

/-!
# Cluster exclusion with many digit forms

An escaping coordinate determines a threshold block. Descend a single
leading vector for that entire block. Detection may return a different
coordinate. It has the same threshold and the same growth.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Clustered BoxMoments.Dimension BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Contact

variable {k F α ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
  {Λ : Finset (ι → ℕ)} {K N : ℕ} {S : Site k F α Λ K N} {p : Fin S.s}
  {L : Type} [Field L] {D : Scale L} {f : k →+* L} {y : Variables S.n → L}
  {θ u : ι → ℝ} {v : ℝ} {x : Variables S.n → k}

theorem exclude [IsAlgClosed k] [IsAlgClosed L]
    {ρ : ℝ} (P : Cluster.Precision Λ K ρ N) (hk : 0 < K) (hr : 0 < ρ)
    (hd : 0 < Cluster.degree Λ) (B : Measured S ρ) (C : Conditions S)
    (hf : D.Constants f) (hx : OnLocus S.locus f ((f ∘ S.initial)+y))
    (hm : ∀ a, OnLocus (B.W : Set _) f (keep B.θ a y))
    (G : Directions D S y u) (t : Fin S.s → L)
    (ht : ∀ p, D.Exact (t p) (Cluster.step ρ (S.m p)))
    (hv : ∀ p l j, ((C.T p).read f y j).eval (t p * f (C.z p l)) = 0) : False := by
  obtain ⟨e,he⟩ := G.norm
  obtain ⟨i,hi,him⟩ := factor B hr hd e he
  have hrp : 0 < Cluster.R ρ := by unfold Cluster.R; positivity
  have hui : 0 < u i := lt_of_le_of_lt
    (add_nonneg (by unfold Cluster.eta; positivity) (mul_nonneg hrp.le (B.pos i))) hi
  obtain ⟨hb,ht'⟩ := slice G i hui him
  obtain ⟨x,hx',hne,hl⟩ := descend hf (hm (B.θ i)) hb ht'
  obtain ⟨j,p,d,n,ha,hd',hn,hz⟩ := detect B C.T hx' hne
  obtain ⟨hej,hrj⟩ := unmask (C.T p) j n (read hl (C.T p) j n hz)
  have huj : u j = u i := le_antisymm (him j hej)
    (neg_le_neg_iff.mp (hrj.bound (linear_high ((C.T p).b j) hf (G.bound j) n)))
  rw [← huj] at hrj
  have hw := (C.T p).ceiling P hk hr ha hf hx G.positive G.upper G.budget
    G.bound (ht p) (C.distinct p) (C.nonzero p) (hv p) hrj hn
  have hstep : Cluster.step ρ (S.m p) * d ≤ Cluster.R ρ * B.θ j := by
    rw [Cluster.step,div_mul_eq_mul_div,div_le_iff₀ (Nat.cast_pos.mpr (S.pos p)),mul_assoc]
    exact mul_le_mul_of_nonneg_left hd' hrp.le
  rw [hej] at hstep
  exact hi.not_ge (huj ▸ hw.trans (add_le_add_right hstep _))

end BeyondBox.Contact
