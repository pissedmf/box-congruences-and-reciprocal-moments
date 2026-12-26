module

public import BeyondBox.Contact.Rows

/-!
# Detection of a projected direction by a residual contact

The order is signed. Its nonnegative part controls how far we have to
read in the table, even when the section has a pole.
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

def Deep (S : Site k F α Λ K N) (θ : ι → ℝ) (x : Variables S.n → k) : Prop :=
  ∀ i p, N * S.A p < S.m p → S.sections x i ≠ 0 →
    θ i * (S.data.residual N p : ℝ) ≤ ((S.point p).ord (S.sections x i) : ℝ)

/-- A measured space of displacements after imposing the ordinary marks. -/
structure Measured (S : Site k F α Λ K N) (ρ : ℝ) where
  θ : ι → ℝ
  pos : ∀ i, 0 ≤ θ i
  budget : ∀ e : Λ, Cluster.weight e.val θ < 1-ρ
  W : Submodule k (Variables S.n → k)
  contact : ∀ x ∈ W, Deep S θ x → x = 0

theorem detect {ρ : ℝ} (B : Measured S ρ) (T : ∀ p, Table S p)
    (hx : x ∈ B.W) (hn : x ≠ 0) :
    ∃ (i : ι) (p : Fin S.s) (d n : ℕ), N * S.A p < S.m p ∧
      (d:ℝ) ≤ B.θ i * S.m p ∧ n ≤ S.A p + d ∧
      ((T p).read (RingHom.id k) x i).coeff n ≠ 0 := by
  have h : ¬Deep S B.θ x := fun h => hn (B.contact x hx h)
  unfold Deep at h
  push Not at h
  obtain ⟨i,p,ha,hs,ho⟩ := h
  let z := (S.point p).ord (S.sections x i)
  let c (q) := S.curve.charge (S.poles i) (S.sections x i) (S.q q)
  have hd : ∑ q, c q ≤ S.data.h i := Poles.Curve.contacts (S.bounded (unpack x) i) hs S.q
  have hc : z.toNat ≤ c p := Int.toNat_le.mpr (S.curve.charge_ge _ _ _)
  have ht : c p ≤ ∑ q, c q := single_le_sum (fun q _ => Nat.zero_le (c q)) (mem_univ p)
  have hh : S.A p + z.toNat < (T p).H :=
    lt_of_le_of_lt (Nat.add_le_add_left (hc.trans (ht.trans hd)) _) ((T p).sections i)
  obtain ⟨n,hn',hl⟩ := Poles.Place.Parameter.seen ((T p).approximation x i) hs
    (Int.self_le_toNat z) hh
  refine ⟨i,p,z.toNat,n,ha,?_,hn',hl⟩
  by_cases hz : 0 ≤ z
  · rw [← Int.cast_natCast,Int.toNat_of_nonneg hz]
    exact ho.le.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (B.pos i))
  rw [Int.toNat_of_nonpos (le_of_not_ge hz),Nat.cast_zero]
  exact mul_nonneg (B.pos i) (Nat.cast_nonneg _)

end BeyondBox.Contact
