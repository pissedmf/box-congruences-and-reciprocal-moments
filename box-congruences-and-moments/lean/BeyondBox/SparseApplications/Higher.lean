module

public import BeyondBox.SparseApplications.Charts
public import BeyondBox.SparseApplications.Scalar

/-!
# The higher-dimensional count on a common small-doubling alphabet
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Slicing
open scoped Classical

namespace BeyondBox.SparseApplications

open scoped Pointwise

namespace Projection

variable {ι : Type*} [Fintype ι] {p n m r J k a b q : ℕ} [Fact p.Prime]
  {linear : Bool} {V E : Finset (ι → ZMod p)} {A : Finset (ZMod p)}

def append (u : Fin (n+1) → ι → Fin (a+1)) (v : ι → Fin (a+1)) :
    Coord n → ι → Fin (a+1)
  | .inl i => u i.succ
  | .inr j => if j = 0 then u 0 else v

/-- The geometric inputs concern the variety before any restriction
to a grid. The auxiliary field can contain the geometric generic
fibre. The last vector z tests a rank increase on the boundary span.
When no rank increase is needed one may use zero. -/
def Projective (V : Finset (ι → ZMod p)) (n d r J q a b : ℕ) (linear : Bool) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : CharP L p) (B : Set (ι → L)),
    Nonempty (Sections B (n+1) d) ∧
    ∀ u : Fin (n+1) → ι → Fin (a+1), (∀ x ∈ B, ¬∀ i, lin (u i) x = 0) →
      ∃ (S : Finset (ι → L)) (z : ι → L), S.card ≤ d ∧
      ∀ v : ι → Fin (a+1), Set.InjOn (lin (F := L) v) ↑S → (z ≠ 0 → lin v z ≠ 0) →
        Nonempty (Birational V (append u v) q b d r J linear)

theorem projective_charts (ha : (m+1)*(m+1)+1 ≤ a) (hab : a ≤ b)
    (he : E ⊆ V) (hs : (expanded ι n a b A).Nonempty)
    (hx : ∀ x ∈ E, ∀ i, x i ∈ A)
    (hg : b < p → Projective V n (m+1) r J q a b linear) (k : ℕ) :
    ∃ π, b < p → Charts (expanded ι n a b A) E q b n k (m+1) r J linear
      ((m+1 : ℕ) : ℝ) π := by
  by_cases h : b < p
  · obtain ⟨L,hL,hc,B,⟨T⟩,hgen⟩ := hg h
    have hp := hab.trans_lt h
    obtain ⟨u,hu⟩ := finite_rows hp (show m+1 ≤ a by nlinarith) T
    obtain ⟨S,z,hS,hv⟩ := hgen u hu
    obtain ⟨v,hin,hz⟩ := extra_row hp ha S hS z
    obtain ⟨Y⟩ := hv v hin hz
    exact ⟨project (append u v),fun _ => charts Y he hs hx k⟩
  exact ⟨0,fun hp => (h hp).elim⟩

def growth (K : ℝ) (u v : ℕ) := Slicing.cost (Slicing.cost K (u+u)) (v+v)

def expansion (K : ℝ) (u v : ℕ) := Slicing.cost (Slicing.cost K (u+u)) v * Slicing.cost K u

/-- The constants may depend on the ambient dimension, geometry bounds,
doubling, slack in the height condition, and epsilon. The prime,
coefficients of the equations and actual set do not enter the constant. -/
theorem higher [Nonempty ι] (n m r J q a b : ℕ) (linear : Bool)
    (ha : (m+1)*(m+1)+1 ≤ a) (hab : a ≤ b) {K Z ε : ℝ}
    (hK : 0 ≤ K) (hZ : 1 ≤ Z) (hε : 0 < ε)
    (h₁ : ∀ C : ℝ, 0 ≤ C → ScalarInput (window (m+1)) C (ε/2))
    (h₂ : ∀ C : ℝ, 0 ≤ C →
      ScalarInput (Curves.copies (Fin (m+1)) (window (m+1))) C (ε/2)) :
    ∃ B : ℝ, ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)), A.Nonempty →
      ((A+A).card : ℝ) ≤ K * A.card → (A.card : ℝ)^(m+1) ≤ Z * p →
      ∀ V : Finset (ι → ZMod p), (b < p → Projective V n (m+1) r J q a b linear) →
      ((V.filter (fun x => ∀ i, x i ∈ A)).card : ℝ) ≤
        B * (A.card : ℝ)^power n (m+1) linear ε := by
  let u := Fintype.card ι * a
  let v := Fintype.card (Coord n) * b
  have ha' : 0 < a := by omega
  have hb' := ha'.trans_le hab
  have hu : u ≠ 0 := (Nat.mul_pos Fintype.card_pos ha').ne'
  have hv : v ≠ 0 := (Nat.mul_pos Fintype.card_pos hb').ne'
  let H := expansion K u v
  let C := growth K u v
  have hc : 0 ≤ C := zero_le_one.trans
    (cost_one _ (zero_le_one.trans (cost_one _ hK)))
  obtain ⟨k,L,hL,hbudget⟩ := budgets m hε.le (h₁ C hc) (h₂ C hc)
  refine ⟨(b : ℝ)^Fintype.card ι +
    sliceCost k m r J C L (H^(m+1)*Z) ((m+1 : ℕ) : ℝ) *
      H^power n (m+1) linear ε,?_⟩
  intro p hp A hA hd ht V hg
  let E := V.filter fun x => ∀ i, x i ∈ A
  have env : Envelope A (expanded ι n a b A) H C := common hA hK hd hu hv
  have he : E ⊆ V := filter_subset _ _
  have hx : ∀ x ∈ E, ∀ i, x i ∈ A := fun _ h => (mem_filter.mp h).2
  obtain ⟨π,hπ⟩ := projective_charts ha hab he env.nonempty hx hg k
  exact Slicing.higher hA hε.le hL (Nat.cast_nonneg _) hZ ht env
    (fun _ => hbudget _ _ env.nonempty env.doubling) π hπ

end Projection

end BeyondBox.SparseApplications
