module

public import BeyondBox.GranvilleTwists.PlaneLines
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Factoring the plane equation and disposing of all linear factors
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset
open scoped Classical

namespace BeyondBox.GranvilleTwists

namespace Plane

variable {f : Polynomial ℤ} {m l : ℕ}

abbrev Curved (n : ℕ) := {Q : Poly // Irreducible Q ∧ 2 ≤ Q.totalDegree ∧ Q.totalDegree ≤ n}

def locus (i : Curved f.natDegree) (z : IPair f) := eval (coord z) i.val = 0

def Pieces (f : Polynomial ℤ) (m l : ℕ) (Q : Poly) : Prop :=
  ∃ (B : Finset (IPair f)) (I : Finset (Curved f.natDegree)),
    B.card ≤ Q.totalDegree ∧ I.card ≤ Q.totalDegree ∧
      ∀ z, eval (coord z) Q = 0 →
        OnLine f m l z.1.val z.2.val ∨ z ∈ B ∨ ∃ i ∈ I, locus i z

theorem degree_positive {Q : Poly} (hi : Irreducible Q) : 0 < Q.totalDegree := by
  by_contra! h
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  have hc : Q.coeff 0 ≠ 0 := by
    intro h
    rw [h,map_zero] at he
    exact hi.ne_zero he
  apply hi.not_isUnit
  rw [he]
  exact IsUnit.map C (isUnit_iff_ne_zero.mpr hc)

theorem one_piece (hm : 0 < m) (hl : 0 < l) {r : ℂ}
    (hr : (complexForm f).eval r = 0) (heq : equation f m l ≠ 0)
    {Q : Poly} (hi : Irreducible Q) (hd : Q ∣ equation f m l) :
    Pieces f m l Q := by
  have hdeg := degree_positive hi
  by_cases hc : 2 ≤ Q.totalDegree
  · have hu := (totalDegree_le_of_dvd_of_isDomain hd heq).trans (degree_equation f m l)
    let i : Curved f.natDegree := ⟨Q,hi,hc,hu⟩
    refine ⟨∅,{i},by simp,by rw [card_singleton]; omega,fun _ h ↦ ?_⟩
    exact Or.inr (Or.inr ⟨i,mem_singleton_self _,h⟩)
  have hQ : Q.totalDegree = 1 := by omega
  by_cases hn : ∃ z : IPair f, eval (coord z) Q = 0
  · obtain ⟨z,hz⟩ := hn
    refine ⟨{z},∅,by simp [hQ],by simp,?_⟩
    intro w hw
    by_cases he : w = z
    · exact Or.inr (Or.inl (mem_singleton.mpr he))
    exact Or.inl (two_points hQ hd hw hz he hm hl hr)
  exact ⟨∅,∅,by simp,by simp,fun z hz ↦ False.elim (hn ⟨z,hz⟩)⟩

theorem product {Q R : Poly} (hq : Q ≠ 0) (hr : R ≠ 0)
    (p : Pieces f m l Q) (q : Pieces f m l R) :
    Pieces f m l (Q*R) := by
  obtain ⟨B,I,hB,hI,hQ⟩ := p
  obtain ⟨D,J,hD,hJ,hR⟩ := q
  have he := totalDegree_mul_of_isDomain hq hr
  refine ⟨B ∪ D, I ∪ J,?_,?_,?_⟩
  · rw [he]
    exact (card_union_le _ _).trans (Nat.add_le_add hB hD)
  · rw [he]
    exact (card_union_le _ _).trans (Nat.add_le_add hI hJ)
  intro z hz
  rw [map_mul,mul_eq_zero] at hz
  rcases hz with h | h
  · rcases hQ z h with h | h | ⟨i,hi,hi'⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (mem_union_left _ h))
    exact Or.inr (Or.inr ⟨i,mem_union_left _ hi,hi'⟩)
  · rcases hR z h with h | h | ⟨i,hi,hi'⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (mem_union_right _ h))
    exact Or.inr (Or.inr ⟨i,mem_union_right _ hi,hi'⟩)

theorem all_pieces (hm : 0 < m) (hl : 0 < l) {r : ℂ}
    (hr : (complexForm f).eval r = 0) (heq : equation f m l ≠ 0) :
    Pieces f m l (equation f m l) := by
  suffices h : ∀ Q : Poly, Q ∣ equation f m l → Pieces f m l Q from h _ dvd_rfl
  intro Q
  induction Q using WfDvdMonoid.induction_on_irreducible with
  | zero =>
    intro h
    exact False.elim (heq (zero_dvd_iff.mp h))
  | unit u hu =>
    intro _
    refine ⟨∅,∅,by simp,by simp,fun z hz ↦ ?_⟩
    exact False.elim ((IsUnit.map (eval (coord z)) hu).ne_zero hz)
  | mul a i ha hi ih =>
    intro h
    have hi' : i ∣ equation f m l := (dvd_mul_right _ _).trans h
    have ha' : a ∣ equation f m l := (dvd_mul_left _ _).trans h
    exact product hi.ne_zero ha (one_piece hm hl hr heq hi hi') (ih ha')

/-- The decomposition required for the collision estimate, constructed
from the polynomial itself. The residual set only needs one point per
linear component. -/
def components (hf : 1 < (complexForm f).roots.toFinset.card) : PlanePieces f where
  Index := Curved f.natDegree
  locus := locus
  degree := fun i ↦ i.val.totalDegree
  range := fun i ↦ i.property.2
  split := by
    intro m l hm hl
    by_cases hx : Nonempty (IArg f)
    · obtain ⟨r,hr,-⟩ := one_lt_card.mp hf
      have hroot := (Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp hr)).2
      have hne := equation_ne (m := m) hx.some hl hroot
      obtain ⟨B,I,hB,hI,h⟩ := all_pieces hm hl hroot hne
      have hn := degree_equation f m l
      exact ⟨B,I,(hB.trans hn).trans (Nat.le_add_left _ _),hI.trans hn,
        fun _ hz ↦ h _ (equation_zero hz)⟩
    exact ⟨∅,∅,by simp,by simp,fun z _ ↦ False.elim (hx ⟨z.1⟩)⟩

end Plane

end BeyondBox.GranvilleTwists
