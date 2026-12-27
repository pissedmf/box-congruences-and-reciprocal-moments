module

public import BeyondBox.ArithmeticChart.Packets

/-!
# One elimination step with degree-independent closed data
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {F : Type*} [Field F] {m M d o r t : ℕ}
  {x : Fin m → F} {z : F} {P T : Finset (Form (Fin (m+1)))}

def nextClosed (d : ℕ) := max d (prefixBudget d)
def nextOpen (d t : ℕ) := max t (max (growth d d d) (testCost d t))
def nextCount (d o : ℕ) := max o ((o+1)*d+1)
def nextRelation (d o : ℕ) := max (growth d d d) (o+2)

/-- The field-degree and height bound for reconstructing the last coordinate
will only need the relation H and a point on the prefix. -/
def Step (M d o t : ℕ) (P T : Finset (Form (Fin (m+1)))) (x : Fin m → F) :=
  ∃ A B : Finset (Form (Fin m)), (∀ Q ∈ A, Cost M (nextClosed d) Q) ∧
    (∀ Q ∈ B, Cost M (nextOpen d t) Q) ∧ B.card ≤ M^nextCount d o ∧
    x ∈ locus A F ∧ passes x B ∧
    ∀ y : Fin m → AlgebraicClosure ℚ, y ∈ locus A (AlgebraicClosure ℚ) → passes y B →
      ∃ (w : AlgebraicClosure ℚ) (H : OneVar (Fin m)), Short M (nextRelation d o) H ∧
        0 < (fibre y H).natDegree ∧ (fibre y H).natDegree ≤ d+1 ∧ (fibre y H).eval w = 0 ∧
        Fin.cons w y ∈ locus P (AlgebraicClosure ℚ) ∧ passes (Fin.cons w y) T

theorem bounded_step (hm : 2 ≤ M) (hp : ∀ Q ∈ P, Cost M d Q)
    (ht : ∀ Q ∈ T, Cost M t Q) (hc : T.card ≤ M^o) (hx : Fin.cons z x ∈ locus P F)
    (hu : passes (Fin.cons z x) T) (hn : ∃ Q ∈ P, fibre x (dropFirst Q) ≠ 0) :
    Step M d o t P T x := by
  obtain ⟨H,r,hH,hr,hd,hdeg,hz,hR⟩ := eliminant hp hx hn
  have hl : evaluate x (H.coeff r) ≠ 0 := by
    rw [← fibre_coeff,← hdeg,coeff_natDegree,ne_eq,leadingCoeff_eq_zero]
    intro h
    rw [h,natDegree_zero] at hdeg
    omega
  obtain ⟨U,hC,hb,hU,hf⟩ := select_tests
    (fun u : Pack r T => packet H d t u) (packet_short ht hd hH) (packet_nonzero d t hu hl hz)
  have hM : 1 ≤ M := by omega
  refine ⟨closedPrefix P H r d,insert (H.coeff r) U,?_,?_,?_,closed_vanish.mpr ⟨hdeg.le,hR⟩,
    ?_,?_⟩
  · exact fun Q hQ => (closed_cost hp hH Q hQ).mono (le_max_right _ _)
  · intro Q hQ
    rcases mem_insert.mp hQ with rfl|he
    · exact (hH _).mono ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hb Q he).mono ((le_max_right _ _).trans (le_max_right _ _))
  · have hh := hC.trans (pack_card hm hc hd)
    refine (card_insert_le _ _).trans ((Nat.add_le_add hh (one_le_pow₀ (n := (o+1)*d) hM)).trans ?_)
    rw [← mul_two]
    apply le_trans _ (pow_le_pow_right₀ hM (show (o+1)*d+1 ≤ nextCount d o from le_max_right _ _))
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ hm
  · exact fun Q hQ => (mem_insert.mp hQ).elim (fun he => he.symm ▸ hl) (hU Q)
  · intro y hy hB
    obtain ⟨h₁,h₂⟩ := closed_vanish.mp hy
    have hL := hB _ (mem_insert_self _ _)
    have hv : (fibre y H).natDegree = r :=
      fibre_degree_eq H y hL fun i hi => by
        rw [← fibre_coeff]
        exact coeff_eq_zero_of_natDegree_lt (h₁.trans_lt hi)
    have hg := hf y fun Q hQ => hB Q (mem_insert_of_mem hQ)
    obtain ⟨w,hw,hg'⟩ := solve_tests ht hr hd hv hg
    exact ⟨w,H,hH.mono (le_max_left _ _),hr.trans_eq hv.symm,
      hv.le.trans (hd.trans (Nat.le_succ _)),hw,h₂.roots hL hw,hg'⟩

end BeyondBox.ArithmeticChart
