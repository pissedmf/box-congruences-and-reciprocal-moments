module

public import BeyondBox.MomentGeometry.Motion

/-!
# Uniform transfer of the full path locus to large characteristic
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Generic
open scoped Classical

namespace BeyondBox.MomentGeometry

variable {t : ℕ} {ι L : Type} [Fintype ι] [Field L] {k : Fin t → ℕ} {a : ℕ}

theorem map_powers {R S : Type} [CommRing R] [CommRing S] (r : R →+* S)
    (g : ι → R[X]) (n : ℕ) :
    (∑ i, (g i) ^ n).map r = ∑ i, ((g i).map r) ^ n := by
  change mapRingHom r _ = _
  rw [map_sum]
  exact sum_congr rfl fun i _ => map_pow (mapRingHom r) (g i) n

/-- Fixed degree makes motion stable on passing from a product of fields
to any field quotient. A single positive coefficient survives. -/
theorem push_motion {J : Type} {F : J → Type} [∀ j, Field (F j)]
    (q : (∀ j, F j) →+* L) (x : ι → ∀ j, F j)
    (h : ∀ j, Motion k a univ (fun i => x i j)) :
    Motion k a univ (q ∘ x) := by
  choose f hd he hs hm using h
  choose g hg hp using fun i => assemble (fun j => f j i) (fun j => hd j i (mem_univ _))
  refine ⟨fun i => (g i).map q,fun i _ => natDegree_map_le.trans (hg i),?_,?_,?_⟩
  · intro i _
    have hz : (g i).coeff 0 = x i := by
      funext j
      change proj F j ((g i).coeff 0) = _
      rw [← coeff_map,hp,coeff_zero_eq_eval_zero]
      exact he j i (mem_univ _)
    rw [← coeff_zero_eq_eval_zero,coeff_map,hz]
    rfl
  · intro l
    have hz : (∑ i, g i ^ k l) = C (∑ i, x i ^ k l) := by
      apply separate
      intro j
      rw [map_powers,map_C,map_sum]
      simp only [map_pow,hp]
      exact hs j l
    rw [← map_powers,hz,map_C,map_sum]
    simp only [map_pow,Function.comp_apply]
  · have hn (j) : ∃ i, ((g i).map (proj F j)).natDegree ≠ 0 := by
      obtain ⟨i,_,hi⟩ := hm j
      exact ⟨i,by rwa [hp]⟩
    obtain ⟨i,hi⟩ := motion q g hg hn
    exact ⟨i,mem_univ _,hi⟩

/-- A characteristic-zero theorem at an independent tuple suffices. -/
def Independent (ι : Type) [Fintype ι] (k : Fin t → ℕ) (a : ℕ) : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [CharZero K] [CharZero L] [Algebra K L] (u : ι → L),
    AlgebraicIndependent K u → ¬ Motion k a univ u

theorem sparse {F : ℕ → Type} [∀ n, Field (F n)]
    (h : Independent ι k a) (hF : Growing F) :
    ¬ Dense (fun n => {x : ι → F n | Motion k a univ x}) := by
  let S := fun n => {x : ι → F n | Motion k a univ x}
  intro hs
  obtain ⟨J,hJ,hj⟩ := (ideal S).exists_le_maximal (proper S hs)
  let L := Sections S ⧸ J
  let : Field L := Ideal.Quotient.field J
  let q : Sections S →+* L := Ideal.Quotient.mk J
  have hq (v) (hv : Thin S v) : q v = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hj hv)
  have : CharZero L := char_zero S hF q hq
  exact h _ _ _ (independent S q hq) (push_motion q (point S) (fun j => j.2.property))

theorem hypersurface (h : Independent ι k a) :
    ∃ b : ℕ, ∀ (L : Type) [Field L], (∀ n : ℕ, 0 < n → n ≤ b → (n : L) ≠ 0) →
      ∃ P : MvPolynomial ι L, P ≠ 0 ∧ P.totalDegree ≤ b ∧
        ∀ x, Motion k a univ x → MvPolynomial.eval x P = 0 := by
  by_contra! he
  choose F f hF hP using he
  let : ∀ n, Field (F n) := f
  exact sparse (F := F) h hF fun n Q hq hb => hP n Q hq hb

end BeyondBox.MomentGeometry
