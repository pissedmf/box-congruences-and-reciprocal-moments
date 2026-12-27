module

public import BeyondBox.CubicRows.Standard

/-!
# Uniform genus and rational-point accounting after completion
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicRows

open CubicFourier

theorem layer_total {k : Type} [Fintype k] (n : ℕ) (f : Fin n → Option k) :
    (∑ x, #(layer n f (some x))) + #(layer n f none) = n := by
  rw [add_comm, ← Fintype.sum_option (fun x => #(layer n f x))]
  simp only [layer,card_eq_sum_ones]
  rw [sum_fiberwise]
  simp

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] {ι : ZMod p →+* Ω}

theorem genus_bound (A : Library ι) {C n} (f : A.Cover C n) (E : Finset Ω)
    (he : #E ≤ 16) (hn : 0 < n) (hn' : n ≤ 81) (hp : 81 < p)
    (h : ∀ z ∉ E, A.geometric f (some z) = n) :
    A.genus C ≤ 1377 := by
  have hr := A.riemann_hurwitz f E hn (by omega) h
  have ht : (∑ z ∈ E, (n - A.geometric f (some z))) ≤ 16 * 81 := by
    refine (sum_le_sum (s := E) (fun z _ =>
      (Nat.sub_le n (A.geometric f (some z))).trans hn')).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ he
  omega

/-- Turn the generic geometric data into a model for any product of at
most four cubic root counts. No finite branch point is rational. -/
theorem model (A : Library ι) (hp : 81 < p)
    (S : Finset (Fin 4)) (r : Fin 4 → ZMod p → ℂ)
    (P : ↥S → Equation (ZMod p)) (E : Finset Ω)
    (he : #E ≤ 16) (hrat : ∀ x, ι x ∉ E)
    (hlead : ∀ i, (P i).d ≠ 0)
    (hdisc : ∀ i, ∀ z ∉ E, (P i).disc ι z ≠ 0)
    (htr : Transitive ι P) (hcount : ∀ (i : ↥S) x, r i.val x = (#((P i).fibre x) : ℂ)) :
    Nonempty (WeilModel S r 1377) := by
  have hs : Fintype.card ↥S ≤ 4 := by simpa using card_le_univ S
  have hn : 3 ^ Fintype.card ↥S ≤ 81 := pow_le_pow_right₀ (by decide : 1 ≤ (3 : ℕ)) hs
  obtain ⟨C,f,hg,heq⟩ := A.completion ↥S P E hlead hdisc htr
  let m := A.points C
  let g := A.projection f
  have hinf : #(layer m g none) ≤ 81 := (A.fibre_cap f _).trans hn
  have hgen := genus_bound A f E he (by positivity) hn hp hg
  have hsum (x : ZMod p) : ∏ i ∈ S, r i x = (#(layer m g (some x)) : ℂ) := by
    obtain ⟨e⟩ := heq x (hrat x)
    have hc := Fintype.card_congr e
    rw [Fintype.card_coe, Fintype.card_pi] at hc
    simp only [Fintype.card_coe] at hc
    rw [← Finset.prod_coe_sort S (fun i => r i x)]
    simp_rw [hcount]
    exact (Nat.cast_prod _ _).symm.trans (by exact_mod_cast hc.symm)
  refine ⟨⟨A.genus C,m,#(layer m g none),by exact_mod_cast hgen,?_,?_,?_⟩⟩
  · exact_mod_cast hinf.trans (by decide : 81 ≤ 1377)
  · simp_rw [hsum]
    exact_mod_cast layer_total m g
  · simpa only [m,ZMod.card] using A.hasse_weil C

end BeyondBox.CubicRows
