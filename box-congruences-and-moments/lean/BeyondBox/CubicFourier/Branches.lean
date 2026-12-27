module

public import BeyondBox.CubicFourier.Monodromy
public import BeyondBox.Icosahedron.Quintic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic.FieldSimp

/-!
# The branch slopes and exceptional vertical specializations
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open Icosahedron

variable {p : ℕ} [Fact p.Prime]

theorem branch_nonzero (hp : 5 < p) (hm : p % 15 = 2) (x : ZMod p) :
    A₀ x ≠ 0 ∧ B₀ x ≠ 0 := by
  have h₃ : (3 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h₅ : (5 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  constructor
  · intro h
    unfold A₀ at h
    have hs : IsSquare ((5 : ℕ) : ZMod p) := by
      refine ⟨(2 * x + 15) / 5, ?_⟩
      push_cast
      field_simp
      linear_combination -4 * h
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hr := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
      (p := 5) (q := p) (by decide) (by omega)).mpr hs
    have hc : (p : ZMod 5) = 2 := by
      have h' : p = 2 + 5 * (p / 5) := by omega
      have hz : (5 : ZMod 5) = 0 := by decide
      rw [h', Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_ofNat, hz, zero_mul, add_zero]
    rw [hc] at hr
    obtain ⟨u, hu⟩ := hr
    exact (show ∀ z : ZMod 5, 2 ≠ z * z by decide) u hu
  · intro h
    let y := x + 7
    have he : y ^ 2 + y + 1 = 0 := by
      unfold y
      unfold B₀ at h
      linear_combination h
    have hy : y ^ 3 = 1 := by linear_combination (y - 1) * he
    have hz : y ≠ 0 := by intro hz; simp [hz] at hy
    have ht : y ^ 2 = y := by
      have hc : p = 3 * (p / 3) + 2 := by omega
      have hf := ZMod.pow_card y
      conv_lhs at hf => rhs; rw [hc]
      rw [pow_add, pow_mul, hy, one_pow, one_mul] at hf
      exact hf
    have hy1 : y = 1 := mul_left_cancel₀ hz (by rw [mul_one, ← sq, ht])
    apply h₃
    rw [hy1] at he
    linear_combination he

variable {k K I : Type*} [Field k] [Field K]

theorem private_slope (ι : ZMod p →+* K) (hi : Function.Injective ι)
    (hp : 5 < p) (hm : p % 15 = 2) (γ : K) (hγ : A₀ γ * B₀ γ = 0) :
    ∀ a, ι a ≠ γ := by
  rintro a rfl
  have h : ι (A₀ a * B₀ a) = ι 0 := by simpa [A₀, B₀, map_ofNat] using hγ
  exact (mul_ne_zero (branch_nonzero hp hm a).1 (branch_nonzero hp hm a).2) (hi h)

/-- Discard one specialization for each pair of distinct slopes and all classes
where a translated D vanishes. -/
theorem exceptional_lines [Fintype k] (ι : k →+* K) (hi : Function.Injective ι)
    (s : Finset I) (b c : I → k) (γ : I → K)
    (out : ∀ i ∈ s, ∀ a, ι a ≠ γ i)
    (uniq : ∀ i ∈ s, ∀ j ∈ s, γ i = γ j → (b i,c i) = (b j,c j) → i = j) :
    ∃ E : Finset k, #E ≤ #s + #s ^ 2 ∧
      ∀ D ∉ E, (∀ i ∈ s, D + b i ≠ 0) ∧
      Set.InjOn (fun i => γ i * (ι D + ι (b i)) - ι (c i)) ↑s := by
  let crossings := (s ×ˢ s).image fun t =>
    (γ t.2 * ι (b t.2) - γ t.1 * ι (b t.1) + ι (c t.1) - ι (c t.2)) / (γ t.1 - γ t.2)
  let bad := univ.filter fun D => ι D ∈ crossings
  let zeros := s.image fun i => -b i
  have hb : #bad ≤ #s ^ 2 := by
    refine le_trans (card_le_card_of_injOn ι (t := crossings)
      (fun _ hd => (mem_filter.mp hd).2) hi.injOn) ?_
    exact card_image_le.trans (by rw [card_product, sq])
  refine ⟨zeros ∪ bad, (card_union_le _ _).trans (Nat.add_le_add card_image_le hb), ?_⟩
  intro D hd
  constructor
  · intro i hsi e
    exact hd (mem_union_left _ (mem_image.mpr ⟨i,hsi,(eq_neg_of_add_eq_zero_left e).symm⟩))
  · intro i hsi j hsj e
    by_cases h : γ i = γ j
    · apply uniq i hsi j hsj h
      by_contra h'
      apply private_parallel ι hi (γ i) (out i hsi) _ _ _ _ h' (ι D)
      simpa only [← h] using e
    · exact (hd (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
        mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hsi,hsj⟩,(crossing _ _ _ _ _ _ _ h e).symm⟩⟩))).elim

end BeyondBox.CubicFourier
