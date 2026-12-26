module

public import BeyondBox.Pairs.Frequency

/-!
# Counting a frequency slice with a prescribed nested sign pattern
-/

@[expose] public section

noncomputable section

open Finset Module
open scoped Classical

namespace BeyondBox.Pairs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Real

variable {s : Finset (ι → ℤ)} {H q : ℝ} {n : ℕ}

theorem on_axes (hH : 1 ≤ H) (h : ∀ k ∈ s, ∀ i, |(k i:ℝ)| ≤ H) :
    width s test ⊤ (5*H) := by
  refine ⟨_,(Pi.basisFun ℝ ι).span_eq,?_⟩
  rintro _ ⟨i,rfl⟩
  exact interval _ hH (fun k _ => ⟨_,(cube_axis k i).symm⟩)
    (fun k hk => by rw [cube_axis]; linarith [h k hk i])

theorem sign_width (S : Finset (Finset ι)) (hH : 1 ≤ H)
    (h : ∀ k ∈ s, ∀ a ∈ S, |test k (sign a)| ≤ 2*H) :
    width s test (space S) (5*H) := by
  refine ⟨_,rfl,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact interval _ hH (fun k _ => measure_integer k a) (fun k hk => h k hk a ha)

omit [DecidableEq ι] in
theorem zero_sum (he : ∀ k ∈ s, ∑ i, k i = 0) :
    (profiles s test (Submodule.span ℝ {(1:ι → ℝ)})).card ≤ 1 := by
  rw [card_le_one]
  intro f hf g hg
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hf
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hg
  ext x
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp x.property
  rw [LinearMap.domRestrict_apply,LinearMap.domRestrict_apply,← hc,map_smul,map_smul]
  have h₀ (j : ι → ℤ) (hj : j ∈ s) : test j 1 = 0 := by
    change ∑ i, (1:ι → ℝ) i * (j i:ℝ) = 0
    simp only [Pi.one_apply,one_mul,← Int.cast_sum,he j hj,Int.cast_zero]
  rw [h₀ _ hk,h₀ _ hl]

theorem box [Nonempty ι] (p : Fin n → Finset (Finset ι)) (hm : Antitone p)
    (hp : ∀ j, univ ∈ p j) (he : ∀ k ∈ s, ∑ i, k i = 0)
    (hH : 1 ≤ H) (h : ∀ k ∈ s, ∀ i, |(k i:ℝ)| ≤ H)
    (ht : ∀ j : Fin n, 1 ≤ H * exp (-q * (j.val+1)))
    (ha : ∀ j, ∀ k ∈ s, ∀ a ∈ p j, |test k (sign a)| ≤ 2*(H*exp (-q*(j.val+1)))) :
    (s.card:ℝ) ≤ (5*H)^(Fintype.card ι - 1) *
      ∏ j, exp (-q*((dim (p j):ℝ)-1)) := by
  let W := Submodule.span ℝ {(1:ι → ℝ)}
  have hw : finrank ℝ W = 1 := finrank_span_singleton one_ne_zero
  have hv : Antitone (fun j => space (p j)) := by
    intro i j hij
    exact Submodule.span_mono (Set.image_mono (hm hij))
  have hu (j) : W ≤ space (p j) := by
    apply Submodule.span_le.mpr
    rw [Set.singleton_subset_iff]
    have hh := sign_mem (hp j)
    rwa [show sign (univ : Finset ι) = 1 by ext i; simp [sign]] at hh
  have hb := nested s test ⊤ W (5*H) q (fun j => space (p j)) (by linarith)
    (on_axes hH h) le_top hw (zero_sum he) hv hu (fun _ => le_top) (by
      intro j
      rw [mul_assoc]
      exact sign_width _ (ht j) (ha j))
  simpa [all,dim] using hb

end BeyondBox.Pairs
