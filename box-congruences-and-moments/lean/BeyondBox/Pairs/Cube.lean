module

public import BeyondBox.Pairs.Patterns

/-!
# Projection bound for sign vectors in a subspace
-/

@[expose] public section

noncomputable section

open Finset Module
open scoped Classical

namespace BeyondBox.Pairs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def sign (s : Finset ι) (i : ι) : ℝ := if i ∈ s then 1 else -1

omit [Fintype ι] in
theorem unique : Function.Injective (sign (ι := ι)) := by
  intro s t h
  ext i
  have he := congrFun h i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [sign,hs,ht] at he ⊢ <;> linarith

def space (S : Finset (Finset ι)) := Submodule.span ℝ (sign '' (S : Set (Finset ι)))

def dim (S : Finset (Finset ι)) := finrank ℝ (space S)

omit [Fintype ι] in
theorem sign_mem {S : Finset (Finset ι)} {s} (hs : s ∈ S) : sign s ∈ space S :=
  Submodule.subset_span ⟨s,hs,rfl⟩

theorem by_dimension (S : Finset (Finset ι)) : S.card ≤ 2 ^ dim S := by
  let V := space S
  let f (s : S) := Dual.eval ℝ V (⟨sign s.val,sign_mem s.property⟩ : V)
  let p : ι → Dual ℝ V := fun i => (LinearMap.proj i).domRestrict V
  let U := Submodule.span ℝ (Set.range p)
  have hm (i) : p i ∈ U := Submodule.subset_span (Set.mem_range_self i)
  have he : (profiles univ f U).card = S.card := by
    rw [profiles,card_image_of_injective,card_univ,Fintype.card_coe]
    intro a b h
    apply Subtype.ext
    apply unique
    exact funext fun i => DFunLike.congr_fun h ⟨p i,hm i⟩
  have hh (v) (hv : v ∈ Set.range p) :
      ((univ.image fun i => f i v).card : ℝ) ≤ 2 := by
    obtain ⟨j,rfl⟩ := hv
    have h : (univ.image fun i => f i (p j)) ⊆ ({1,-1} : Finset ℝ) := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      change sign i.val j ∈ _
      rw [sign]
      split <;> simp
    have hf := card_le_card h
    have hk : ({1,-1} : Finset ℝ).card ≤ 2 := by norm_num
    exact_mod_cast hf.trans hk
  have hc := measure_more univ f ⊥ U (Set.range p) bot_le rfl 2 hh
  rw [he] at hc
  have hr : finrank ℝ U ≤ dim S :=
    (U.finrank_le).trans_eq (by simp [dim,V])
  have hs : (S.card:ℝ) ≤ 1 * 2 ^ dim S := hc.trans
    (mul_le_mul (by exact_mod_cast blank univ f)
      (pow_le_pow_right₀ (by norm_num) ((Nat.sub_le ..).trans hr)) (by positivity) zero_le_one)
  rw [one_mul] at hs
  exact_mod_cast hs

end BeyondBox.Pairs
