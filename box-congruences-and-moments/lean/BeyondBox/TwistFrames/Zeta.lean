module

public import BeyondBox.TwistFrames.Counts
public import Mathlib.Analysis.PSeries

/-!
# The primitive normalization and local products
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Classical

namespace BeyondBox.TwistFrames

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections

open scoped Topology

def primitive (p : ℕ) : ℝ := if p.Prime then 1-1/(p:ℝ)^2 else 1

theorem primitive_prod : HasProd primitive z := by
  let f := fun p : ℕ => if p.Prime then 1/(p:ℝ)^2 else 0
  have hs : Summable f := by
    refine Summable.of_nonneg_of_le (fun p => by unfold f; split <;> positivity)
      (fun p => ?_) (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    unfold f
    split
    · exact le_rfl
    · positivity
  have hm : Multipliable primitive := by
    apply (multipliable_one_sub_of_summable hs.norm).congr
    intro p
    by_cases h : p.Prime <;> simp [primitive,f,h]
  exact hm.hasProd

theorem primitive_range (p : ℕ) : primitive p ∈ Set.Icc (0:ℝ) 1 := by
  by_cases hp : p.Prime
  · have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
    have he := (div_le_one (by positivity : 0 < (p:ℝ)^2)).mpr (one_le_pow₀ h1)
    simp only [primitive,ite_eq_left hp,Set.mem_Icc]
    exact ⟨sub_nonneg.mpr he,sub_le_self _ (by positivity)⟩
  · simp [primitive,hp]

theorem z_range : z ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨primitive_prod.nonneg fun _ => (primitive_range _).1,le_of_tendsto primitive_prod ?_⟩
  exact Eventually.of_forall fun _ => prod_le_one₀ (fun _ _ => (primitive_range _).1)
    (fun _ _ => (primitive_range _).2)

theorem z_mul (p : ℕ) (hp : p.Prime) :
    primitive p * (1 + 1/(p:ℝ))⁻¹ = 1 - (p:ℝ)⁻¹ := by
  have h := hp.pos
  rw [primitive,ite_eq_left hp]
  field_simp
  ring

private theorem finite_prod (s : Finset ℕ) (f : ℕ → ℝ) :
    HasProd (fun p => if p ∈ s then f p else 1) (∏ p ∈ s, f p) := by
  have hl : HasProd (fun p => if p ∈ s then f p else 1)
      (∏ p ∈ s, if p ∈ s then f p else 1) := hasProd_prod_of_ne_finset_one (s := s)
    (f := fun p => if p ∈ s then f p else 1) (fun p hp => ite_eq_right hp)
  simpa only [prod_ite_mem,inter_self] using hl

theorem product_compare {a b : ℕ → ℝ} {B : ℝ} (ha : Multipliable a) (hb : HasProd b B)
    (s : Finset ℕ) (f g : ℕ → ℝ) (h : ∀ p ∈ s, a p * f p = b p * g p)
    (h' : ∀ p ∉ s, a p = b p) :
    (∏' p, a p) * ∏ p ∈ s, f p = B * ∏ p ∈ s, g p := by
  have he (p) : a p * (if p ∈ s then f p else 1) = b p * (if p ∈ s then g p else 1) := by
    by_cases hp : p ∈ s
    · rw [ite_eq_left hp,ite_eq_left hp,h p hp]
    · rw [h' p hp,ite_eq_right hp,ite_eq_right hp]
  have H := ha.hasProd.mul (finite_prod s f)
  simp_rw [he] at H
  exact H.unique (hb.mul (finite_prod s g))

end BeyondBox.TwistFrames
