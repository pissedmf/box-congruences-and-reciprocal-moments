module

public import BeyondBox.QuotientLift.Assembly
public import BeyondBox.QuotientLift.Scales

/-!
# Counting full lifts with a fixed quotient
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

variable {G J I Γ U : Type*} [Group G] [Group J] [Group Γ]
variable {D : Coordinates G J I} {q : Γ →* J}

open Filter Real Finset

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Fintype U] [Nonempty U]
variable {C : D.Chart q U} {L : Arithmetic D.π q} {A : U → Type*}

namespace Families

variable (F : Families C L A)

omit [Nonempty U] in
/-- Product estimate with the real exponent, allowing repeated rational
primes across different orbit norm values. -/
theorem scale_bound [Finite I] (hq : Surjective q) (hc : OpenKernel q)
    {B d : ℝ} (hB : 1 < B) (hd : 0 < d) (a : U → ℕ) (x : ∀ u, A u)
    (hx : ∀ u, (F.norm u (x u) : ℝ) ≤ d * (B ^ (a u)) ^ 9) :
    (L.disc (F.roots x).lift.ker : ℝ) ≤
      L.exceptional * (d ^ Fintype.card U) ^ ((Nat.card G : ℝ) / 2) *
      (B ^ (∑ u, a u)) ^ (9 * (Nat.card G : ℝ) / 2) := by
  let n := ∏ u, F.norm u (x u)
  let m := Nat.card G
  have hn : 1 ≤ (n : ℝ) := by
    have hn' : 0 < n := prod_pos (fun u _ ↦ F.positive u _)
    exact_mod_cast (Nat.succ_le_of_lt hn')
  have hm : ((m/2 : ℕ) : ℝ) ≤ (m : ℝ)/2 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self m 2
  have hb : 0 < B := lt_trans zero_lt_one hB
  have hn' : (n : ℝ) ≤ d ^ Fintype.card U * (B ^ (∑ u, a u)) ^ 9 := by
    unfold n
    rw [Nat.cast_prod]
    apply (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun u _ ↦ hx u)).trans_eq
    rw [prod_mul_distrib, prod_const, card_univ, prod_pow, prod_pow_eq_pow_sum]
  calc
    _ ≤ (L.exceptional : ℝ) * (n : ℝ) ^ (m / 2) := by exact_mod_cast F.disc_le hq hc x
    _ = (L.exceptional : ℝ) * (n : ℝ) ^ ((m / 2 : ℕ) : ℝ) := by rw [rpow_natCast]
    _ ≤ (L.exceptional : ℝ) * (n : ℝ) ^ ((m : ℝ)/2) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn hm) (Nat.cast_nonneg _)
    _ ≤ (L.exceptional : ℝ) * (d ^ Fintype.card U * (B ^ (∑ u, a u)) ^ 9) ^ ((m : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) hn' (by positivity))
        (Nat.cast_nonneg _)
    _ = _ := by
      rw [mul_rpow (by positivity) (by positivity), ← mul_assoc,
        ← rpow_natCast_mul (x := B ^ (∑ u, a u)) (by positivity)]
      push_cast
      rw [mul_div_assoc]

/-- The field-counting functional dominates any finite sample of distinct
kernels satisfying the fixed quotient condition and discriminant cutoff. -/
def Counts {proj : G →* J} (L : Arithmetic proj q) (N : ℝ → ℝ) : Prop :=
  ∀ (X : ℝ) (s : Finset (Subgroup Γ)),
    (∀ K ∈ s, ∃ f : Γ →* G, Realization proj q f ∧ f.ker = K ∧ (L.disc K : ℝ) ≤ X) →
    (s.card : ℝ) ≤ N X

/-- The lower estimate with the logarithm supplied by independent scales.
The multiplicity factor is uniform across all tuples and scales. -/
theorem lower [Finite I] [Finite G] (hq : Surjective q) (hc : OpenKernel q)
    (supply : ∀ u, Abundance (F.norm u)) (N : ℝ → ℝ) (count : Counts L N) :
    ∃ c > (0 : ℝ), ∀ᶠ X : ℝ in atTop,
      c * X ^ (10 / (9 * (Nat.card G : ℝ))) * (log X) ^ (Fintype.card U - 1) ≤ N X := by
  obtain ⟨B,c,d,a₀,s,hB,hs,hd,hsize,hsep,hn⟩ := choose_scales _ supply
  let φ := fun x ↦ (F.roots x).lift
  obtain ⟨label, hlabel⟩ := marking φ fun x ↦ (F.realizes hq hc x).onto
  let _ : Finite (MulAut G) := Finite.of_injective (fun a : MulAut G ↦ (a : G → G))
    DFunLike.coe_injective
  let _ := Fintype.ofFinite (MulAut G)
  let M := (Fintype.card (MulAut G) : ℝ)
  have hM : 0 < M := by unfold M; exact_mod_cast (Fintype.card_pos (α := MulAut G))
  let E := (L.exceptional : ℝ) * (d ^ Fintype.card U) ^ ((Nat.card G : ℝ)/2)
  have hE : 0 < E := by
    have := L.exceptional_pos
    unfold E
    positivity
  have hm : 0 < (Nat.card G : ℝ) := by exact_mod_cast (Nat.card_pos (α := G))
  have he : 10 / (9 * (Nat.card G : ℝ)) = 5 / (9 * (Nat.card G : ℝ) / 2) := by
    field_simp
    ring
  rw [he]
  refine FieldProducts.dyadic_lower s N (a₀ := a₀) hB hs hE hM (by norm_num)
    (by positivity) ?_ hsep ?_
  · intro u a h
    simpa using hsize u a h
  intro X t ht
  let f := fun x ↦ (φ x).ker
  let T := t.image f
  have hT : (T.card : ℝ) ≤ N X := by
    apply count
    intro K hK
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hK
    obtain ⟨a,ha,he⟩ := ht x hx
    exact ⟨_, F.realizes hq hc x, rfl, (F.scale_bound hq hc hB hd a x
      (fun u ↦ hn _ _ (ha u).1 _ (ha u).2)).trans he⟩
  exact (FieldProducts.count_by_labels t T f label (fun _ hx ↦ mem_image_of_mem _ hx)
    (fun x _ y _ hk he ↦ F.distinct (hlabel x y hk he))).trans (mul_le_mul_of_nonneg_left hT hM.le)

end Families
end BeyondBox.QuotientLift
