module

public import BeyondBox.SpecializationFields.Asymptotic

/-!
# The field count without a multiplicity hypothesis
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.SpecializationFields

variable {Γ τ κ : Type*} [Group Γ] [Fintype Γ] [MulAction Γ τ]
    {f : τ → κ} {S T : Finset τ}

/-- In any retained set all but the first projections of the exceptional
pairs have at most one orbit per label. No invariance of T is needed. -/
theorem retained_upper (Γ : Type*) [Group Γ] [Fintype Γ] [MulAction Γ τ]
    (T : Finset τ) (f : τ → κ) :
    T.card ≤ (offPairs T T f f (sameOrbit Γ)).card + Fintype.card Γ * (T.image f).card := by
  let P := offPairs T T f f (sameOrbit Γ)
  let U := T \ P.image Prod.fst
  have hU : U ⊆ T := sdiff_subset
  have bound (k : κ) : (fibre U f k).card ≤ Fintype.card Γ := by
    rcases (fibre U f k).eq_empty_or_nonempty with he|⟨x,hx⟩
    · simp [he]
    obtain ⟨hx₁,hx₂⟩ := mem_fibre.mp hx
    have hsub : fibre U f k ⊆ univ.image (fun γ : Γ => γ • x) := by
      intro y hy
      obtain ⟨hy₁,hy₂⟩ := mem_fibre.mp hy
      by_contra hn
      apply (mem_sdiff.mp hx₁).2
      have hn' : ¬sameOrbit Γ x y := fun ⟨g,hg⟩ => hn (mem_image.mpr ⟨g,mem_univ _,hg⟩)
      exact mem_image.mpr ⟨(x,y),
        mem_offPairs.mpr ⟨hU hx₁,hU hy₁,hx₂.trans hy₂.symm,hn'⟩,rfl⟩
    exact (card_le_card hsub).trans (card_image_le.trans card_univ.le)
  have ht : T ⊆ P.image Prod.fst ∪ U := by
    intro t ht
    by_cases hp : t ∈ P.image Prod.fst
    · exact mem_union_left _ hp
    exact mem_union_right _ (mem_sdiff.mpr ⟨ht,hp⟩)
  apply (card_le_card ht).trans
  apply (card_union_le _ _).trans
  refine Nat.add_le_add card_image_le ?_
  rw [← fibre_sum U f]
  have hi : U.image f ⊆ T.image f := image_mono f hU
  exact (sum_le_card_nsmul _ _ _ (fun k _ => bound k)).trans
    (by rw [smul_eq_mul,mul_comm]; exact Nat.mul_le_mul_left _ (card_le_card hi))

/-- Missing orbit mass can only arise from the finitely many fixed points. -/
theorem Symmetry.lower_count (symm : Symmetry Γ f) (hs : Complete S f) :
    Fintype.card Γ * (S.image f).card ≤
      S.card + Fintype.card Γ * (Fintype.card Γ * 2) := by
  let E := (S.filter fun x => ¬freeAt Γ x).image f
  let G := S.image f \ E
  have hE : E ⊆ S.image f := image_mono f (filter_subset _ _)
  have hG : G ⊆ S.image f := sdiff_subset
  have low (k : κ) (hk : k ∈ G) : Fintype.card Γ ≤ (fibre S f k).card := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    have hf : freeAt Γ x := by
      by_contra hh
      exact hn (mem_image_of_mem _ (mem_filter.mpr ⟨hx,hh⟩))
    have sub : univ.image (fun γ : Γ => γ • x) ⊆ fibre S f (f x) := by
      intro y hy
      obtain ⟨γ,_,rfl⟩ := mem_image.mp hy
      have he := symm.invariant γ x
      exact mem_fibre.mpr ⟨hs _ (by rw [he]; exact mem_image_of_mem _ hx),he⟩
    have hc := card_le_card sub
    rwa [card_image_of_injective _ hf, card_univ] at hc
  have hg : Fintype.card Γ * G.card ≤ S.card := by
    calc
      _ = ∑ _ ∈ G, Fintype.card Γ := by rw [sum_const, smul_eq_mul,mul_comm]
      _ ≤ ∑ k ∈ G, (fibre S f k).card := sum_le_sum low
      _ ≤ ∑ k ∈ S.image f, (fibre S f k).card :=
        sum_le_sum_of_subset_of_nonneg hG fun _ _ _ => Nat.zero_le _
      _ = _ := fibre_sum _ _
  rw [← card_sdiff_add_card_eq_card hE, mul_add]
  exact Nat.add_le_add hg (Nat.mul_le_mul_left _ (card_image_le.trans (symm.nonfree_le S)))

theorem Symmetry.count_gap (symm : Symmetry Γ f) (hs : Complete S f) (ht : T ⊆ S) :
    |(S.card : ℝ) - Fintype.card Γ * ((S.image f).card : ℝ)| ≤
      ((S \ T).card : ℝ) + (offPairs T T f f (sameOrbit Γ)).card +
      (Fintype.card Γ : ℝ) * (Fintype.card Γ * (2 : ℝ)) := by
  have lo := symm.lower_count hs
  have hi := (retained_upper Γ T f).trans (Nat.add_le_add le_rfl
    (Nat.mul_le_mul_left _ (card_le_card (image_mono (f := f) ht))))
  have he := card_sdiff_add_card_eq_card ht
  have hlo := (Nat.cast_le (α := ℝ)).mpr lo
  have hhi := (Nat.cast_le (α := ℝ)).mpr hi
  have he' := congrArg (fun n : ℕ => (n : ℝ)) he
  push_cast at hlo hhi he'
  apply abs_le.mpr
  constructor
  · linarith only [hlo, Nat.cast_nonneg (α := ℝ) (S \ T).card,
      Nat.cast_nonneg (α := ℝ) (offPairs T T f f (sameOrbit Γ)).card]
  · have hp : 0 ≤ (Fintype.card Γ : ℝ) * (Fintype.card Γ * (2 : ℝ)) := by positivity
    linarith only [hp,hhi,he']

/-- The main term needs only retained coincidences and a bound for the
discarded parameters. The extra Cartesian Vojta argument is unnecessary. -/
theorem field_count_direct (symm : Symmetry Γ f)
    {X Y : ℝ → Finset τ} {V I a e : ℝ} (he : 0 ≤ e)
    (hs : ∀ᶠ T in atTop, Complete (X T) f ∧ Y T ⊆ X T)
    (hc : Expansion (fun T => (X T).card) (V / 2 * I) a e)
    (hd : Upper (fun T => (X T \ Y T).card) e)
    (hp : Upper (fun T => (offPairs (Y T) (Y T) f f (sameOrbit Γ)).card) e) :
    Expansion (fun T => ((X T).image f).card)
      (V / (2 * (Fintype.card Γ : ℝ)) * I) a e := by
  let k := (Fintype.card Γ : ℝ)
  have hk : 0 < k := Nat.cast_pos.mpr Fintype.card_pos
  rw [show V / (2 * k) * I = k⁻¹ * (V/2 * I) by field_simp]
  apply hc.approx
  apply (((hd.add hp).add (Upper.const (show 0 ≤ k * (k * 2) by positivity) he)).mul
    (inv_nonneg.mpr hk.le)).mono
  filter_upwards [hs] with t h
  have hu := symm.count_gap h.1 h.2
  rw [abs_sub_comm] at hu
  have hm := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hk.le)
  rw [← abs_of_pos (inv_pos.mpr hk), ← abs_mul] at hm
  rw [show k⁻¹ * (k * (((X t).image f).card : ℝ) - (X t).card) =
    ((X t).image f).card - k⁻¹ * (X t).card by
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]] at hm
  simpa only [abs_of_pos (inv_pos.mpr hk)] using hm

end BeyondBox.SpecializationFields
