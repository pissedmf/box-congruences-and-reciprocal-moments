module

public import BeyondBox.TwistParameters.Law
public import Mathlib.Data.Finset.Preimage

/-!
# Changing parameter labels and ignoring fixed exceptional sets
-/

@[expose] public section

noncomputable section

open Finset Real Filter Asymptotics
open scoped Classical

namespace BeyondBox.TwistParameters

namespace Relabel

variable {V A : Type*} {height : V → ℝ} {H : A → ℝ} {p : V → ℕ}
  {f : V → A} {B : Finset A}

/-- Values outside the image can matter only on the fixed exceptional set. -/
def part (f : V → A) (p : V → ℕ) (B : Finset A) (x : A) :=
  if h : x ∈ Set.range f then p h.choose else if x ∈ B then 1 else 0

lemma part_image (hf : Function.Injective f) (p : V → ℕ) (B : Finset A) (v : V) :
    part f p B (f v) = p v := by
  have h : f v ∈ Set.range f := ⟨v, rfl⟩
  rw [part, dite_eq_left h, hf h.choose_spec]

lemma square (hf : Function.Injective f) (hh : ∀ v, H (f v) = height v)
    (B : Finset A) (hs : SquareBound height p) :
    SquareBound H (part f p B) := by
  intro ε he
  obtain ⟨C, hC, h⟩ := hs ε he
  refine ⟨C+B.card, by positivity, fun P Y hp hy S hu => ?_⟩
  let U := S.preimage f hf.injOn
  have hU := h P Y hp hy U (by
    intro v hv
    simpa only [hh, part_image hf] using hu _ (mem_preimage.mp hv))
  have hc : S ⊆ U.image f ∪ B := by
    intro x hx
    by_cases hb : x ∈ B
    · exact mem_union_right _ hb
    have hr : x ∈ Set.range f := by
      by_contra ha
      have h' := (hu _ hx).2
      rw [part, dite_eq_right ha, ite_eq_right hb, Nat.cast_zero] at h'
      linarith
    obtain ⟨v, rfl⟩ := hr
    exact mem_union_left _ (mem_image.mpr ⟨v, mem_preimage.mpr hx, rfl⟩)
  have hb : (S.card : ℝ) ≤ U.card + (B.card : ℝ) := by
    have hle := (card_le_card hc).trans (card_union_le _ _)
    rw [card_image_of_injective _ hf] at hle
    exact_mod_cast hle
  have hp' := zero_lt_one.trans_le hp
  have hy' := zero_lt_one.trans_le hy
  rw [add_mul, add_mul]
  exact hb.trans (add_le_add hU ((le_mul_of_one_le_right
    (Nat.cast_nonneg _) (Real.one_le_rpow hp he.le)).trans
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))))

def test (f : V → A) (box : Finset V) (g : ℕ → V → Prop) (s : ℕ) (x : A) :=
  ∃ v ∈ box, f v = x ∧ g s v

lemma test_image (hf : Function.Injective f) {box : Finset V}
    (g : ℕ → V → Prop) (s : ℕ) {v : V} (hv : v ∈ box) :
    test f box g s (f v) ↔ g s v := by
  refine ⟨?_, fun h => ⟨v, hv, rfl, h⟩⟩
  rintro ⟨u, _, he, hu⟩
  exact hf he ▸ hu

lemma block_eq (hf : Function.Injective f) (p : V → ℕ) (B : Finset A) (box : Finset V)
    (g : ℕ → V → Prop) (e : ℕ × ℕ) :
    block (box.image f ∪ B) (part f p B) (test f box g) e = block box p g e := by
  unfold block
  rw [← sum_subset (show box.image f ⊆ box.image f ∪ B from subset_union_left) (by
    intro x _ hx
    have h : ¬test f box g e.1 x := by
      rintro ⟨v, hv, he, _⟩
      exact hx (mem_image.mpr ⟨v, hv, he⟩)
    simp [bit, h]), sum_image hf.injOn]
  refine sum_congr rfl fun v hv => ?_
  simp only [part_image hf, bit, test_image hf g _ hv]

variable {accepted : ℝ → Finset V} {out : ℝ → Finset A} {β : ℝ}
  (D : ParameterData accepted height β)

lemma small (B : Finset A) (H : A → ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ X : ℝ in atTop, ∀ x ∈ B, H x ≤ X ^ r :=
  (eventually_all_finset B).mpr fun _ _ =>
    (tendsto_rpow_atTop hr).eventually (eventually_ge_atTop _)

include D in
lemma high (hh : ∀ v, H (f v) = height v) (B : Finset A)
    (he : ∀ᶠ X in atTop, ∀ x, x ∉ B → (x ∈ out X ↔ x ∈ (accepted X).image f))
    (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ η : ℝ, 0 < η ∧
      (fun X : ℝ => (((out X).filter fun x => X ^ (β/2 + ξ) < H x).card : ℝ))
        =O[atTop] (fun X => X ^ (β - η)) := by
  obtain ⟨η,hη,h⟩ := D.high ξ hξ
  obtain ⟨K,hk⟩ := h.bound
  have hb := D.exponent
  refine ⟨η, hη, IsBigO.of_bound K ?_⟩
  filter_upwards [he, small B H (show 0 < β/2+ξ by positivity), hk] with X hX hs hK
  have hu : (out X).filter (fun x => X ^ (β/2 + ξ) < H x) ⊆
      ((accepted X).filter fun v => X ^ (β/2 + ξ) < height v).image f := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ((hX x (fun h => hx'.not_ge (hs x h))).mp hx)
    exact mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, hh v ▸ hx'⟩, rfl⟩
  simp only [Real.norm_eq_abs, Nat.abs_cast] at hK ⊢
  exact (Nat.cast_le.mpr ((card_le_card hu).trans card_image_le)).trans hK

/-- Extra vectors may fall outside the image. Their parts are set to one
and the bracket tests always fail on them. They affect only a fixed error. -/
def transport (hp : ∀ v, 0 < D.part v) (hf : Function.Injective f)
    (hh : ∀ v, H (f v) = height v) (B : Finset A)
    (he : ∀ᶠ X in atTop, ∀ x, x ∉ B → (x ∈ out X ↔ x ∈ (accepted X).image f)) :
    ParameterData out H β where
  bad := D.bad.image f ∪ B
  part := part f D.part B
  strata := D.strata
  A := D.A
  θ := D.θ
  κ := D.κ
  C := D.C
  margin := D.margin
  exponent := D.exponent
  growth := D.growth
  regularity := D.regularity
  complexity := D.complexity
  cost := D.cost
  margin_pos := D.margin_pos
  squares := square hf hh B D.squares
  high := high D hh B he
  windows := by
    intro δ hd hu
    have hb := D.exponent
    filter_upwards [he, small B H (show 0 < β/2+δ/4 by positivity),
      small B (fun x => (part f D.part B x : ℝ)) D.growth, D.windows δ hd hu]
      with X hX hs ha hw
    obtain ⟨W⟩ := hw
    refine ⟨{
      box := W.box.image f ∪ B
      pass := fun b => test f W.box (W.pass b)
      volume := W.volume
      size := ?_
      positive := ?_
      growth := ?_
      cover := ?_
      inner := ?_
      outer := ?_
      approx := W.approx
      regions := ?_
    }⟩
    · intro x hx
      rcases mem_union.mp hx with hi | hi
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
        rw [hh]
        exact W.size v hv
      exact hs x hi
    · intro x hx
      by_cases hr : x ∈ Set.range f
      · obtain ⟨v, rfl⟩ := hr
        rw [part_image hf]
        exact hp v
      have h : x ∈ B := (mem_union.mp hx).resolve_left fun hi =>
        hr (by obtain ⟨v, _, he⟩ := mem_image.mp hi; exact ⟨v, he⟩)
      simp [part, hr, h]
    · intro x hx
      rcases mem_union.mp hx with hi | hi
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
        rw [part_image hf]
        exact W.growth v hv
      exact ha x hi
    · intro x hx hx'
      by_cases h : x ∈ B
      · exact mem_union_right _ h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ((hX _ h).mp hx)
      exact mem_union_left _ (mem_image.mpr ⟨v, W.cover v hv (hh v ▸ hx'), rfl⟩)
    · rintro _ _ hx ⟨v, hv, rfl, hg⟩
      have hu : v ∉ D.bad := fun h => hx (mem_union_left _ (mem_image_of_mem _ h))
      rw [part_image hf] at hg
      exact (hX _ (fun h => hx (mem_union_right _ h))).mpr
        (mem_image_of_mem _ (W.inner v hv hu hg))
    · intro x hw hx ho
      have h : x ∉ B := fun he => hx (mem_union_right _ he)
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ((mem_union.mp hw).resolve_right h)
      have hu : v ∉ D.bad := fun hb => hx (mem_union_left _ (mem_image_of_mem _ hb))
      have ht : v ∈ accepted X := by
        obtain ⟨u,hu,he⟩ := mem_image.mp ((hX _ h).mp ho)
        exact hf he ▸ hu
      rw [part_image hf, test_image hf _ _ hv]
      exact W.outer v hv hu ht
    · intro b e he
      rw [block_eq hf]
      exact W.regions b e he

end Relabel


end BeyondBox.TwistParameters
