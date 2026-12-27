module

public import BeyondBox.SquareTail.Tree
public import Mathlib.Tactic.FieldSimp

/-!
# Selecting two levels of nearly constant branching by number of leaves
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareTail

variable {α β : Type*} [DecidableEq β]

theorem densest (S : Finset α) (hS : S.Nonempty) (f : α → β) :
    ∃ y ∈ S.image f, (S.card : ℝ) ≤ (S.image f).card * ((S.filter (fun x => f x = y)).card : ℝ) := by
  obtain ⟨y,hy,hm⟩ := exists_max_image (S.image f)
    (fun y => (S.filter (fun x => f x = y)).card) (hS.image f)
  exact ⟨y,hy,count_by_images S f fun z hz => Nat.cast_le.mpr (hm z hz)⟩

def rank (T v : ℝ) := if h : ∃ i : ℕ, v ≤ T^i then Nat.find h else 0

theorem rank_spec {T v : ℝ} {N : ℕ} (hT : 1 ≤ T) (hv : 1 ≤ v) (hu : v ≤ T^N) :
    rank T v ≤ N ∧ v ≤ T^(rank T v) ∧ T^(rank T v) ≤ v * T := by
  have he : ∃ i : ℕ, v ≤ T^i := ⟨N,hu⟩
  rw [rank, dite_eq_left he]
  refine ⟨Nat.find_min' he hu, Nat.find_spec he, ?_⟩
  cases h : Nat.find he with
  | zero => rw [pow_zero]; exact one_le_mul_of_one_le_of_one_le hv hT
  | succ i =>
    have hlt : i < Nat.find he := by omega
    have hle := le_of_not_ge (Nat.find_min he hlt)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right hle (by linarith)

theorem cluster {S : Finset α} {T B : ℝ} {N : ℕ} (hS : S.Nonempty)
    (hT : (N : ℝ) + 1 ≤ T) (hB : B ≤ T^N)
    (f : α → ℝ) (hf : ∀ x ∈ S, 1 ≤ f x ∧ f x ≤ B) :
    ∃ A : Finset α, ∃ m : ℝ, A ⊆ S ∧ A.Nonempty ∧ (S.card : ℝ) ≤ A.card * T ∧
      1 ≤ m ∧ m ≤ B ∧ (∀ x ∈ A, f x ≤ m ∧ m ≤ f x * T) ∧
      ∀ x ∈ A, ∀ y ∈ S, f y = f x → y ∈ A := by
  have ht : 1 ≤ T := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hs (x) (hx : x ∈ S) := rank_spec ht (hf x hx).1 ((hf x hx).2.trans hB)
  let b (x : α) := rank T (f x)
  obtain ⟨y,hy,hm⟩ := densest S hS b
  let A := S.filter (fun x => b x = y)
  have hn : A.Nonempty := by
    obtain ⟨x,hx,he⟩ := mem_image.mp hy
    exact ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
  have hu : S.image b ⊆ range (N+1) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.lt_succ_of_le (hs x hx).1)
  have hcard : ((S.image b).card : ℝ) ≤ T := by
    refine le_trans (Nat.cast_le.mpr (card_le_card hu)) ?_
    simpa using hT
  have bounds (x) (hx : x ∈ A) : f x ≤ min B (T^y) ∧ min B (T^y) ≤ f x * T := by
    obtain ⟨hx',he⟩ := mem_filter.mp hx
    rw [← he]
    exact ⟨le_min (hf x hx').2 (hs x hx').2.1,
      (min_le_right _ _).trans (hs x hx').2.2⟩
  obtain ⟨x,hx⟩ := hn
  refine ⟨A,_,filter_subset _ _,⟨x,hx⟩,?_,(hf x (mem_filter.mp hx).1).1.trans
    (bounds x hx).1, min_le_left _ _, bounds, ?_⟩
  · rw [mul_comm]
    exact hm.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
  · intro z hz t ht he
    exact mem_filter.mpr ⟨ht, (congrArg (rank T) he).trans (mem_filter.mp hz).2⟩

structure Regular (A : Finset Site) (T X Y a b c : ℝ) : Prop extends Caps A a b c where
  posA : 1 ≤ a
  posB : 1 ≤ b
  posC : 1 ≤ c
  capA : a ≤ X
  capB : b ≤ X
  capC : c ≤ Y
  above : (A.card : ℝ) ≤ a * b * c
  below : a * b * c ≤ A.card * T^2

theorem regularize {S : Finset Site} {T X Y : ℝ} {N : ℕ}
    (hs : S.Nonempty) (ht : (N : ℝ) + 1 ≤ T) (hX : X ≤ Y) (hY : Y ≤ T^N)
    (h : Caps S X X Y) :
    ∃ A : Finset Site, ∃ a b c : ℝ, A ⊆ S ∧ A.Nonempty ∧
      (S.card : ℝ) ≤ A.card * T^2 ∧ Regular A T X Y a b c := by
  have hT : 0 < T := by linarith [Nat.cast_nonneg (α := ℝ) N]
  let t (x : Site) : ℝ := (tips S x.1 x.2.1).card
  have ht' : ∀ x ∈ S, 1 ≤ t x ∧ t x ≤ Y := by
    rintro ⟨d,u,v⟩ hx
    have hv := mem_tips.mpr hx
    have hu := mem_mids.mpr ⟨v,hx⟩
    have hd := mem_roots.mpr ⟨u,v,hx⟩
    refine ⟨?_, h.third d hd u hu⟩
    unfold t
    exact_mod_cast (show 1 ≤ (tips S d u).card from card_pos.mpr ⟨v,hv⟩)
  obtain ⟨B,c,hBS,hB,hsB,hc,hcY,hc',hc''⟩ := cluster hs ht hY t ht'
  let m (x : Site) : ℝ := (mids B x.1).card
  have hm : ∀ x ∈ B, 1 ≤ m x ∧ m x ≤ X := by
    rintro ⟨d,u,v⟩ hx
    have hu := mem_mids.mpr ⟨v,hx⟩
    have hd := mem_roots.mpr ⟨u,v,hx⟩
    refine ⟨?_, (h.mono hBS).second d hd⟩
    unfold m
    exact_mod_cast (show 1 ≤ (mids B d).card from card_pos.mpr ⟨u,hu⟩)
  obtain ⟨A,b,hAB,hA,hBA,hb,hbX,hb',hb''⟩ := cluster hB ht (hX.trans hY) m hm
  have hu (d) (hd : d ∈ roots A) :
      ((mids A d).card : ℝ) ≤ b ∧ b / T ≤ ((mids A d).card : ℝ) := by
    obtain ⟨u,v,hx⟩ := mem_roots.mp hd
    have he : mids A d = mids B d := by
      refine Subset.antisymm (mids_mono hAB) ?_
      intro u' hu'
      obtain ⟨v',hv'⟩ := mem_mids.mp hu'
      exact mem_mids.mpr ⟨v',hb'' _ hx _ hv' rfl⟩
    rw [he]
    exact ⟨(hb' _ hx).1,(div_le_iff₀ hT).mpr (hb' _ hx).2⟩
  have hv (d u) (hu : u ∈ mids A d) :
      ((tips A d u).card : ℝ) ≤ c ∧ c / T ≤ ((tips A d u).card : ℝ) := by
    obtain ⟨v,hx⟩ := mem_mids.mp hu
    have he : tips A d u = tips S d u := by
      refine Subset.antisymm (tips_mono (hAB.trans hBS)) ?_
      intro v' hv'
      exact mem_tips.mpr (hb'' _ hx _ (hc'' _ (hAB hx) _ (mem_tips.mp hv') rfl) rfl)
    rw [he]
    exact ⟨(hc' _ (hAB hx)).1,(div_le_iff₀ hT).mpr (hc' _ (hAB hx)).2⟩
  have hcap : Caps A (roots A).card b c :=
    ⟨le_rfl,fun d hd => (hu d hd).1,fun d _ u h => (hv d u h).1⟩
  have hbounds := card_sandwich hcap le_rfl (fun d hd => (hu d hd).2)
    (fun d _ u h => (hv d u h).2) (div_nonneg (by linarith) hT.le) (div_nonneg (by linarith) hT.le) (by linarith) (by linarith)
  have ha : 1 ≤ (roots A).card := card_pos.mpr (hA.image _)
  refine ⟨A,_,_,_,hAB.trans hBS,hA,?_,hcap,by exact_mod_cast ha,hb,hc,
    (h.mono (hAB.trans hBS)).first,hbX,hcY,hbounds.2,?_⟩
  · rw [sq,← mul_assoc]
    exact hsB.trans (mul_le_mul_of_nonneg_right hBA hT.le)
  · have hh := hbounds.1
    field_simp at hh
    linarith

end BeyondBox.SquareTail
