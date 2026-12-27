module

public import BeyondBox.Grid.Fibres

/-!
# Branches of a finite tree of integer triples
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareTail

/-- The coordinates are taken in the order D,U,V. -/
abbrev Site := ℤ × ℤ × ℤ

def roots (S : Finset Site) : Finset ℤ := S.image Prod.fst

def mids (S : Finset Site) (d : ℤ) : Finset ℤ :=
  (S.filter (fun x => x.1 = d)).image (fun x => x.2.1)

def tips (S : Finset Site) (d u : ℤ) : Finset ℤ :=
  (S.filter (fun x => x.1 = d ∧ x.2.1 = u)).image (fun x => x.2.2)

variable {S T : Finset Site} {d u v : ℤ}

@[simp] theorem mem_roots : d ∈ roots S ↔ ∃ u v, (d,u,v) ∈ S := by
  simp [roots]

@[simp] theorem mem_mids : u ∈ mids S d ↔ ∃ v, (d,u,v) ∈ S := by
  simp [mids]

@[simp] theorem mem_tips : v ∈ tips S d u ↔ (d,u,v) ∈ S := by
  simp [tips]

theorem roots_mono (h : T ⊆ S) : roots T ⊆ roots S := image_mono _ h

theorem mids_mono (h : T ⊆ S) : mids T d ⊆ mids S d :=
  image_mono _ (filter_subset_filter _ h)

theorem tips_mono (h : T ⊆ S) : tips T d u ⊆ tips S d u :=
  image_mono _ (filter_subset_filter _ h)

theorem leaves (S : Finset Site) :
    (S.card : ℝ) = ∑ d ∈ roots S, ∑ u ∈ mids S d, ((tips S d u).card : ℝ) := by
  rw [card_eq_sum_card_image Prod.fst S, Nat.cast_sum]
  refine sum_congr rfl ?_
  intro d _
  rw [card_eq_sum_card_image (fun x : Site => x.2.1) (S.filter (fun x => x.1 = d)), Nat.cast_sum]
  refine sum_congr rfl ?_
  intro u _
  rw [filter_filter]
  unfold tips
  congr 1
  exact (card_image_iff.mpr (by
    rintro ⟨a,b,c⟩ hx ⟨e,f,g⟩ hy he
    obtain ⟨ha,hb⟩ := (mem_filter.mp hx).2
    obtain ⟨he',hf⟩ := (mem_filter.mp hy).2
    exact Prod.ext (ha.trans he'.symm) (Prod.ext (hb.trans hf.symm) he))).symm

/-- Every interior vertex has at most the stated number of children. -/
structure Caps (S : Finset Site) (a b c : ℝ) : Prop where
  first : ((roots S).card : ℝ) ≤ a
  second : ∀ d ∈ roots S, ((mids S d).card : ℝ) ≤ b
  third : ∀ d ∈ roots S, ∀ u ∈ mids S d, ((tips S d u).card : ℝ) ≤ c

theorem Caps.mono {a b c : ℝ} (h : Caps S a b c) (hT : T ⊆ S) : Caps T a b c := by
  constructor
  · exact (Nat.cast_le.mpr (card_le_card (roots_mono hT))).trans h.first
  · exact fun d hd => (Nat.cast_le.mpr (card_le_card (mids_mono hT))).trans
      (h.second d (roots_mono hT hd))
  · exact fun d hd u hu => (Nat.cast_le.mpr (card_le_card (tips_mono hT))).trans
      (h.third d (roots_mono hT hd) u (mids_mono hT hu))

theorem card_sandwich {a b c A B C : ℝ} (h : Caps S A B C)
    (ha : a ≤ ((roots S).card : ℝ))
    (hb : ∀ d ∈ roots S, b ≤ ((mids S d).card : ℝ))
    (hc : ∀ d ∈ roots S, ∀ u ∈ mids S d, c ≤ ((tips S d u).card : ℝ))
    (hb₀ : 0 ≤ b) (hc₀ : 0 ≤ c) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    a * b * c ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ A * B * C := by
  rw [leaves, mul_assoc, mul_assoc A]
  constructor
  · refine (mul_le_mul_of_nonneg_right ha (mul_nonneg hb₀ hc₀)).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun d hd => (mul_le_mul_of_nonneg_right (hb d hd) hc₀).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (hc d hd)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h.first (mul_nonneg hB hC))
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun d hd => le_trans ?_ (mul_le_mul_of_nonneg_right (h.second d hd) hC)
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (h.third d hd)


def midTree (S : Finset Site) (n : ℕ) (d : ℤ) :=
  (mids S d).filter (fun u => n < (tips S d u).card)

def rootTree (S : Finset Site) (n : ℕ) :=
  (roots S).filter (fun d => n < (midTree S n d).card)

theorem split_bound {α : Type*} (F : Finset α) (f : α → ℝ) (P : α → Prop) [DecidablePred P]
    {w a b : ℝ} {n : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : (F.card : ℝ) ≤ w) (hn : (F.filter P).card ≤ n)
    (hf : ∀ x ∈ F, f x ≤ a) (hg : ∀ x ∈ F, ¬P x → f x ≤ b) :
    ∑ x ∈ F, f x ≤ n * a + w * b := by
  rw [← sum_filter_add_sum_filter_not F P f]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) ha)
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => hf x (mem_filter.mp hx).1
  · have hb' : ((F.filter fun x => ¬ P x).card : ℝ) ≤ w :=
      (Nat.cast_le.mpr (card_filter_le _ _)).trans hw
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb' hb)
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => hg x (mem_filter.mp hx).1 (mem_filter.mp hx).2

/-- A large residue cell contains a tree with at least n+1 children
at every level. This also controls arbitrary powers of the cell. -/
theorem many_branches {S : Finset Site} {n : ℕ} {w : ℝ}
    (h : Caps S w w w) (hS : 3 * n * w ^ 2 < (S.card : ℝ)) :
    n < (rootTree S n).card := by
  have hw : 0 ≤ w := (Nat.cast_nonneg _).trans h.first
  by_contra! hn
  apply hS.not_ge
  rw [leaves]
  refine le_trans (split_bound (roots S) _ (fun d => n < (midTree S n d).card)
    (mul_nonneg hw hw) (show 0 ≤ n * w + w * n by positivity) h.first hn ?_ ?_) ?_
  · intro d hd
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.second d hd) hw)
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (h.third d hd)
  · intro d hd hnd
    refine split_bound (mids S d) _ (fun u => n < (tips S d u).card)
      hw (Nat.cast_nonneg n) (h.second d hd) (le_of_not_gt hnd) (h.third d hd) ?_
    exact fun _ _ hu => Nat.cast_le.mpr (le_of_not_gt hu)
  · exact le_of_eq (by ring)


open MvPolynomial

abbrev RingAt (n : ℕ) := MvPolynomial (Fin n) ℤ

def adjoinCoord {n : ℕ} (y : ℤ) (x : Fin n → ℤ) : Fin (n+1) → ℤ :=
  Fin.cons y x

/-- Coordinates are written V,U,D to peel off a last-level variable first. -/
def coordinates : (s : ℕ) → (Fin s → Site) → Fin (3*s) → ℤ
  | 0, _ => Fin.elim0
  | s+1, x => adjoinCoord (x 0).2.2 (adjoinCoord (x 0).2.1
      (adjoinCoord (x 0).1 (coordinates s (Fin.tail x))))

/-- Preserve the leading coefficient while eliminating a coordinate. -/
theorem avoid_one {n d : ℕ} {f : RingAt (n+1)}
    (hf : f ≠ 0) (hd : f.totalDegree ≤ d) :
    ∃ g : RingAt n, g ≠ 0 ∧ g.totalDegree ≤ d ∧
      ∀ x : Fin n → ℤ, eval x g ≠ 0 → ∀ A : Finset ℤ, d < A.card →
        ∃ y ∈ A, eval (adjoinCoord y x) f ≠ 0 := by
  let P := finSuccEquiv ℤ n f
  have hP : P ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hf
  have hg : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hdeg := (totalDegree_coeff_finSuccEquiv_add_le f P.natDegree hg).trans hd
  refine ⟨_, hg, (Nat.le_add_right _ _).trans hdeg, ?_⟩
  intro x hx A hA
  by_contra! hall
  have hz : P.map (eval x) = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun i : A => i.val) Subtype.val_injective (fun i => ?_) ?_
    · rw [← eval_eq_eval_mv_eval']
      exact hall i.val i.property
    · rw [Fintype.card_coe]
      exact (Polynomial.natDegree_map_le.trans ((Nat.le_add_left _ _).trans hdeg)).trans_lt hA
  rw [← Polynomial.coeff_map, hz, Polynomial.coeff_zero] at hx
  exact hx rfl

theorem escape {S : Finset Site} {s d : ℕ} (hS : d < (rootTree S d).card)
    {f : RingAt (3*s)} (hf : f ≠ 0) (hd : f.totalDegree ≤ d) :
    ∃ x : Fin s → Site, (∀ i, x i ∈ S) ∧ eval (coordinates s x) f ≠ 0 := by
  induction s with
  | zero =>
    let : IsEmpty (Fin (3*0)) := by simp
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    rw [f.eq_C_of_isEmpty] at hf ⊢
    rw [eval_C]
    exact C_ne_zero.mp hf
  | succ s ih =>
    obtain ⟨f₁,h₁,hd₁,hV⟩ := avoid_one (n := 3*s+2) hf hd
    obtain ⟨f₂,h₂,hd₂,hU⟩ := avoid_one h₁ hd₁
    obtain ⟨f₃,h₃,hd₃,hD⟩ := avoid_one h₂ hd₂
    obtain ⟨x,hx,hfx⟩ := ih h₃ hd₃
    obtain ⟨D,hD',hfD⟩ := hD _ hfx _ hS
    obtain ⟨U,hU',hfU⟩ := hU _ hfD _ (mem_filter.mp hD').2
    obtain ⟨V,hV',hfV⟩ := hV _ hfU _ (mem_filter.mp hU').2
    let y : Fin (s+1) → Site := Fin.cons (D,U,V) x
    refine ⟨y, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa [y] using mem_tips.mp hV'
      | succ i => simpa [y] using hx i
    · simpa [coordinates,y] using hfV

end BeyondBox.SquareTail
