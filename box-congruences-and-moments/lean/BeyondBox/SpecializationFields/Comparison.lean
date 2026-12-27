module

public import BeyondBox.SpecializationFields.Lines
public import BeyondBox.SpecializationFields.Pairs
public import BeyondBox.SpecializationFields.Branch
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Simultaneous field coincidences on the retained sets
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SpecializationFields

section

open SplitForm

variable {K : Type*} [Field K] [CharZero K] {r : ℕ} {τ υ : Type*}

def liftInt (K : Type*) [Field K] (x : Plane ℤ) : Plane K := (x.1,x.2)

def box (x : Plane ℤ) (P : ℝ) : Prop := (x.1.natAbs : ℝ) ≤ P ∧ (x.2.natAbs : ℝ) ≤ P

/-- One primitive representative of each base parameter. -/
structure PrimitiveChart (F : SplitForm K r) (H : τ → ℝ) (n : τ → ℕ) where
  vec : τ → Plane ℤ
  prim : ∀ t, Nat.Coprime (vec t).1.natAbs (vec t).2.natAbs
  height : ∀ t, box (vec t) (H t)
  independent : ∀ x y, x ≠ y → wedge (liftInt K (vec x)) (liftInt K (vec y)) ≠ 0
  nonzero : ∀ x, F.eval (liftInt K (vec x)) ≠ 0
  signed : ∀ x, F.eval (liftInt K (vec x)) = (n x : K) ∨
    F.eval (liftInt K (vec x)) = -(n x : K)

variable {F G : SplitForm K r} {H : τ → ℝ} {J : υ → ℝ} {n : τ → ℕ} {m : υ → ℕ}
    (A : PrimitiveChart F H n) (B : PrimitiveChart G J m)

def PrimitiveChart.pt (x : τ) : Plane K := liftInt K (A.vec x)

omit [CharZero K] in
theorem PrimitiveChart.injective : Function.Injective A.vec := by
  intro x y h
  by_contra hn
  exact A.independent x y hn (by rw [h, wedge_self])

def surfaceExponent (r : ℕ) : ℝ := 4/3 + 16 / (9 * (r : ℝ)) + 1/200

def solution (F G : SplitForm K r) (a b : ℤ) (P : ℝ) (z : Plane ℤ × Plane ℤ) : Prop :=
  Nat.Coprime z.1.1.natAbs z.1.2.natAbs ∧ Nat.Coprime z.2.1.natAbs z.2.2.natAbs ∧
  box z.1 P ∧ box z.2 P ∧
  (b : K) * F.eval (liftInt K z.1) = (a : K) * G.eval (liftInt K z.2) ∧
  ¬ F.OnLine G (liftInt K z.1) (liftInt K z.2)

/-- Heath-Brown, Theorem 10, restricted to the rational forms in this family
and epsilon 1/200. The primitive integral point bound is uniform in a and b. -/
def HeathBrown (F G : SplitForm K r) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℤ, a ≠ 0 → b ≠ 0 →
    F.SmoothComparison G (a : K) (b : K) → ∀ P : ℝ, 1 ≤ P →
    ∀ S : Finset (Plane ℤ × Plane ℤ), (∀ z ∈ S, solution F G a b P z) →
      (S.card : ℝ) ≤ C * P ^ surfaceExponent r

/-- A bucket uses the *absolute* branch values, so it lies on two surfaces. -/
def ratioPoint (a b : ℕ) (P : ℝ) (z : τ × υ) : Prop :=
  H z.1 ≤ P ∧ J z.2 ≤ P ∧ b * n z.1 = a * m z.2 ∧ ¬ F.OnLine G (A.pt z.1) (B.pt z.2)

private theorem signed_solution {a b : ℕ} {P : ℝ} {z : τ × υ}
    (h : ratioPoint A B a b P z) :
    solution F G a b P (A.vec z.1, B.vec z.2) ∨
      solution F G (-(a : ℤ)) b P (A.vec z.1, B.vec z.2) := by
  obtain ⟨hx,hy,he,hl⟩ := h
  have h₁ : box (A.vec z.1) P := ⟨(A.height _).1.trans hx,(A.height _).2.trans hx⟩
  have h₂ : box (B.vec z.2) P := ⟨(B.height _).1.trans hy,(B.height _).2.trans hy⟩
  have hp : (b : K) * (n z.1 : K) = (a : K) * (m z.2 : K) := by exact_mod_cast he
  simp only [solution, Int.cast_natCast, Int.cast_neg]
  rcases A.signed z.1 with h₃|h₃ <;> rcases B.signed z.2 with h₄|h₄
  · exact Or.inl ⟨A.prim _, B.prim _, h₁, h₂, by rw [h₃,h₄,hp],hl⟩
  · exact Or.inr ⟨A.prim _, B.prim _, h₁, h₂, by rw [h₃,h₄,neg_mul_neg,hp],hl⟩
  · exact Or.inr ⟨A.prim _, B.prim _, h₁, h₂, by rw [h₃,h₄,mul_neg,neg_mul,hp],hl⟩
  · exact Or.inl ⟨A.prim _, B.prim _, h₁, h₂, by rw [h₃,h₄,mul_neg,mul_neg,hp],hl⟩

theorem per_ratio (hr : 3 ≤ r) (hb : HeathBrown F G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℝ, 1 ≤ P → ∀ a b : ℕ, 0 < a → 0 < b →
      ∀ S : Finset (τ × υ), (∀ z ∈ S, ratioPoint A B a b P z) →
        (S.card : ℝ) ≤ C * P ^ surfaceExponent r := by
  obtain ⟨C,hC,hb⟩ := hb
  refine ⟨C+C,add_nonneg hC hC,?_⟩
  intro P hP a b ha hb' S hS
  let v (z : τ × υ) := (A.vec z.1, B.vec z.2)
  have hi : Function.Injective v := fun _ _ h => Prod.ext
    (A.injective (congrArg Prod.fst h)) (B.injective (congrArg Prod.snd h))
  let U := S.image v
  let part (k : ℤ) := U.filter (solution F G k b P)
  have hu : U ⊆ part a ∪ part (-(a : ℤ)) := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    rcases signed_solution A B (hS _ hz) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_image_of_mem _ hz,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_image_of_mem _ hz,h⟩)
  have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb₀ : (b : ℤ) ≠ 0 := by exact_mod_cast hb'.ne'
  have bound (k : ℤ) (hk : k ≠ 0) : ((part k).card : ℝ) ≤ C * P ^ surfaceExponent r :=
    hb k b hk hb₀ (F.smooth_comparison G hr (Int.cast_ne_zero.mpr hk)
      (Int.cast_ne_zero.mpr hb₀)) P hP (part k) fun _ hz => (mem_filter.mp hz).2
  rw [add_mul, ← card_image_of_injective S hi]
  exact le_trans (Nat.cast_le.mpr ((card_le_card hu).trans (card_union_le _ _)))
    (by rw [Nat.cast_add]; exact add_le_add (bound a ha') (bound _ (neg_ne_zero.mpr ha')))

end

section

open SplitForm

variable {K : Type*} [Field K] {r : ℕ} {τ υ κ : Type*}
    {F G : SplitForm K r} {H : τ → ℝ} {J : υ → ℝ} {n : τ → ℕ} {m : υ → ℕ}
    (A : PrimitiveChart F H n) (B : PrimitiveChart G J m)
    (f : τ → κ) (g : υ → κ) (R : τ → υ → Prop)

def graph (M : Transform K) (z : τ × υ) := wedge (M (A.pt z.1)) (B.pt z.2) = 0

/-- Three rational pairs certify descent by projective rigidity. -/
def threePairs (M : Transform K) : Prop :=
  ∃ S : Finset (τ × υ), 3 ≤ S.card ∧ ∀ z ∈ S, graph A B M z

theorem graph_injective (hr : 3 ≤ r) (M : Transform K) (S : Finset (τ × υ))
    (hs : ∀ z ∈ S, graph A B M z) : Set.InjOn Prod.fst (S : Set (τ × υ)) := by
  rintro ⟨x,y⟩ h₁ ⟨x',y'⟩ h₂ (he : x = x')
  subst x'
  have hM : M (A.pt x) ≠ 0 := by
    intro hz
    have hx : A.pt x = 0 := M.injective (hz.trans (map_zero M).symm)
    apply A.nonzero x
    apply (F.eval_zero_iff _).mpr
    exact ⟨⟨0, by omega⟩, by change wedge _ (A.pt x) = 0; rw [hx,wedge_zero]⟩
  refine Prod.ext (by rfl) ?_
  change y = y'
  by_contra h
  apply B.independent y y' h
  apply wedge_trans hM _ (hs _ h₂)
  rw [wedge_swap, show wedge (M (A.pt x)) (liftInt K (B.vec y)) = 0 from hs _ h₁, neg_zero]

/-- Geometric realization of the fibre isomorphism scheme. The fixed-cover
height estimate is applied only after degree-one components have been excluded.
All maps are on the common unbranched open. -/
structure IsomSchemes where
  Cover : Type
  isom : Transform K → Cover
  one : Cover → Prop
  lift : Cover → τ → Prop
  represents : ∀ M, F.Matches G M → threePairs A B M → ∀ x y,
    graph A B M (x,y) → f x = g y → lift (isom M) x
  extends_to_base : ∀ M, F.Matches G M → threePairs A B M → one (isom M) → ∀ x y,
    graph A B M (x,y) → R x y
  thin : ∀ c, ¬one c → ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℝ, 1 ≤ P →
    ∀ S : Finset τ, (∀ x ∈ S, H x ≤ P ∧ lift c x) → (S.card : ℝ) ≤ C * P

variable {A B f g R}

theorem IsomSchemes.graph_bound (E : IsomSchemes A B f g R) (hr : 3 ≤ r)
    (M : Transform K) (hm : F.Matches G M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℝ, 1 ≤ P →
      ∀ S : Finset (τ × υ), (∀ z ∈ S, graph A B M z ∧ H z.1 ≤ P ∧
        f z.1 = g z.2 ∧ ¬R z.1 z.2) → (S.card : ℝ) ≤ C * P := by
  by_cases ht : threePairs A B M
  · by_cases ho : E.one (E.isom M)
    · refine ⟨0,le_rfl,?_⟩
      intro P _ S hs
      have hz : S = ∅ := eq_empty_iff_forall_notMem.mpr fun z h =>
        (hs z h).2.2.2 (E.extends_to_base M hm ht ho z.1 z.2 (hs z h).1)
      simp [hz]
    obtain ⟨C,hC,h⟩ := E.thin _ ho
    refine ⟨C,hC,?_⟩
    intro P hP S hs
    rw [← card_image_of_injOn (graph_injective A B hr M S fun z hz => (hs z hz).1)]
    apply h P hP
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact ⟨(hs z hz).2.1,E.represents M hm ht z.1 z.2 (hs z hz).1 (hs z hz).2.2.1⟩
  refine ⟨2,by norm_num,?_⟩
  intro P hP S hs
  have h : S.card ≤ 2 := by
    by_contra! hn
    exact ht ⟨S,hn,fun z hz => (hs z hz).1⟩
  have h' : (S.card : ℝ) ≤ 2 := by exact_mod_cast h
  linarith

/-- All admissible lines for all ratios together cost a single O(P) term. -/
theorem IsomSchemes.lines_bound (E : IsomSchemes A B f g R) (hr : 3 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℝ, 1 ≤ P →
      ∀ S : Finset (τ × υ), (∀ z ∈ S, F.OnLine G (A.pt z.1) (B.pt z.2) ∧
      H z.1 ≤ P ∧ f z.1 = g z.2 ∧ ¬R z.1 z.2) → (S.card : ℝ) ≤ C * P := by
  obtain ⟨U, hU, hu⟩ := F.finite_graphs G hr
  have aux (M : Transform K) : ∃ C : ℝ, 0 ≤ C ∧ (M ∈ U → ∀ P : ℝ, 1 ≤ P →
      ∀ S : Finset (τ × υ), (∀ z ∈ S, graph A B M z ∧ H z.1 ≤ P ∧
        f z.1 = g z.2 ∧ ¬R z.1 z.2) → (S.card : ℝ) ≤ C * P) := by
    by_cases hm : M ∈ U
    · obtain ⟨C,hC,h⟩ := E.graph_bound hr M (hU M hm)
      exact ⟨C,hC,fun _ => h⟩
    exact ⟨0,le_rfl,fun h => (hm h).elim⟩
  choose C hC h using aux
  refine ⟨∑ M ∈ U, C M, sum_nonneg fun M _ => hC M, ?_⟩
  intro P hP S hs
  let bucket := fun M => S.filter (graph A B M)
  have hz : S ⊆ U.biUnion bucket := by
    intro z h₁
    obtain ⟨M,hM,hm⟩ := hu (A.pt z.1) (B.pt z.2) (A.nonzero _) (B.nonzero _) (hs z h₁).1
    exact mem_biUnion.mpr ⟨M,hM,mem_filter.mpr ⟨h₁,hm⟩⟩
  calc
    _ ≤ ((∑ M ∈ U, (bucket M).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hz).trans card_biUnion_le)
    _ ≤ _ := by
      rw [Nat.cast_sum, sum_mul]
      exact sum_le_sum fun M hm => h M hm P hP _ fun z hz' =>
        ⟨(mem_filter.mp hz').2, (hs z (mem_filter.mp hz').1).2⟩

end

section

open SplitForm

variable {K : Type*} [Field K] [CharZero K] {r : ℕ} {τ υ κ : Type*}
    {F G : SplitForm K r} {H : τ → ℝ} {J : υ → ℝ} {n : τ → ℕ} {m : υ → ℕ}
    (A : PrimitiveChart F H n) (B : PrimitiveChart G J m)

/-- Counting an array of uniformly bounded buckets with two natural indices. -/
theorem two_index_cover {α : Type*} (S : Finset α) (p : ℕ → ℕ → α → Prop)
    {W C : ℝ} (hW : 0 ≤ W) (hC : 0 ≤ C)
    (cover : ∀ z ∈ S, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≤ W ∧ b ≤ W ∧ p a b z)
    (bound : ∀ a b : ℕ, 0 < a → 0 < b → ∀ U : Finset α, (∀ x ∈ U, p a b x) →
      (U.card : ℝ) ≤ C) : (S.card : ℝ) ≤ W ^ 2 * C := by
  let I := Ioc 0 ⌊W⌋₊
  let bucket (i : ℕ × ℕ) := S.filter (p i.1 i.2)
  have sub : S ⊆ (I ×ˢ I).biUnion bucket := by
    intro z hz
    obtain ⟨a,b,ha,hb,ha',hb',he⟩ := cover z hz
    have hI : (a,b) ∈ I ×ˢ I := mem_product.mpr
      ⟨mem_Ioc.mpr ⟨ha,Nat.le_floor ha'⟩,mem_Ioc.mpr ⟨hb,Nat.le_floor hb'⟩⟩
    exact mem_biUnion.mpr ⟨(a,b),hI,mem_filter.mpr ⟨hz,he⟩⟩
  calc
    _ ≤ ((∑ i ∈ I ×ˢ I, (bucket i).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)
    _ ≤ ∑ _i ∈ I ×ˢ I, C := by
      rw [Nat.cast_sum]
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
      exact bound _ _ (mem_Ioc.mp hi₁).1 (mem_Ioc.mp hi₂).1 _ fun _ hz => (mem_filter.mp hz).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, show I.card = ⌊W⌋₊ by
        simp [I], ← pow_two]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hW) 2) hC

variable {f : τ → κ} {g : υ → κ} {R : τ → υ → Prop} {A B}

/-- Simultaneous comparison on all retained parameters. There are no pointwise
multiplicity assumptions on the field labels. -/
theorem retained_pairs (hr : 3 ≤ r) (hb : HeathBrown F G) (E : IsomSchemes A B f g R)
    (bad : Finset ℕ) (hb₀ : 0 < supportProduct bad) (ram : κ → Finset ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P L : ℝ, 1 ≤ P → ∀ S : Finset τ, ∀ T : Finset υ,
      (∀ x ∈ S, H x ≤ P ∧ (repeated (n x) : ℝ) ≤ L ∧ BranchSupport bad (ram (f x)) (n x)) →
      (∀ y ∈ T, J y ≤ P ∧ (repeated (m y) : ℝ) ≤ L ∧ BranchSupport bad (ram (g y)) (m y)) →
      ((offPairs S T f g R).card : ℝ) ≤ C * (L ^ 4 * P ^ surfaceExponent r + P) := by
  obtain ⟨C,hC,h⟩ := per_ratio A B hr hb
  obtain ⟨D,hD,hd⟩ := E.lines_bound hr
  let d := (supportProduct bad : ℝ)
  refine ⟨max (d^2 * C) D,hD.trans (le_max_right _ _),?_⟩
  intro P L hP S T hs ht
  have hp : 0 ≤ P := zero_le_one.trans hP
  let U := offPairs S T f g R
  let p (z : τ × υ) := F.OnLine G (A.pt z.1) (B.pt z.2)
  have hoff : ((U.filter (fun z => ¬p z)).card : ℝ) ≤
      (d * L ^ 2) ^ 2 * (C * P ^ surfaceExponent r) := by
    refine two_index_cover _ (fun a b => ratioPoint A B a b P)
      (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (by positivity) ?_ (h P hP)
    rintro ⟨x,y⟩ hz
    obtain ⟨hu,hn⟩ := mem_filter.mp hz
    obtain ⟨hx,hy,he,_⟩ := mem_offPairs.mp hu
    obtain ⟨hx₁,hx₂,hx₃⟩ := hs x hx
    obtain ⟨hy₁,hy₂,hy₃⟩ := ht y hy
    rw [he] at hx₃
    obtain ⟨a,b,ha,hb',he',ha',hb''⟩ := small_ratio hx₃ hy₃ hb₀ hx₂ hy₂
    exact ⟨a,b,ha,hb',ha',hb'',hx₁,hy₁,he',hn⟩
  have hon : ((U.filter p).card : ℝ) ≤ D * P := by
    apply hd P hP
    rintro ⟨x,y⟩ hz
    obtain ⟨hu,hh⟩ := mem_filter.mp hz
    obtain ⟨hx,_,he,hn⟩ := mem_offPairs.mp hu
    exact ⟨hh,(hs x hx).1,he,hn⟩
  calc
    _ = ((U.filter (fun z => ¬p z)).card : ℝ) + ((U.filter p).card : ℝ) := by
      rw [add_comm, ← Nat.cast_add, card_filter_add_card_filter_not]
    _ ≤ _ := by
      refine (add_le_add hoff hon).trans ?_
      rw [mul_add, show (d * L ^ 2) ^ 2 * (C * P ^ surfaceExponent r) =
        d ^ 2 * C * (L ^ 4 * P ^ surfaceExponent r) by ring]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)

end

end BeyondBox.SpecializationFields
