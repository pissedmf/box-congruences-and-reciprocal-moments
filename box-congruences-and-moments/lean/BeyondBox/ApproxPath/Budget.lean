module

public import BeyondBox.ApproxPath.Powers
public import BeyondBox.ApproxPath.Tickets
public import BeyondBox.DigitPath.Tail
public import BeyondBox.DigitPath.Budget

/-!
# Effective tail estimates for a countable collection of tests
-/

@[expose] public section

noncomputable section

open Finset Filter Real BeyondBox.DigitPath
open scoped Classical

namespace BeyondBox.ApproxPath

/-- The inputs to truncation are finite data. A ticket at level n and modulus q
must have cost at most c(n) times q to the power -1-1/d(n). -/
structure SeriesData where
  tests : ℕ → Scheme
  c : ℕ → ℕ
  d : ℕ → ℕ
  hd : ∀ n, 0 < d n

namespace SeriesData

variable (D : SeriesData) {A : Law}

def Priced (A : Law) := ∀ n q : ℕ, 0 < q →
  (A.Cost ((D.tests n).ticket q):ℝ) ≤ (D.c n:ℝ)*(q:ℝ)^(-1-1/(D.d n:ℝ))

def cut (n m : ℕ) := boundary (D.c n) (D.d n) n m

theorem cut_pos (n m : ℕ) : 0 < D.cut n m := boundary_pos (D.hd n) _ _ _

def index (i : ℕ × ℕ) := D.cut i.1 i.1 + 1 + i.2

def ticket (i : ℕ × ℕ) := (D.tests i.1).ticket (D.index i)

def trunc (m : ℕ) : Finset (ℕ × ℕ) :=
  (range m).biUnion fun n => (range (D.cut n m)).image (fun k => (n,k))

theorem row (hp : D.Priced A) (n m : ℕ) (F : Finset (ℕ × ℕ))
    (h : ∀ i ∈ F, i.1 = n ∧ D.cut n m < D.index i) :
    (∑ i ∈ F, (A.Cost (D.ticket i):ℝ)) ≤ (1/2:ℝ)^n * (1/2:ℝ)^m / 4 := by
  let g (q : ℕ) := (q:ℝ)^(-1-1/(D.d n:ℝ))
  have hd : 0 < (D.d n:ℝ) := by exact_mod_cast D.hd n
  have hi : Set.InjOn D.index F := by
    rintro ⟨x,y⟩ hu ⟨x',y'⟩ hv he
    have hu' := (h _ hu).1
    have hv' := (h _ hv).1
    dsimp only at hu' hv'
    simp only [index,hu',hv',Nat.add_right_inj] at he
    exact Prod.ext (hu'.trans hv'.symm) he
  have hh := tail_sum (D.cut n m) (D.cut_pos _ _) (1/(D.d n:ℝ))
    (by positivity) (F.image D.index) (by
      intro q hq
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      exact (h i hi).2)
  calc
    _ ≤ ∑ i ∈ F, (D.c n:ℝ) * g (D.index i) := by
      refine sum_le_sum fun i hi => ?_
      have hh := (h i hi).2
      rw [ticket,(h i hi).1]
      exact hp n _ ((D.cut_pos _ _).trans hh)
    _ = (D.c n:ℝ) * ∑ q ∈ F.image D.index, g q := by rw [sum_image hi,Finset.mul_sum]
    _ ≤ (D.c n:ℝ) * ((D.cut n m:ℝ)^(-(1/(D.d n:ℝ))) / (1/(D.d n:ℝ))) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ _ := boundary_cost (D.hd n) (D.c n) n m

theorem geom (G : Finset ℕ) : (∑ n ∈ G, (1/2:ℝ)^n) ≤ 2 := by
  have hh (n : ℕ) : (∑ i ∈ range n, (1/2:ℝ)^i) = 2-2*(1/2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring
  have hsub : G ⊆ range (G.sup id + 1) := by
    intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hn))
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)).trans ?_
  rw [hh]
  exact sub_le_self _ (by positivity)

theorem tail (hp : D.Priced A) : A.Tail D.ticket D.trunc := by
  intro m F hF
  let G := F.image Prod.fst
  have hi : ∀ i ∈ F, i.1 ∈ G := fun i hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to hi]
  calc
    _ ≤ ∑ n ∈ G, (1/2:ℝ)^n * (1/2:ℝ)^m / 4 := by
      apply sum_le_sum
      intro n _
      by_cases hn : n < m
      · apply D.row hp
        rintro ⟨x,y⟩ he
        obtain ⟨hi',hx⟩ := mem_filter.mp he
        change x = n at hx
        subst x
        refine ⟨rfl,?_⟩
        have hy : D.cut n m ≤ y := by
          by_contra! hy
          apply disjoint_left.mp hF hi'
          exact mem_biUnion.mpr ⟨n,mem_range.mpr hn,mem_image.mpr ⟨y,mem_range.mpr hy,rfl⟩⟩
        change D.cut n m < D.cut n n + 1 + y
        omega
      · refine le_trans (D.row hp n n _ ?_) ?_
        · intro i he
          obtain ⟨_,hx⟩ := mem_filter.mp he
          refine ⟨hx,?_⟩
          rw [index,hx]
          omega
        · exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_not_gt hn))
              (by positivity)) (by norm_num)
    _ = (∑ n ∈ G, (1/2:ℝ)^n) * (1/2:ℝ)^m / 4 := by rw [← sum_div,← Finset.sum_mul]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (geom G) (show 0 ≤ (1/2:ℝ)^m by positivity)
      linarith [show 0 ≤ (1/2:ℝ)^m by positivity]

theorem eventually_clear {f : ℕ → ℕ} (h : {i | Hit f (D.ticket i)}.Finite) (n : ℕ) :
    ∀ᶠ q : ℕ in atTop, ¬ Hit f ((D.tests n).ticket q) := by
  obtain ⟨M,hM⟩ := (h.image D.index).bddAbove
  filter_upwards [eventually_gt_atTop M,eventually_gt_atTop (D.cut n n)] with q hq hq'
  intro hh
  let i := (n,q-(D.cut n n+1))
  have hi : D.index i = q := by
    change D.cut n n+1+(q-(D.cut n n+1)) = q
    omega
  apply hq.not_ge
  apply hM
  refine ⟨i,?_,hi⟩
  change Hit f ((D.tests n).ticket (D.index i))
  rwa [hi]

theorem pass {f : ℕ → ℕ} (hf : A.Valid f) (h : {i | Hit f (D.ticket i)}.Finite)
    (hb : BeyondBox.MultiplierMoment.BiasBound) (hv : BeyondBox.MultiplierMoment.VarBound)
    (n : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ j ∈ integers (D.tests n).T, j ≠ 0 → ∀ a : ℕ,
      Near (value f) j a q ((D.tests n).radius q) → a ∉ (D.tests n).recipe.p.raw q := by
  filter_upwards [D.eventually_clear h n,(D.tests n).recipe.cap_eventually hb hv,
    eventually_gt_atTop (0:ℕ)] with q hh he hq
  intro j hj hj' a ha hal
  exact hh ((D.tests n).detected hf hq hj hj' (by rwa [he]) ha)

end SeriesData

end BeyondBox.ApproxPath
