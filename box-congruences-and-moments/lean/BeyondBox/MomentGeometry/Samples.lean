module

public import BeyondBox.MomentGeometry.Regular
public import BeyondBox.Sparse.ScalarSets
public import BeyondBox.Curves.Scalar

/-!
# The coefficient-uniform statement on regular solutions
-/

@[expose] public section

noncomputable section

section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.MomentGeometry.Arithmetic

open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t p : ℕ} [Fact p.Prime]
  {d : Fin t → ℕ} {C₀ ε : ℝ}

/-- A geometric test over the algebraic closure, without a smoothness condition. -/
def Regular (G : Fin t → MvPolynomial ι (ZMod p)) (a : ℕ) (x : ι → ZMod p) :=
  (∀ j, eval x (G j) = 0) ∧
  ∀ f : ι → Polynomial (Closure p), (∀ i, (f i).natDegree ≤ a) →
    (∀ i, (f i).eval 0 = algebraMap (ZMod p) (Closure p) (x i)) →
    (∀ j, eval₂Hom (Polynomial.C.comp (algebraMap (ZMod p) (Closure p))) f (G j) = 0) →
    ∀ i, (f i).natDegree = 0

omit [Fintype ι] [DecidableEq ι] in
theorem Regular.mono {G : Fin t → MvPolynomial ι (ZMod p)} {a b : ℕ} {x : ι → ZMod p}
    (h : Regular G b x) (hab : a ≤ b) : Regular G a x :=
  ⟨h.1,fun f hf => h.2 f fun i => (hf i).trans hab⟩

/-- A sample can be any selection of solutions. Empty factors need
no estimate because the whole selected set is then empty. -/
structure Sample (ι : Type) [Fintype ι] [DecidableEq ι] (d : Fin t → ℕ) (C₀ : ℝ) where
  p : ℕ
  [prime : Fact p.Prime]
  N : ℕ
  pos : 0 < N
  size : N ≤ p
  A : ι → Finset (ZMod p)
  nonempty : ∀ i, (A i).Nonempty
  cap : ∀ i, (A i).card ≤ N
  doubling : ∀ i, ((A i + A i).card : ℝ) ≤ C₀ * (A i).card
  G : Fin t → MvPolynomial ι (ZMod p)
  degree : ∀ j, (G j).totalDegree ≤ d j
  E : Finset (ι → ZMod p)
  sub : E ⊆ Fintype.piFinset A

attribute [instance] Sample.prime

def Sample.accepted (S : Sample ι d C₀) (a : ℕ) := ∀ x ∈ S.E, Regular S.G a x

theorem Sample.trivial (S : Sample ι d C₀) : S.E.card ≤ S.p ^ Fintype.card ι := by
  have h := card_le_univ S.E
  rwa [Fintype.card_fun,ZMod.card] at h

/-- Proposition 2 on any prescribed size range. -/
def Estimate (ι : Type) [Fintype ι] [DecidableEq ι] (d : Fin t → ℕ) (C₀ ε : ℝ)
    (range : ℕ → ℕ → Prop) :=
  ∃ (a : ℕ) (D : ℝ), 1 ≤ D ∧ ∀ S : Sample ι d C₀, range S.N S.p → S.accepted a →
    (S.E.card : ℝ) ≤ D * (S.N : ℝ) ^ ε * cost d S.N S.p

def Small (d : Fin t → ℕ) (N p : ℕ) := ∀ j, N ^ d j ≤ p

theorem join (h : Estimate ι d C₀ ε (Small d))
    (g : Estimate ι d C₀ ε (fun N p => ¬ Small d N p)) :
    Estimate ι d C₀ ε (fun _ _ => True) := by
  obtain ⟨a,D,hD,ha⟩ := h
  obtain ⟨b,E,_,hb⟩ := g
  refine ⟨max a b,max D E,hD.trans (le_max_left _ _),fun S _ hm => ?_⟩
  have inc {D E : ℝ} (h : D ≤ E) :
      D * (S.N : ℝ) ^ ε * cost d S.N S.p ≤ E * (S.N : ℝ) ^ ε * cost d S.N S.p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
      (zero_le_one.trans (cost_one _ _ _))
  by_cases hs : Small d S.N S.p
  · exact (ha S hs fun x hx => (hm x hx).mono (le_max_left _ _)).trans (inc (le_max_left _ _))
  exact (hb S hs fun x hx => (hm x hx).mono (le_max_right _ _)).trans (inc (le_max_right _ _))

def diagonal (d : Fin t → ℕ) (ν : Fin t → ZMod p) (j : Fin t) : MvPolynomial ι (ZMod p) :=
  (∑ i, X i ^ d j) - C (ν j)

omit [DecidableEq ι] in
theorem diagonal_degree (d : Fin t → ℕ) (ν : Fin t → ZMod p) (j : Fin t) :
    (diagonal (ι := ι) d ν j).totalDegree ≤ d j := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    exact (totalDegree_pow _ _).trans (by simp)
  simp

variable {A : Finset (ZMod p)}

omit [DecidableEq ι] in
theorem diagonal_regular {a : ℕ} {ν : Fin t → ZMod p} {y : ι → A}
    (he : (fun j => ∑ i, (y i : ZMod p) ^ d j) = ν)
    (hm : ¬ Motion d a univ (liftPoint ∘ y)) :
    Regular (diagonal d ν) a (fun i => y i) := by
  subst ν
  constructor
  · intro j
    simp [diagonal]
  intro f hf h₀ hs i
  by_contra hi
  refine hm ⟨f,fun j _ => hf j,fun j _ => h₀ j,fun j => ?_,i,mem_univ _,hi⟩
  have h := hs j
  simp only [diagonal,map_sub,map_sum,map_pow,eval₂Hom_X',eval₂Hom_C,RingHom.comp_apply,
    sub_eq_zero] at h
  simpa only [liftPoint,Function.comp_apply,map_sum,map_pow] using h

theorem to_restricted {range : ℕ → ℕ → Prop}
    (h : Estimate ι d C₀ ε range) : Restricted ι d range ε C₀ := by
  obtain ⟨a,D,hD,hh⟩ := h
  refine ⟨a,D,hD,fun p _ A hA hadd hs ν E he hm => ?_⟩
  let f := fun (y : ι → A) i => (y i : ZMod p)
  let S : Sample ι d C₀ := {
    p := p, N := A.card, pos := card_pos.mpr hA
    size := by simpa only [ZMod.card] using card_le_univ A
    A := fun _ => A, nonempty := fun _ => hA, cap := fun _ => le_rfl
    doubling := fun _ => hadd, G := diagonal d ν, degree := diagonal_degree d ν
    E := E.image f
    sub := by
      intro x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact Fintype.mem_piFinset.mpr fun i => (y i).property }
  have hf : Function.Injective f := fun _ _ h => funext fun i => Subtype.ext (congrFun h i)
  rw [← card_image_of_injective E hf]
  refine hh S hs ?_
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact diagonal_regular (he y hy) (hm y hy)

end BeyondBox.MomentGeometry.Arithmetic

end

/-!
## Regular points on the unit-coordinate simplex
-/

section

open Finset BoxMoments BeyondBox.Sparse
open scoped Classical

namespace BeyondBox.MomentGeometry.Arithmetic

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t m : ℕ}
  {d : Fin t → ℕ} {C₀ ε : ℝ}

theorem degree (hm : 0 < m) : Degree (Grid.simplex ι m) m :=
  ⟨hm,fun _ he => Grid.mem_simplex.mp he,(Grid.simplex_window hm).axes⟩

theorem bound_max (ht : 0 < t) (hd : ∀ j, 0 < d j) : 0 < univ.sup d :=
  (hd ⟨0,ht⟩).trans_le (le_sup (mem_univ _))

def Sample.boxes (S : Sample ι d C₀) : Sets (Singles ι) S.p :=
  singleSets S.p (fun j => lifts (S.A j))

abbrev DigitsOf (ι : Type) (r : ℕ) (_ : ι) := Fin r

/-- The progression enclosure in Green and Ruzsa, padded to common rank. -/
def Packing (ι : Type) [Fintype ι] [DecidableEq ι] (d : Fin t → ℕ)
    (C₀ : ℝ) (r : ℕ) (C : ℝ) :=
  ∀ S : Sample ι d C₀, Nonempty (Enclosure (DigitsOf ι r) S.boxes (fun _ => C))

theorem Sample.size_bound (S : Sample ι d C₀) :
    (box (fun j => lifts (S.A j))).card ≤ S.N ^ Fintype.card ι := by
  rw [card_box,← card_univ,← prod_const]
  exact prod_le_prod fun i _ => by rw [card_lifts]; exact S.cap i

theorem Sample.charge [Nonempty ι] (S : Sample ι d C₀) (he : 0 < ε) :
    ((box (fun j => lifts (S.A j))).card : ℝ) ^ (ε / Fintype.card ι) ≤ (S.N : ℝ) ^ ε := by
  have hn := Fintype.card_pos (α := ι)
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr S.size_bound)
    (by positivity : (0:ℝ) ≤ ε / Fintype.card ι)).trans_eq ?_
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),mul_div_cancel₀ _ (by positivity)]

theorem Sample.fits (S : Sample ι d C₀) (ht : 0 < t) (h : Small d S.N S.p) :
    Path.Fits (Grid.simplex ι (univ.sup d)) (Curves.lengths S.A) S.p := by
  obtain ⟨j,_,hj⟩ := exists_mem_eq_sup (s := univ) (⟨⟨0,ht⟩,mem_univ _⟩) d
  have hm : (S.N : ℝ) ^ univ.sup d ≤ S.p := by rw [hj]; exact_mod_cast h j
  intro e he
  refine le_trans ?_ (Grid.simplex_fits (Nat.one_le_cast.mpr S.pos) hm e he)
  exact prod_le_prod₀ (fun i _ => pow_nonneg (Nat.cast_nonneg _) _) fun i _ =>
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (S.cap i)) _

theorem Sample.compare (S : Sample ι d C₀) {a : ℕ} {B : ℝ} (ht : 0 < t)
    (h : Small d S.N S.p) (hr : S.accepted a)
    (hc : Comparison S.p (fun j => lifts (S.A j)) (Grid.simplex ι (univ.sup d)) a B) :
    (S.E.card : ℝ) ≤ B := by
  let F := (univ.image S.G).toList
  have mem {P} : P ∈ F ↔ ∃ j, S.G j = P := by simp [F]
  refine Curves.scalar (F := F) hc S.nonempty (S.fits ht h) ?_ S.E S.sub ?_ ?_
  · intro P hP
    obtain ⟨j,rfl⟩ := mem.mp hP
    exact Grid.simplex_supported ((S.degree j).trans (le_sup (mem_univ j)))
  · intro x hx P hP
    obtain ⟨j,rfl⟩ := mem.mp hP
    exact (hr x hx).1 j
  intro x hx f hf
  exact (hr x hx).2 f hf.1 hf.2.1 fun j => hf.2.2 _ (mem.mpr ⟨j,rfl⟩)

end BeyondBox.MomentGeometry.Arithmetic

end
