module

public import BeyondBox.WeightedDiagonal.Cells
public import BeyondBox.WeightedDiagonal.Cross

/-!
# Local data and the positive proportion of clean triples
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

open Filter OAI.NumberTheory.Vojta
variable {k : ℕ} {B : ℝ → Finset (Point k)} {N : Point k → ℕ}

/-- The forbidden events at a good prime ideal are a square divisor,
or a common divisor with the binary form. -/
def Forbidden {ι β : Type*} (base : Point k → β) (E : β → Finset ι)
    (ord : ι → Point k → ℕ) (i : ι) (x : Point k) : Prop :=
  1 < ord i x ∨ (i ∈ E (base x) ∧ 0 < ord i x)

def Meets {ι : Type*} (ord : ι → Point k → ℕ) (i : ι) (x : Point k) : Prop := 0 < ord i x

/-- Residue-class and norm data. A lattice lower bound is required for
each fixed family of joint classes before the sieve. The upper bound is
for one cell of one prime. Neither is a squarefree-values hypothesis. -/
structure SieveData (B : ℝ → Finset (Point k)) (N : Point k → ℕ) where
  I : Type
  Base : Type
  Cell : I → Type
  q : I → ℕ
  qpos : ∀ i, 1 ≤ q i
  normSeries : Summable (fun i => 1 / (q i : ℝ)^2)
  base : Point k → Base
  support : Base → Finset I
  ord : I → Point k → ℕ
  square : ∀ x i, 1 < ord i x → ∃ p f : ℕ, p.Prime ∧ 1 ≤ f ∧ q i = p^f ∧ (q i)^2 ∣ N x
  δ : ℝ
  δpos : 0 < δ
  cut : ℝ → Finset I
  small : ∀ H i, i ∈ cut H ↔ (q i : ℝ) ≤ H^δ
  all : (i : I) → Finset (Cell i)
  forbidden : (i : I) → Finset (Cell i)
  sub : ∀ i, forbidden i ⊆ all i
  proper : ∀ i, (forbidden i).card < (all i).card
  J : ℕ
  localCount : ∀ i, ∃ (X : Type) (b : Cell i → X) (U V : Finset X),
    (all i).card = U.card * (q i)^2 ∧ V.card * q i ≤ J * U.card ∧
    (∀ x ∈ forbidden i, b x ∈ U) ∧
    ∀ u ∈ U, ((forbidden i).filter fun x => b x = u).card ≤
      3 + if u ∈ V then 3 * q i else 0
  residue : (i : I) → Point k → Cell i
  bad : ∀ i x, Forbidden base support ord i x → residue i x ∈ forbidden i
  A : ℝ
  C : ℝ
  D : ℝ
  positive : 0 < A ∧ 0 < C ∧ 0 < D
  lattice : ∀ T : Finset I, ∀ᶠ H : ℝ in atTop,
    ∀ y : (i : T) → Cell i, (∀ i : T, y i ∈ all i \ forbidden i) →
      A * H^(5*k) / (∏ i ∈ T, ((all i).card : ℝ)) ≤
      (((B H).filter fun x => ∀ i : T, residue i x = y i).card : ℝ)
  single : ∀ᶠ H : ℝ in atTop, ∀ i ∈ cut H, ∀ y ∈ forbidden i,
    (((B H).filter fun x => residue i x = y).card : ℝ) ≤ C * H^(5*k) / (all i).card
  short : ∀ᶠ H : ℝ in atTop, (((B H).image base).card : ℝ) ≤ C * H^(2*k)
  divisor : ∀ᶠ H : ℝ in atTop, ∀ b ∈ (B H).image base,
    (∏ i ∈ support b, (q i : ℝ)) ≤ H^D
  packing : ∀ᶠ H : ℝ in atTop, ∀ b ∈ (B H).image base, ∀ i ∈ support b, H^δ < (q i : ℝ) →
    (((B H).filter fun x => base x = b ∧ Meets ord i x).card : ℝ) ≤
      C * (1 + H^(3*k) / q i)

namespace SieveData

variable (D : SieveData B N)

def badAt := Forbidden D.base D.support D.ord

def Clean (x : Point k) : Prop := ∀ i, ¬D.badAt i x

def screened (H : ℝ) : Finset (Point k) :=
  (B H).filter fun x => ∀ i ∈ D.support (D.base x), ¬0 < D.ord i x

def crossing (H : ℝ) := Crossing D.base D.support D.q (Meets D.ord) D.δ H

def ρ (i : D.I) := frac (D.all i) (D.forbidden i)

theorem ρ_summable : Summable D.ρ := by
  refine Summable.of_nonneg_of_le (fun i => by unfold ρ frac; positivity) ?_
    (D.normSeries.mul_left (3 * (D.J + 1 : ℝ)))
  intro i
  obtain ⟨X,b,U,V,hA,hV,hU,hc⟩ := D.localCount i
  rw [← mul_div_assoc,mul_one]
  exact cubic_density b U V (D.q i) D.J (D.qpos i)
    (Nat.zero_lt_of_lt (D.proper i)) hA hV hU hc

theorem survivors_many :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ H : ℝ in atTop,
      c * H^(5*k) ≤ (survivors (B H) D.badAt (D.cut H)).card := by
  refine sieve_positive B D.badAt D.cut (ρ := D.ρ)
    (fun i => by unfold ρ frac; positivity) (fun i => frac_lt_one (D.proper i))
    D.ρ_summable D.positive.1 D.positive.2.1 ?_ ?_
  · intro T
    filter_upwards [D.lattice T] with H h
    exact cell_lower D.all D.forbidden T (B H) D.badAt D.residue D.sub
      (fun i => Nat.zero_lt_of_lt (D.proper i)) (fun i x _ => D.bad i x) h
  · filter_upwards [D.single] with H h i hi
    exact cell_upper (B H) (D.badAt i) (D.residue i) (fun x _ => D.bad i x) (h i hi)

end SieveData

end BeyondBox.WeightedDiagonal

namespace BeyondBox.WeightedDiagonal

open Filter OAI.NumberTheory.Vojta
variable {k : ℕ} {B : ℝ → Finset (Point k)} {N : Point k → ℕ}

namespace SieveData

variable (D : SieveData B N)

theorem losses (H : ℝ) :
    (survivors (B H) D.badAt (D.cut H)).card ≤
      ((B H).filter D.Clean).card + ((B H).filter (D.crossing H)).card +
        ((D.screened H).filter fun x => LargeSquare D.δ H (N x)).card := by
  have hs : survivors (B H) D.badAt (D.cut H) ⊆
      ((B H).filter D.Clean ∪ (B H).filter (D.crossing H)) ∪
        (D.screened H).filter fun x => LargeSquare D.δ H (N x) := by
    intro x hx
    obtain ⟨hb,hu⟩ := mem_filter.mp hx
    by_cases hx' : D.Clean x
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hb,hx'⟩))
    by_cases hy : D.crossing H x
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hb,hy⟩))
    have hscreen : ∀ i ∈ D.support (D.base x), ¬ 0 < D.ord i x := by
      intro i hi hi'
      rcases le_or_gt (D.q i : ℝ) (H^D.δ) with hlo | hhi
      · exact hu i ((D.small H i).mpr hlo) (Or.inr ⟨hi,hi'⟩)
      · exact hy ⟨i,hi,hhi,hi'⟩
    refine mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hb,hscreen⟩,?_⟩)
    obtain ⟨i,hi⟩ := not_forall.mp hx'
    have hh : D.badAt i x := not_not.mp hi
    have hl : H^D.δ < (D.q i : ℝ) := lt_of_not_ge
      (fun h => hu i ((D.small H i).mpr h) hh)
    have hsq : 1 < D.ord i x := hh.resolve_right fun h => hscreen i h.1 h.2
    obtain ⟨p,f,hp,hf,hq,hd⟩ := D.square x i hsq
    rw [hq,Nat.cast_pow] at hl
    rw [hq] at hd
    exact ⟨p,f,hp,hf,hl,hd⟩
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

/-- D04, proposition on squarefree values. The fixed local conditions
and the complement of the prescribed closed subset are included in B. -/
theorem clean_many (v : TruncatedHeightInequality) (hk : 1 ≤ k) (K : ℕ)
    {C : ℝ} (hB : ∀ᶠ H : ℝ in atTop, ∀ x ∈ B H,
      InBox (weight k) K H x ∧ 0 < N x ∧ (N x : ℝ) ≤ C * H^(9*k))
    (models : ∀ t : ℕ, 1 ≤ t → Nonempty (Resolution D.screened N t)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ H : ℝ in atTop,
      c * H^(5*k) ≤ ((B H).filter D.Clean).card := by
  obtain ⟨c,hc,h⟩ := D.survivors_many
  have hs : Sparse k (fun H => (B H).filter (D.crossing H)) :=
    crossing_sparse hk B D.base D.support D.q (Meets D.ord)
      D.δpos D.positive.2.1 D.positive.2.1 D.positive.2.2 D.qpos D.short D.divisor D.packing
  have hsq := large_squares (S := D.screened) (C := C) v hk K
    (hB.mono fun H h x hx => h x (mem_filter.mp hx).1) models D.δpos
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [h,hs (c/4) (by positivity),hsq (c/4) (by positivity)] with H h₁ h₂ h₃
  have h₄ := (Nat.cast_le (α := ℝ)).mpr (D.losses H)
  rw [Nat.cast_add,Nat.cast_add] at h₄
  linarith only [h₁,h₂,h₃,h₄]

end SieveData

end BeyondBox.WeightedDiagonal
