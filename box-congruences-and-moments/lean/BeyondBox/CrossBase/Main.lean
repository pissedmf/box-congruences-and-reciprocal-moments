module

public import BeyondBox.TwistAsymptotic.Crossing

/-!
# Shared scale, triples, rows and tests above the determinant transition
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.CrossBase

open BeyondBox.TwistAsymptotic

structure Scale where
  t : ℝ
  W : ℝ
  J : ℝ
  R : ℝ
  start : 1 ≤ t
  w : t ^ 498 ≤ W
  wle : W ≤ t ^ 500
  j : t ^ 2 ≤ J
  jle : J ≤ t ^ 4
  r : t ^ 500 ≤ R
  rle : R ^ 2 ≤ t ^ 1007
  denominator : W ^ 2 * J = t ^ 1000

def Scale.H (s : Scale) : ℝ := s.t ^ 1000

@[ext] structure Triple where
  j : ℕ
  q : ℕ
  θ : ℕ
  deriving DecidableEq

abbrev Row := ℕ × ℕ
abbrev Entry := Σ _z : Triple, Row

def b (z : Triple) (x : Row) := z.j * x.2 ^ 2
def G (A B : ℤ) (z : Triple) (x : Row) : ℤ := binary A B x.1 (b z x)

structure Good (A B : ℤ) (P : ℕ) (s : Scale) (z : Triple) : Prop where
  j : s.J ≤ z.j
  jlt : (z.j : ℝ) < 2 * s.J
  q : s.R ≤ z.q
  qlt : (z.q : ℝ) < 8 * s.R
  jfree : Squarefree z.j
  qfree : Squarefree z.q
  cop : z.j.Coprime z.q
  away : (z.j * z.q).Coprime P
  theta : z.θ < z.q ^ 2
  root : (z.q : ℤ)^2 ∣ binary A B z.θ 1
  balanced : Balanced A B z.θ z.q ⌊s.t ^ 400⌋
  inv : (∑ p ∈ (z.j * z.q).primeFactors, (p : ℝ)⁻¹) < 1 / 100

structure InBox (K : ℝ) (s : Scale) (x : Row) : Prop where
  a : K * s.H ≤ x.1
  alt : (x.1 : ℝ) < 2 * (K * s.H)
  u : s.W ≤ x.2
  ult : (x.2 : ℝ) < 2 * s.W

structure Test (K : ℝ) (s : Scale) (P j θ r v n : ℕ) (x : Row) : Prop extends InBox K s x where
  rdvd : r ∣ x.1
  vdvd : v * P ∣ x.2
  unit : (P : ℤ) ∣ (x.1 : ℤ) - 1
  cong : (n : ℤ)^2 ∣ (x.1 : ℤ) - (θ : ℤ)*j*(x.2 : ℤ)^2

def Resonant (s : Scale) (P j θ r v n : ℕ) : Prop :=
  ∃ (h : ℕ) (z : ℤ), 0 < h ∧ (h : ℝ) ≤ s.t ^ 58 ∧
    (n : ℤ)^2 ∣ (r : ℤ)*z - (h : ℤ)*θ*j*(v : ℤ)^2*P ∧
    |(z : ℝ)| ≤ 4*(n : ℝ)^2*s.t^40 / (s.W/((v : ℝ)*P))^2

def rows (K : ℝ) (s : Scale) (P j θ r v n : ℕ) : Finset Row :=
  ((range (⌊2 * (K * s.H)⌋₊ + 1)) ×ˢ (range (⌊2 * s.W⌋₊ + 1))).filter
    (Test K s P j θ r v n)

theorem mem_rows {K : ℝ} {s : Scale} {P j θ r v n : ℕ} {x : Row} :
    x ∈ rows K s P j θ r v n ↔ Test K s P j θ r v n x := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h.alt.le)),
    mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h.ult.le))⟩

def SqBad (A B : ℤ) (z : Triple) (x : Row) (p : ℕ) : Prop :=
  ((p : ℤ) * z.q)^2 ∣ G A B z x

def Joint (x : Row) (p : ℕ) : Prop := p ∣ x.1 ∧ p ∣ x.2

structure Regular (A B : ℤ) (K : ℝ) (P : ℕ) (s : Scale) (z : Triple) (x : Row) :
    Prop extends Test K s P z.j z.θ 1 1 z.q x where
  qcop : z.q.Coprime (b z x)
  jcop : z.j.Coprime x.1
  small : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ s.t ^ 5 → x.1.Coprime (b z x) →
    ¬ SqBad A B z x p
  joint : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ s.t ^ 270 → Joint x p →
    p.Coprime (z.j * z.q) ∧ Resonant s P z.j z.θ p p z.q

def Valid (A B : ℤ) (K : ℝ) (P : ℕ) (s : Scale) (y : Entry) : Prop :=
  Good A B P s y.1 ∧ Regular A B K P s y.1 y.2

def BigSquare (A B : ℤ) (s : Scale) (y : Entry) : Prop :=
  y.2.1.Coprime (b y.1 y.2) ∧ ∃ p : ℕ, p.Prime ∧ s.t ^ 5 < (p : ℝ) ∧ SqBad A B y.1 y.2 p

def BigCommon (s : Scale) (y : Entry) : Prop :=
  ∃ p : ℕ, p.Prime ∧ s.t ^ 270 < (p : ℝ) ∧ Joint y.2 p

def Exceptional (s : Scale) (y : Entry) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ s.t ^ 270 ∧ Joint y.2 p

structure Survives (A B : ℤ) (K : ℝ) (P : ℕ) (s : Scale) (y : Entry) : Prop where
  good : Good A B P s y.1
  test : Test K s P y.1.j y.1.θ 1 1 y.1.q y.2
  qcop : y.1.q.Coprime (b y.1 y.2)
  jcop : y.1.j.Coprime y.2.1
  joint : ∀ p : ℕ, p.Prime → ¬ Joint y.2 p
  square : ∀ p : ℕ, p.Prime → y.2.1.Coprime (b y.1 y.2) → ¬ SqBad A B y.1 y.2 p

abbrev GroupIndex := ℕ × ℕ

set_option maxRecDepth 4096 in
structure Groups (s : Scale) (S : Finset Entry) where
  groups : Finset GroupIndex
  M : GroupIndex → ℝ
  failures : (i : GroupIndex) → ExceptionalGroup Entry (s.t ^ 62 * M i ^ 2) s.R s.W (M i)
  range : ∀ i ∈ groups, 0 < M i ∧ M i ≤ s.t ^ 270
  weights : (∑ i ∈ groups, (failures i).A ^ 3) ≤ s.t * (s.t ^ 1000 / s.W ^ 2)
  cover : ∀ y ∈ S, Exceptional s y → y ∈ groups.biUnion fun i => (failures i).tests

def Census (A B : ℤ) (K : ℝ) (P : ℕ) (s : Scale) (z : Triple) : Prop :=
  ∃ r : RegularCensus Row Unit s.t s.W (64 * (P : ℝ)^2),
    r.T = K * s.H * s.W / ((P : ℝ)^2 * (z.q : ℝ)^2) ∧
    ∀ x ∈ r.survives, Regular A B K P s z x

end BeyondBox.CrossBase
