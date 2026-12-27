module

public import BeyondBox.Hyperbola.Good

/-!
# Centered discrepancy of translated modular squares
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.ModularMoment.Pair

open Hyperbola
open scoped Topology

variable {a c : ℤ} {q H K u v x y : ℕ} {ρ : ℝ}

/-- The same rectangle count as in the composite-modulus library, with
natural endpoints for use in the sixth moment. -/
def points (a c : ℤ) (q u v H K : ℕ) :=
  (Ioc u (u+H) ×ˢ Ioc v (v+K)).filter (Hyperbola.congr a c q)

def rect (a c : ℤ) (q u v H K : ℕ) : ℝ := (points a c q u v H K).card

theorem mem_points {i j : ℕ} :
    (i,j) ∈ points a c q u v H K ↔
      (u < i ∧ i ≤ u+H) ∧ (v < j ∧ j ≤ v+K) ∧ Hyperbola.congr a c q (i,j) := by
  simp only [points,mem_filter,mem_product,mem_Ioc,and_assoc]

theorem base_rect :
    rect a c q 0 0 H K = Hyperbola.count a c q 0 H 0 K := by
  simp [rect,points,Hyperbola.count,Hyperbola.box,domain,strip]

theorem rect_mono (hx : x ≤ u) (hy : y ≤ v) (h : u+H ≤ x+K) (k : v+H ≤ y+K) :
    rect a c q u v H H ≤ rect a c q x y K K := by
  refine Nat.cast_le.mpr (card_le_card ?_)
  rintro ⟨i,j⟩ hp
  obtain ⟨⟨hi,hi'⟩,⟨hj,hj'⟩,hc⟩ := mem_points.mp hp
  exact mem_points.mpr ⟨⟨hx.trans_lt hi,hi'.trans h⟩,⟨hy.trans_lt hj,hj'.trans k⟩,hc⟩

theorem add_modulus (i j m n : ℕ) :
    Hyperbola.congr a c q (i+q*m,j+q*n) ↔ Hyperbola.congr a c q (i,j) := by
  simp only [Hyperbola.congr,Nat.cast_add,Nat.cast_mul]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b-a*(i*n+j*m+q*m*n),by linear_combination hb⟩
  · rintro ⟨b,hb⟩
    exact ⟨b+a*(i*n+j*m+q*m*n),by linear_combination hb⟩

theorem period_xy (m n : ℕ) :
    rect a c q u v H K = rect a c q (u+q*m) (v+q*n) H K := by
  unfold rect
  congr 1
  apply card_bij (fun p _ => (p.1+q*m,p.2+q*n))
  · rintro ⟨i,j⟩ hp
    obtain ⟨⟨hi,hi'⟩,⟨hj,hj'⟩,hc⟩ := mem_points.mp hp
    exact mem_points.mpr ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,(add_modulus i j m n).mpr hc⟩
  · rintro ⟨i,j⟩ _ ⟨r,s⟩ _ he
    simp at he
    exact Prod.ext he.1 he.2
  · rintro ⟨i,j⟩ hp
    obtain ⟨⟨hi,hi'⟩,⟨hj,hj'⟩,hc⟩ := mem_points.mp hp
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show q*m ≤ i by omega)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show q*n ≤ j by omega)
    exact ⟨(i,j),mem_points.mpr ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,
      (add_modulus i j m n).mp hc⟩,rfl⟩

theorem period :
    rect a c q u v H K = rect a c q (u+q) (v+q) H K := by
  simpa using (period_xy (a:=a) (c:=c) (q:=q) (u:=u) (v:=v) (H:=H) (K:=K) 1 1)

def density (q : ℕ) := (q.totient:ℝ) / q^2

def scale (q H : ℕ) := (H:ℝ)^2 / q

def discrepancy (c : ℤ) (q H u v : ℕ) :=
  rect 1 c q u v H H - (H:ℝ)^2 * density q

def sixth (c : ℤ) (q H x y : ℕ) :=
  ∑ i ∈ range q, ∑ j ∈ range q, |discrepancy c q H (x+i) (y+j)|^6

theorem density_nn (q : ℕ) : 0 ≤ density q := by unfold density; positivity

theorem density_le (hq : 0 < q) : density q ≤ 1 / q := by
  unfold density
  exact (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.totient_le q)) (sq_nonneg _)).trans_eq (by field_simp)

/-- The exponent band in (8), expressed without logarithmic division. -/
def Band (δ : ℝ) (q H : ℕ) :=
  (q:ℝ)^((2:ℝ)/3-δ) ≤ H ∧ (H:ℝ) ≤ (q:ℝ)^((2:ℝ)/3+δ)

/-- The open analytic input of Proposition 3. The offsets only choose
representatives of both complete periods. Both sums are unnormalized. -/
def SixthInput : Prop :=
  ∃ η δ C : ℝ, 0 < η ∧ 0 < δ ∧ 0 < C ∧
    ∀ᶠ q : ℕ in atTop, Odd q → ∀ (H : ℕ), Band δ q H →
      ∀ c : ℤ, IsCoprime c (q:ℤ) → ∀ x y : ℕ,
        sixth c q H x y ≤ C * (q:ℝ)^(-η) * scale q H ^ 4 * q^2

theorem many {M : ℝ} (hM : 0 ≤ M) (h : K ≤ q) (x y : ℕ)
    (hh : ∀ i ∈ range K, ∀ j ∈ range K, M ≤ |discrepancy c q H (x+i) (y+j)|) :
    (K:ℝ)^2 * M^6 ≤ sixth c q H x y := by
  have hs := range_mono h
  have he : ∑ _ ∈ range K, ∑ _ ∈ range K, M^6 = (K:ℝ)^2 * M^6 := by
    simp [sq,mul_assoc]
  rw [← he]
  calc
    _ ≤ ∑ i ∈ range K, ∑ j ∈ range K, |discrepancy c q H (x+i) (y+j)|^6 :=
      sum_le_sum fun i hi => sum_le_sum fun j hj =>
        pow_le_pow_left₀ hM (hh i hi j hj) 6
    _ ≤ ∑ i ∈ range K, ∑ j ∈ range q, |discrepancy c q H (x+i) (y+j)|^6 :=
      sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => sum_nonneg fun _ _ => by positivity)

end BeyondBox.ModularMoment.Pair
