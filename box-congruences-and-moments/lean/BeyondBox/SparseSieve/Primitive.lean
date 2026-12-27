module

public import BeyondBox.SparseSieve.Grid
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Union

/-!
# Primitive-point bound by a determinant injection
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

/-- Symmetric intervals of integer differences. -/
def window (X : ℝ) : Finset ℤ := Icc (-(⌊X⌋₊ : ℤ)) ⌊X⌋₊

theorem mem_window {X : ℝ} (hX : 0 ≤ X) {u : ℤ} :
    u ∈ window X ↔ |(u:ℝ)| ≤ X := by
  have hh : u ∈ window X ↔ u.natAbs ≤ ⌊X⌋₊ := by
    rw [window,mem_Icc]
    omega
  rw [hh,Nat.le_floor_iff hX]
  simp

theorem card_window {X : ℝ} (hX : 0 ≤ X) :
    ((window X).card:ℝ) ≤ 2*X+1 := by
  have he : (window X).card = 2*⌊X⌋₊ + 1 := by
    rw [window,Int.card_Icc]
    omega
  rw [he]
  push_cast
  linarith [Nat.floor_le hX]

theorem cover_bound {ι κ : Type} {s : Finset ι} {t : Finset κ}
    (f : κ → Finset ι) {B : ℝ} (h : ∀ x ∈ s, ∃ i ∈ t, x ∈ f i)
    (hb : ∀ i ∈ t, ((f i).card : ℝ) ≤ B) :
    (s.card : ℝ) ≤ t.card * B := by
  have hsub : s ⊆ t.biUnion f := fun x hx => mem_biUnion.mpr (h x hx)
  have hc := (card_le_card hsub).trans card_biUnion_le
  have hr := sum_le_sum hb
  rw [sum_const,nsmul_eq_mul] at hr
  exact le_trans (by exact_mod_cast hc) hr

variable {q₀ q₁ d : ℕ} {x y v : Point} {T : ℝ}

def cross (v x : Point) : ℤ := (x.1:ℤ)*v.2 - (x.2:ℤ)*v.1

theorem cross_dvd (hq : q₀.Coprime q₁) (hv : d ∣ form q₀ q₁ v)
    (hx : d ∣ form q₀ q₁ x) : (d:ℤ) ∣ cross v x := by
  obtain ⟨a,b,h⟩ := hq.isCoprime
  obtain ⟨u,hu⟩ := hv
  obtain ⟨w,hw⟩ := hx
  have hu' : (v.1:ℤ)*q₀ + (v.2:ℤ)*q₁ = d*u := by exact_mod_cast hu
  have hw' : (x.1:ℤ)*q₀ + (x.2:ℤ)*q₁ = d*w := by exact_mod_cast hw
  refine ⟨a*(w*v.2-u*x.2)+b*(u*x.1-w*v.1), ?_⟩
  unfold cross
  linear_combination ((x.2:ℤ)*v.1-(x.1:ℤ)*v.2)*h + (b*x.1-a*x.2)*hu' +
    (a*v.2-b*v.1)*hw'

theorem cross_inj (hT : 0 ≤ T) (hv : v ∈ grid T) (hcop : v.1.Coprime v.2) :
    Set.InjOn (cross v) (grid T : Set Point) := by
  intro x hx y hy he
  have hd : (v.1:ℤ) ∣ (x.1:ℤ)-y.1 := by
    apply hcop.isCoprime.dvd_of_dvd_mul_right
    refine ⟨(x.2:ℤ)-y.2, ?_⟩
    unfold cross at he
    linear_combination he
  have hv₁ := ((mem_grid hT).mp hv).1.1
  obtain ⟨hx₁,hx₂⟩ := ((mem_grid hT).mp hx).1
  obtain ⟨hy₁,hy₂⟩ := ((mem_grid hT).mp hy).1
  have hab : |(x.1:ℝ)-y.1| < v.1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    rw [Int.natAbs_natCast,← Int.ofNat_lt,Int.natCast_natAbs]
    exact_mod_cast hab)
  have h₁ : x.1 = y.1 := by omega
  have h₀ : (v.1:ℤ) ≠ 0 := by exact_mod_cast (grid_pos hT hv).1.ne'
  rw [cross,cross,h₁] at he
  have h₂ : (x.2:ℤ) = y.2 := mul_right_cancel₀ h₀ (by linarith)
  exact Prod.ext h₁ (by exact_mod_cast h₂)

theorem cross_size (hT : 0 ≤ T) (hx : x ∈ grid T) (hv : v ∈ grid T) :
    |(cross v x : ℝ)| ≤ 4*T^2 := by
  obtain ⟨⟨_,hx₁⟩,⟨_,hx₂⟩⟩ := (mem_grid hT).mp hx
  obtain ⟨⟨_,hv₁⟩,⟨_,hv₂⟩⟩ := (mem_grid hT).mp hv
  have ha := mul_le_mul hx₁ hv₂ (Nat.cast_nonneg _) (by positivity)
  have hb := mul_le_mul hx₂ hv₁ (Nat.cast_nonneg _) (by positivity)
  rw [cross]
  push_cast
  rw [abs_le]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) x.1,Nat.cast_nonneg (α := ℝ) x.2,
    Nat.cast_nonneg (α := ℝ) v.1,Nat.cast_nonneg (α := ℝ) v.2]

/-- At most one primitive representative in each determinant class, even when
the shortest vector lies outside the positive quadrant. -/
theorem primitive_count {s : Finset Point} (hT : 0 ≤ T) (hq : q₀.Coprime q₁)
    (hd : 0 < d) (hs : s ⊆ grid T) (hp : ∀ x ∈ s, x.1.Coprime x.2)
    (hm : ∀ x ∈ s, d ∣ form q₀ q₁ x) :
    (s.card:ℝ) ≤ 1 + 8*T^2/d := by
  rcases s.eq_empty_or_nonempty with he | ⟨v,hv⟩
  · rw [he,card_empty,Nat.cast_zero]; positivity
  let f (x : Point) := cross v x / (d:ℤ)
  have he (x) (hx : x ∈ s) : (d:ℤ) * f x = cross v x :=
    Int.mul_ediv_cancel' (cross_dvd hq (hm v hv) (hm x hx))
  have hmap : Set.MapsTo f s (window (4*T^2/d)) := by
    intro x hx
    rw [mem_coe,mem_window (by positivity),le_div_iff₀ (by positivity),mul_comm]
    have he' : (d:ℝ) * f x = (cross v x : ℝ) := by exact_mod_cast he x hx
    have hi := cross_size hT (hs hx) (hs hv)
    rwa [← he',abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hi
  have hinj : Set.InjOn f s := by
    intro x hx y hy hxy
    apply cross_inj hT (hs hv) (hp v hv) (hs hx) (hs hy)
    rw [← he x hx,← he y hy,hxy]
  have hc : (s.card:ℝ) ≤ (window (4*T^2/d)).card :=
    Nat.cast_le.mpr (card_le_card_of_injOn f hmap hinj)
  exact (hc.trans (card_window (by positivity))).trans_eq (by ring)

end BeyondBox.SparseSieve
