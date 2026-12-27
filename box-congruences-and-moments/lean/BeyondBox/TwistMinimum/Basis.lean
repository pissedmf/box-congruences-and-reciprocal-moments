module

public import BeyondBox.TwistPlanar.Main
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# An integral basis containing a shortest vector
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.TwistFrames BeyondBox.TwistDirections BeyondBox.TwistPlanar
open scoped Classical

namespace BeyondBox.TwistMinimum

variable {d g r : ℕ} {v w : Vec}

/-- The two Hermite coordinates of a lattice point. -/
def node (d g r : ℕ) (x y : ℤ) : Vec := ((g:ℤ) * x + r * (d * y), (d:ℤ) * y)

theorem node_lat (d g r : ℕ) (x y : ℤ) : lat d g r (node d g r x y) := by
  refine ⟨dvd_mul_right _ _, ?_⟩
  simp only [node, add_sub_cancel_right]
  exact dvd_mul_right _ _

theorem to_node (hv : lat d g r v) : ∃ x y, node d g r x y = v := by
  obtain ⟨⟨y,hy⟩,⟨x,hx⟩⟩ := hv
  exact ⟨x,y,Prod.ext (by simp only [node, ← hy, ← hx, sub_add_cancel]) hy.symm⟩

theorem H_pos (h : v ≠ 0) : 0 < H v := by
  by_cases h₁ : v.1 = 0
  · have h₂ : v.2 ≠ 0 := fun he => h (Prod.ext h₁ he)
    exact (abs_pos.mpr (by exact_mod_cast h₂ : (v.2:ℝ) ≠ 0)).trans_le (le_max_right _ _)
  exact (abs_pos.mpr (by exact_mod_cast h₁ : (v.1:ℝ) ≠ 0)).trans_le (le_max_left _ _)

theorem H_times (e : ℕ) (v : Vec) : H (times e v) = (e:ℝ) * H v := by
  simp only [H, times, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg
    (Nat.cast_nonneg e : (0:ℝ) ≤ _), mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]

theorem exists_shortest (hd : 0 < d) (hg : 0 < g) (r : ℕ) :
    ∃ v, lat d g r v ∧ v ≠ 0 ∧ ∀ w, lat d g r w → w ≠ 0 → H v ≤ H w := by
  let v₀ := node d g r 1 0
  let S := (pool d g r (H v₀)).filter (· ≠ 0)
  have hs (v) (hv : lat d g r v) (hne : v ≠ 0) (hh : H v ≤ H v₀) : v ∈ S := by
    refine mem_filter.mpr ⟨mem_pool hv (tile_zero hd hg) ?_ ?_,hne⟩
    · simpa only [Prod.fst_zero, add_zero] using (max_le_iff.mp hh).1
    · simpa only [Prod.snd_zero, add_zero] using (max_le_iff.mp hh).2
  have h₀ : v₀ ∈ S := hs _ (node_lat _ _ _ _ _) (by simp [v₀, node, hg.ne']) le_rfl
  obtain ⟨v,hv,hmin⟩ := exists_min_image S H ⟨_,h₀⟩
  refine ⟨v,pool_lat (mem_filter.mp hv).1,(mem_filter.mp hv).2,?_⟩
  intro w hw hw'
  rcases le_total (H w) (H v₀) with hh | hh
  · exact hmin w (hs w hw hw' hh)
  exact (hmin v₀ h₀).trans hh

private theorem shortest_primitive {x y : ℤ} (hne : node d g r x y ≠ 0)
    (hmin : ∀ w, lat d g r w → w ≠ 0 → H (node d g r x y) ≤ H w) :
    IsCoprime x y := by
  let e := Nat.gcd x.natAbs y.natAbs
  obtain ⟨z,hz⟩ := Int.natCast_dvd.mpr (show e ∣ x.natAbs from Nat.gcd_dvd_left _ _)
  obtain ⟨t,ht⟩ := Int.natCast_dvd.mpr (show e ∣ y.natAbs from Nat.gcd_dvd_right _ _)
  have h : node d g r x y = times e (node d g r z t) := by
    simp only [node, times, Prod.mk.injEq]
    constructor <;> rw [ht] <;> try rw [hz]
    all_goals ring
  have hn : node d g r z t ≠ 0 := by
    intro hh
    exact hne (h.trans (by simp [hh,times]))
  have he : e ≠ 0 := by
    intro he
    exact hne (h.trans (by simp [he,times]))
  have hh := hmin _ (node_lat _ _ _ _ _) hn
  rw [h,H_times] at hh
  have hle : (e:ℝ) ≤ 1 := (mul_le_mul_iff_left₀ (H_pos hn)).mp (by rwa [one_mul])
  have hle' : e ≤ 1 := by exact_mod_cast hle
  exact Int.isCoprime_iff_nat_coprime.mpr (show e = 1 by omega)

theorem companion (hv : lat d g r v) (hne : v ≠ 0)
    (hmin : ∀ w, lat d g r w → w ≠ 0 → H v ≤ H w) :
    ∃ w, lat d g r w ∧ cross v w = (d:ℤ) * g := by
  obtain ⟨x,y,rfl⟩ := to_node hv
  obtain ⟨a,b,he⟩ := shortest_primitive hne hmin
  refine ⟨node d g r (-b) a,node_lat _ _ _ _ _,?_⟩
  simp only [cross, node]
  linear_combination (d:ℤ)*g*he

theorem divides_cross (hv : lat d g r v) (hw : lat d g r w) :
    (d:ℤ) * g ∣ cross v w := by
  obtain ⟨x,y,rfl⟩ := to_node hv
  obtain ⟨a,b,rfl⟩ := to_node hw
  refine ⟨x*b - a*y,?_⟩
  simp only [cross,node]
  ring

def mix (v w z : Vec) : Vec := (v.1*z.1 + w.1*z.2, v.2*z.1 + w.2*z.2)

theorem mix_lat (hv : lat d g r v) (hw : lat d g r w) (z : Vec) :
    lat d g r (mix v w z) := by
  refine ⟨dvd_add (dvd_mul_of_dvd_left hv.1 _) (dvd_mul_of_dvd_left hw.1 _),?_⟩
  have h := dvd_add (dvd_mul_of_dvd_left hv.2 z.1) (dvd_mul_of_dvd_left hw.2 z.2)
  convert h using 1
  unfold mix
  ring

private theorem mix_unique {x y : Vec} (hd : cross v w ≠ 0)
    (hx : cross x w = cross y w) (hy : cross v x = cross v y) : x = y := by
  apply Prod.ext
  · apply mul_left_cancel₀ hd
    unfold cross at *
    linear_combination v.1*hx + w.1*hy
  apply mul_left_cancel₀ hd
  unfold cross at *
  linear_combination v.2*hx + w.2*hy

theorem mix_surj (hd : 0 < d) (hg : 0 < g) (hv : lat d g r v) (hw : lat d g r w)
    (hdw : cross v w = (d:ℤ)*g) {p : Vec} (hp : lat d g r p) : ∃ z, mix v w z = p := by
  obtain ⟨x,hx⟩ := divides_cross hp hw
  obtain ⟨y,hy⟩ := divides_cross hv hp
  rw [← hdw] at hx hy
  refine ⟨(x,y),mix_unique (show cross v w ≠ 0 by rw [hdw]; positivity) ?_ ?_⟩
  · rw [hx]
    simp only [cross, mix]
    ring
  rw [hy]
  simp only [cross, mix]
  ring

theorem mix_inj (hd : cross v w ≠ 0) : Function.Injective (mix v w) := by
  intro x y h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [mix] at h₁ h₂
  apply Prod.ext
  · apply mul_left_cancel₀ hd
    unfold cross
    linear_combination w.2*h₁ - w.1*h₂
  apply mul_left_cancel₀ hd
  unfold cross
  linear_combination v.1*h₂ - v.2*h₁

end BeyondBox.TwistMinimum
