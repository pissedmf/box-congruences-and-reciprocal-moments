module

public import BeyondBox.TwistFrames.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval

/-!
# A rectangular fundamental region for each content lattice
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.TwistFrames
open scoped Classical

namespace BeyondBox.TwistPlanar

abbrev Plane := ℝ × ℝ

def emb (v : Vec) : Plane := ((v.1:ℝ),(v.2:ℝ))

def lat (d g r : ℕ) (v : Vec) : Prop :=
  (d:ℤ) ∣ v.2 ∧ (g:ℤ) ∣ v.1 - (r:ℤ) * v.2

def tile (d g : ℕ) : Set Plane :=
  Set.Ico 0 (g:ℝ) ×ˢ Set.Ico 0 (d:ℝ)

theorem tile_zero {d g : ℕ} (hd : 0 < d) (hg : 0 < g) : (0 : Plane) ∈ tile d g :=
  ⟨⟨le_rfl, show (0:ℝ) < g by exact_mod_cast hg⟩, ⟨le_rfl, show (0:ℝ) < d by exact_mod_cast hd⟩⟩

theorem step_gap {n : ℕ} {a b : ℤ} (hdiv : (n:ℤ) ∣ a - b) (hne : a ≠ b) :
    (n:ℝ) ≤ |(a:ℝ) - b| := by
  have h : (n:ℤ) ∣ |a - b| := by
    rcases le_total 0 (a-b) with h | h
    · rwa [abs_of_nonneg h]
    rw [abs_of_nonpos h]
    exact dvd_neg.mpr hdiv
  exact_mod_cast Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne)) h

theorem lat_horizontal {d g r : ℕ} {v w : Vec} (hv : lat d g r v) (hw : lat d g r w)
    (he : v.2 = w.2) : (g:ℤ) ∣ v.1 - w.1 := by
  have h := dvd_sub hv.2 hw.2
  rwa [he, sub_sub_sub_cancel_right] at h

private theorem unique_step {n : ℕ} {x : ℝ} {a b : ℤ} (ha : x - a ∈ Set.Ico 0 (n:ℝ))
    (hb : x - b ∈ Set.Ico 0 (n:ℝ)) (hd : (n:ℤ) ∣ a - b) : a = b := by
  by_contra hne
  have hh : |(a:ℝ) - b| < (n:ℝ) := by
    rw [abs_lt]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  exact hh.not_ge (step_gap hd hne)

theorem tile_unique {d g r : ℕ} {v w : Vec} (hv : lat d g r v) (hw : lat d g r w)
    {p : Plane} (h₁ : p - emb v ∈ tile d g) (h₂ : p - emb w ∈ tile d g) : v = w := by
  have hy : v.2 = w.2 := unique_step (x := p.2) h₁.2 h₂.2 (dvd_sub hv.1 hw.1)
  exact Prod.ext (unique_step (x := p.1) h₁.1 h₂.1 (lat_horizontal hv hw hy)) hy

private theorem round_step {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ∃ a : ℤ, (n:ℤ) ∣ a ∧ x - a ∈ Set.Ico 0 (n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let k := ⌊x / (n:ℝ)⌋
  have h : (k:ℝ) * n ≤ x := (le_div_iff₀ hn').mp (Int.floor_le _)
  have h' : x < ((k:ℝ) + 1) * n := (div_lt_iff₀ hn').mp (Int.lt_floor_add_one _)
  refine ⟨(n:ℤ) * k, dvd_mul_right _ _, ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, Set.mem_Ico]
  constructor <;> linarith

theorem tile_exists {d g : ℕ} (hd : 0 < d) (hg : 0 < g) (r : ℕ) (p : Plane) :
    ∃ v : Vec, lat d g r v ∧ p - emb v ∈ tile d g := by
  obtain ⟨b,hb,hb'⟩ := round_step hd p.2
  obtain ⟨c,hc,hc'⟩ := round_step hg (p.1 - ((r:ℤ) * b : ℤ))
  refine ⟨(c + (r:ℤ) * b, b), ⟨hb, ?_⟩, ?_, hb'⟩
  · simpa only [add_sub_cancel_right] using hc
  change p.1 - ((c + (r:ℤ) * b : ℤ) : ℝ) ∈ _
  rw [Int.cast_add, add_comm, ← sub_sub]
  exact hc'

def side (Y : ℝ) := Icc (-(⌈Y⌉₊ : ℤ)) (⌈Y⌉₊ : ℤ)

private theorem side_mem {Y : ℝ} {z : ℤ} (h : |(z:ℝ)| ≤ Y) : z ∈ side Y := by
  have hh : |(z:ℝ)| ≤ (⌈Y⌉₊ : ℝ) := h.trans (Nat.le_ceil _)
  exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast hh : |z| ≤ (⌈Y⌉₊ : ℤ)))

def pool (d g r : ℕ) (Y : ℝ) : Finset Vec :=
  (side (Y + (g:ℝ)) ×ˢ side (Y + (d:ℝ))).filter (lat d g r)

theorem pool_lat {d g r : ℕ} {Y : ℝ} {v : Vec} (h : v ∈ pool d g r Y) :
    lat d g r v := (mem_filter.mp h).2

private theorem shift_bound {Y h x t : ℝ} (ht : t ∈ Set.Ico 0 h)
    (hx : |x + t| ≤ Y) : |x| ≤ Y + h := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  rw [abs_le]
  constructor <;> linarith [ht.1,ht.2]

theorem mem_pool {d g r : ℕ} {Y : ℝ} {v : Vec} {t : Plane}
    (hv : lat d g r v) (ht : t ∈ tile d g)
    (ha : |(v.1:ℝ) + t.1| ≤ Y) (hb : |(v.2:ℝ) + t.2| ≤ Y) :
    v ∈ pool d g r Y :=
  mem_filter.mpr ⟨mem_product.mpr
    ⟨side_mem (shift_bound ht.1 ha), side_mem (shift_bound ht.2 hb)⟩, hv⟩

end BeyondBox.TwistPlanar
