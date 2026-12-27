module

public import BeyondBox.ApproxPath.Finite
public import BeyondBox.ApproxPath.Tests

/-!
# From relative errors to absolute errors for every short rectangle
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.MultiplierMoment
open scoped Classical

namespace BeyondBox.ApproxPath

/-- Exact bounds needed to apply the finite tests at a particular scale. -/
structure Window (p : Profile) (N q : ℕ) (s σ ρ : ℝ) : Prop where
  hn : 0 < N
  hq : 0 < q
  hs : 0 < s
  hρ : 0 < ρ
  lo : (N:ℝ)^(σ+2*ρ) ≤ q
  large : 2*N ≤ q^3
  side : (q:ℝ)^p.a ≤ (N:ℝ)^(1-ρ)
  small : (q:ℝ)^(-p.g) ≤ (N:ℝ)^(-ρ)
  tests : ∀ t : ℝ, s/2 ≤ t → t ≤ 2*s →
    ⌊t*(q:ℝ)*(N:ℝ)^(-σ)⌋₊ ∈ band (q^3) ((q:ℝ)^p.b)

namespace Window

variable {p : Profile} {N q a x y : ℕ} {s σ ρ t : ℝ}

theorem big_error (w : Window p N q s σ ρ) (ha : a ∈ units q) (hb : a ∉ p.raw q)
    (ht : s/2 ≤ t) (ht' : t ≤ 2*s)
    (hx : x ≤ 2*N) (hy : y ≤ 2*N)
    (h₁ : (q:ℝ)^p.a ≤ x) (h₂ : (q:ℝ)^p.a ≤ y) :
    |(F q a (initial x) (initial y) (initial ⌊t*(q:ℝ)*(N:ℝ)^(-σ)⌋₊):ℝ) -
      t*(N:ℝ)^(-σ)*x*y| ≤ (8*s+4)*(N:ℝ)^(2-σ-ρ) := by
  have hn : (0:ℝ) < N := by exact_mod_cast w.hn
  have hq : (0:ℝ) < q := by exact_mod_cast w.hq
  have hs := w.hs
  have hp := (half_pos hs).trans_le ht
  let R := ⌊t*(q:ℝ)*(N:ℝ)^(-σ)⌋₊
  have hX : (x:ℝ) ≤ 2*N := by exact_mod_cast hx
  have hY : (y:ℝ) ≤ 2*N := by exact_mod_cast hy
  have hbx : x ∈ band (q^3) ((q:ℝ)^p.a) :=
    band_mem.mpr ⟨Nat.cast_pos.mp ((Real.rpow_pos_of_pos hq _).trans_le h₁),hx.trans w.large,h₁⟩
  have hby : y ∈ band (q^3) ((q:ℝ)^p.a) :=
    band_mem.mpr ⟨Nat.cast_pos.mp ((Real.rpow_pos_of_pos hq _).trans_le h₂),hy.trans w.large,h₂⟩
  have hi := p.pass ha hb hbx hby (w.tests t ht ht')
  have hr : (R:ℝ) ≤ t*q*(N:ℝ)^(-σ) := Nat.floor_le (by positivity)
  have hr' : t*q*(N:ℝ)^(-σ) ≤ R+1 := (Nat.lt_floor_add_one _).le
  have he : D q x y R ≤ t*(N:ℝ)^(-σ)*x*y := by
    rw [D,div_le_iff₀ hq]
    linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ (x:ℝ)*y by positivity)]
  have hxy : (x:ℝ)*y ≤ 4*(N:ℝ)^2 := by
    calc
      _ ≤ 2*(N:ℝ)*(2*N) := by gcongr
      _ = _ := by ring
  have hw : t*(N:ℝ)^(-σ)*x*y - D q x y R ≤ 4*(N:ℝ)^(2-σ-ρ) := by
    calc
      _ ≤ (x:ℝ)*y/q := by
        rw [D,sub_le_iff_le_add,← add_div,le_div_iff₀ hq]
        linarith only [mul_le_mul_of_nonneg_left hr' (show 0 ≤ (x:ℝ)*y by positivity)]
      _ ≤ 4*(N:ℝ)^2 / (N:ℝ)^(σ+2*ρ) :=
        div_le_div₀ (by positivity) hxy (by positivity) w.lo
      _ = 4*(N:ℝ)^(2-(σ+2*ρ)) := by rw [Real.rpow_sub hn,Real.rpow_two,mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast w.hn)
          (by linarith [w.hρ])) (by norm_num)
  have herr : |error q a x y R| ≤ 8*s*(N:ℝ)^(2-σ-ρ) := by
    refine hi.trans ?_
    calc
      _ ≤ (N:ℝ)^(-ρ) * (t*(N:ℝ)^(-σ)*x*y) :=
        mul_le_mul w.small he (by unfold D; positivity) (by positivity)
      _ ≤ (N:ℝ)^(-ρ) * ((2*s)*(N:ℝ)^(-σ)*(2*N)*(2*N)) := by gcongr
      _ = _ := by
        rw [show 2-σ-ρ = -ρ+(-σ+2) by ring,Real.rpow_add hn,Real.rpow_add hn,Real.rpow_two]
        ring
  change |(F q a (initial x) (initial y) (initial R):ℝ) - _| ≤ _
  rw [abs_le,error] at herr
  rw [abs_le]
  constructor <;> linarith only [herr,hw,he,show 0 ≤ (N:ℝ)^(2-σ-ρ) by positivity]

theorem extend_side (w : Window p N q s σ ρ) (hx : x ≤ 2*N) :
    ∃ X : ℕ, x ≤ X ∧ X ≤ 2*N ∧ (q:ℝ)^p.a ≤ X ∧
      (X = x ∨ (X:ℝ) ≤ 2*(N:ℝ)^(1-ρ)) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast w.hn
  have hq : (1:ℝ) ≤ q := by exact_mod_cast w.hq
  by_cases hl : (q:ℝ)^p.a ≤ x
  · exact ⟨x,le_rfl,hx,hl,Or.inl rfl⟩
  let X := ⌈(q:ℝ)^p.a⌉₊
  have hX : (q:ℝ)^p.a ≤ X := Nat.le_ceil _
  have hX' : (X:ℝ) < (q:ℝ)^p.a + 1 := Nat.ceil_lt_add_one (by positivity)
  have hA : 1 ≤ (q:ℝ)^p.a := Real.one_le_rpow hq (p.hb.le.trans p.ha)
  have hm : (N:ℝ)^(1-ρ) ≤ N := by
    exact (Real.rpow_le_rpow_of_exponent_le hn (show 1-ρ ≤ 1 by linarith [w.hρ])).trans_eq
      (Real.rpow_one _)
  have hu : (X:ℝ) ≤ 2*(N:ℝ)^(1-ρ) := by linarith [w.side]
  exact ⟨X,Nat.cast_le.mp ((le_of_not_ge hl).trans hX),
    by exact_mod_cast (show (X:ℝ) ≤ 2*N by linarith),hX,Or.inr hu⟩

theorem all_error (w : Window p N q s σ ρ) (ha : a ∈ units q) (hb : a ∉ p.raw q)
    (ht : s/2 ≤ t) (ht' : t ≤ 2*s) (hx : x ≤ 2*N) (hy : y ≤ 2*N) :
    |(F q a (initial x) (initial y) (initial ⌊t*(q:ℝ)*(N:ℝ)^(-σ)⌋₊):ℝ) -
      t*(N:ℝ)^(-σ)*x*y| ≤ (16*s+4)*(N:ℝ)^(2-σ-ρ) := by
  have hp : (0:ℝ) < N := by exact_mod_cast w.hn
  have hs := w.hs
  have ht₀ := (half_pos hs).trans_le ht
  obtain ⟨X,h₁,hX,hx',hx₀⟩ := w.extend_side hx
  obtain ⟨Y,h₂,hY,hy',hy₀⟩ := w.extend_side hy
  have hi := w.big_error ha hb ht ht' hX hY hx' hy'
  by_cases he : X=x ∧ Y=y
  · rw [he.1,he.2] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hv : (X:ℝ)*Y ≤ 2*(N:ℝ)^(1-ρ)*(2*N) := by
    have ha : (X:ℝ) ≤ 2*N := by exact_mod_cast hX
    have hb : (Y:ℝ) ≤ 2*N := by exact_mod_cast hY
    rcases hx₀ with rfl | hh
    · have ht := hy₀.resolve_left (fun h => he ⟨rfl,h⟩)
      rw [mul_comm _ (Y:ℝ)]
      gcongr
    gcongr
  have hm : t*(N:ℝ)^(-σ)*X*Y ≤ 8*s*(N:ℝ)^(2-σ-ρ) := by
    rw [mul_assoc (t*(N:ℝ)^(-σ))]
    calc
      _ ≤ 2*s*(N:ℝ)^(-σ)*(2*(N:ℝ)^(1-ρ)*(2*N)) := by gcongr
      _ = _ := by
        rw [show 2-σ-ρ = -σ+((1-ρ)+1) by ring,Real.rpow_add hp,Real.rpow_add hp,
          Real.rpow_one]
        ring
  let R := ⌊t*(q:ℝ)*(N:ℝ)^(-σ)⌋₊
  have hf : (F q a (initial x) (initial y) (initial R):ℝ) ≤
      F q a (initial X) (initial Y) (initial R) := Nat.cast_le.mpr (F_mono h₁ h₂ le_rfl)
  have hl : t*(N:ℝ)^(-σ)*x*y ≤ t*(N:ℝ)^(-σ)*X*Y := by gcongr
  have h₀ := Nat.cast_nonneg (α:=ℝ) (F q a (initial x) (initial y) (initial R))
  have ht₁ : 0 ≤ t*(N:ℝ)^(-σ)*x*y := by positivity
  rw [abs_le] at hi ⊢
  dsimp only [R] at hf h₀
  constructor <;> linarith only [hi,hm,hf,hl,h₀,ht₁,
    show 0 ≤ (N:ℝ)^(2-σ-ρ) by positivity,show 0 ≤ s*(N:ℝ)^(2-σ-ρ) by positivity]

end Window

end BeyondBox.ApproxPath
