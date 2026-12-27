module

public import BeyondBox.SphereCaps.Cover

/-!
# Choice of the smaller scale and the accumulated covering cost
-/

@[expose] public section

noncomputable section

open Finset Real BoxMoments
open scoped Classical

namespace BeyondBox.SphereCaps

variable {C L r s θ ε K : ℝ}

/-- Subdivide only in the intermediate case. -/
theorem choose_scale (hC : 1 ≤ C) (hr : 1 ≤ r) (hθ : 0 < θ)
    (hL : 2*C < L) (hl : L ≤ C * r ^ (2+θ)) :
    ∃ s : ℝ, 1 ≤ s ∧ s ≤ r ∧ 2*C*s ^ (2+θ) = L := by
  let a := L/(2*C)
  have hc : 0 < 2*C := by positivity
  have ha : 1 ≤ a := (one_le_div hc).mpr hL.le
  have hp : 0 < 2+θ := by positivity
  let s := a ^ (2+θ)⁻¹
  have hs : 1 ≤ s := Real.one_le_rpow ha (by positivity)
  have he : s ^ (2+θ) = a := by
    unfold s
    rw [← Real.rpow_mul (by positivity),inv_mul_cancel₀ hp.ne',Real.rpow_one]
  have he' : 2*C*s ^ (2+θ) = L := by rw [he,mul_div_cancel₀ _ hc.ne']
  refine ⟨s,hs,?_,he'⟩
  by_contra! h
  have hh := Real.rpow_lt_rpow (show 0 ≤ r by positivity) h hp
  have h₁ : 0 < C := by positivity
  nlinarith only [mul_lt_mul_of_pos_left hh h₁,hl,he',show 0 < C * s^(2+θ) by positivity]

theorem cover_cost (hC : 1 ≤ C) (hK : 0 < K) (hs : 1 ≤ s) (hr : s ≤ r)
    (hθ : 0 < θ) (he : θ + θ = ε) (hL : 2*C*s ^ (2+θ) = L) :
    150 * (r/s)^2 * (K * (1+s)^θ) ≤
      (300*C*K) * (1+r)^ε * (1+r^2/L) := by
  have hs' : 0 < s := by positivity
  have hr' : 0 < r := hs'.trans_le hr
  have hl : 0 < L := hL ▸ (show 0 < 2*C*s ^ (2+θ) by positivity)
  have hf : (r/s)^2 = (2*C*s^θ) * (r^2/L) := by
    rw [← hL, rpow_add hs', Real.rpow_two]
    field_simp
  have h₁ := Real.rpow_le_rpow hs'.le (show s ≤ 1+r by linarith) hθ.le
  have h₂ := Real.rpow_le_rpow (show 0 ≤ 1+s by positivity) (add_le_add_right hr 1) hθ.le
  have hh := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  rw [← rpow_add (show 0 < 1+r by positivity),he] at hh
  rw [hf]
  calc
    _ = 300*C*K*(s^θ * (1+s)^θ)*(r^2/L) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hh (by positivity))
      (by linarith) (by positivity) (by positivity)

theorem cube_sites (E : Finset (Vec ℤ)) (z : Vec ℝ) (r : ℝ) (hr : 0 ≤ r)
    (he : ∀ x ∈ E, ∀ i, |(x i : ℝ) - z i| ≤ r) :
    ∃ (a : Vec ℤ) (H : ℕ), 0 < H ∧ (H : ℝ) ≤ 4 * (1+r) ∧
      E ⊆ sites a (fun _ => H) := by
  let H := ⌈2 * r + 2⌉₊
  have hl : 2*r + 2 ≤ (H : ℝ) := Nat.le_ceil _
  have hu : (H : ℝ) < 2*r + 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨fun i => ⌊z i - r⌋ - 1,H,by exact_mod_cast (show (0 : ℝ) < H by linarith),
    by linarith,?_⟩
  intro x hx
  rw [sites,mem_box]
  intro i
  obtain ⟨h₁,h₂⟩ := abs_le.mp (he x hx i)
  rw [mem_interval]
  constructor
  · exact_mod_cast (show (⌊z i-r⌋ : ℝ) - 1 < (x i : ℝ) by linarith [Int.floor_le (z i-r)])
  exact_mod_cast (show (x i : ℝ) ≤ (⌊z i-r⌋ : ℝ) - 1 + H by
    linarith [Int.lt_floor_add_one (z i-r)])

theorem bounded_cube {S : Finset (Vec ℤ)} {z : Vec ℝ} (hr : 0 ≤ r)
    (he : ∀ x ∈ S, InCube z r x) : (S.card : ℝ) ≤ (4 * (1+r)) ^ 3 := by
  obtain ⟨a,H,_,h₁,h₂⟩ := cube_sites S z r hr he
  have hh : (S.card : ℝ) ≤ (H : ℝ)^3 := by
    have h := Nat.cast_le (α := ℝ) |>.mpr (card_le_card h₂)
    rw [sites_card] at h
    simpa [volume,vol,sides] using h
  exact hh.trans (pow_le_pow_left₀ (by positivity) h₁ _)

theorem estimate_one (hε : 0 < ε) (hr : 0 ≤ r) {b R : ℝ} (hb : 0 ≤ b) (hR : 0 < R) :
    1 ≤ estimate b R r ε := by
  have hh : 1 ≤ 1+r^2/(b*R) := le_add_of_nonneg_right (by positivity)
  exact one_le_mul_of_one_le_of_one_le (one_le_rpow (by linarith) hε.le) hh

theorem subpower_le (hε : 0 < ε) (hr : 0 ≤ r) {b R : ℝ} (hb : 0 ≤ b) (hR : 0 < R) :
    (1+r)^(ε/2) ≤ estimate b R r ε :=
  (rpow_le_rpow_of_exponent_le (by linarith) (show ε/2 ≤ ε by linarith)).trans
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))

end BeyondBox.SphereCaps
