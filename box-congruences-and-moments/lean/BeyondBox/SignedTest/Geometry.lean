module

public import BeyondBox.SignedTest.Base
public import BeyondBox.SignedTest.Lift

/-!
# Finite size bounds for a full signed test
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SignedTest


open MultiplierMoment SparseSieve Filter

/-- Power margins needed only after the parameters have been fixed. -/
structure Room (N : ℕ) (C r ε c : ℝ) : Prop where
  radius : 2 ≤ r
  size : r ≤ N
  aspect : C ≤ r
  rounding : 1 ≤ ε*r
  width : 1 ≤ c*r^4

variable {N M K q Q : ℕ} {a σ : ℤ} {b C r ε c : ℝ} {p : ℤ × ℤ}

theorem Parameters.cle (hp : Parameters b C ε c) : c ≤ 1 := by
  have hC := hp.aspect
  have he := hp.esmall
  exact hp.csmall.le.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))

theorem Scale.Mpos (hd : Scale N M K q a C r) (hN : 0 < N) (hC : 0 < C) :
    0 < M :=
  Nat.cast_pos.mp ((div_pos (show (0:ℝ) < N by positivity) hC).trans_le hd.lo)

theorem Scale.Kpos (hd : Scale N M K q a C r) (hr : 0 < r) :
    0 < K :=
  Nat.cast_pos.mp ((pow_pos hr _).trans_le hd.length)

theorem Scale.large (hd : Scale N M K q a C r) (hr : 0 < r) :
    r^2 ≤ outer N r / q := by
  have hq := hd.qpos
  rw [le_div_iff₀ (by positivity),outer,le_div_iff₀ (by positivity)]
  linarith only [hd.modulus]

theorem Scale.wide (hd : Scale N M K q a C r) (hp : Parameters b C ε c)
    (hs : Room N C r ε c) : r^14 ≤ width K r c := by
  have hr : 0 < r := by linarith [hs.radius]
  rw [width,le_div_iff₀ (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_right hs.width (show 0 ≤ r^16 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hd.length hp.cpos.le
  linarith only [h₁,h₂]

theorem Scale.narrow (hd : Scale N M K q a C r) (hp : Parameters b C ε c)
    (hs : Room N C r ε c) (hx : Hard N K q r) : width K r c < q := by
  have hr := hs.radius
  have hr' : 0 < r := by linarith
  have hN := hs.size
  have hq := hd.qpos
  have hKq : (K:ℝ) < q := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ r by linarith)
    exact (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg K)).trans_lt hx
  have hr'' : 1 ≤ r^2 := by nlinarith
  rw [width,div_lt_iff₀ (by positivity)]
  exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hp.cle).trans_lt
    (hKq.trans_le (le_mul_of_one_le_right (Nat.cast_nonneg _) hr''))

theorem Scale.area (hd : Scale N M K q a C r) (hp : Parameters b C ε c)
    (hs : Room N C r ε c) :
    r^16 ≤ size (outer N r) (width K r c) q := by
  have hr : 0 < r := by linarith [hs.radius]
  rw [show r^16 = r^14 * r^2 by ring]
  exact mul_le_mul (hd.wide hp hs) (hd.large hr) (by positivity)
    ((pow_pos hr _).le.trans (hd.wide hp hs))

theorem Scale.rough (hd : Scale N M K q a C r) (hp : Parameters b C ε c)
    (hs : Room N C r ε c)
    (h : p ∈ family (outer N r) (width K r c) q (-σ*a)) :
    SparseSieve.rough (r^4) (den p) := by
  have hr : 1 ≤ r := by linarith [hs.radius]
  have hr' : 0 < r := by linarith
  have hS := hd.area hp hs
  intro l hl
  calc
    r^4 = (r^16)^((1:ℝ)/4) := by
      rw [← Real.rpow_natCast_mul hr'.le,
        show (16:ℕ)*((1:ℝ)/4) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    _ ≤ size (outer N r) (width K r c) q ^ ((1:ℝ)/4) :=
      Real.rpow_le_rpow (by positivity) hS (by norm_num)
    _ ≤ _ := (mem_family.mp h).2.1 l hl

theorem Scale.shift (hd : Scale N M K q a C r) (hp : Parameters b C ε c)
    (hs : Room N C r ε c)
    (h : p ∈ pairs (outer N r) (width K r c) q (-σ*a)) :
    (p.2:ℝ)*M*N ≤ ε*K*den p := by
  have hr : 0 < r := by linarith [hs.radius]
  have hC : 0 < C := by linarith [hp.aspect]
  have hc := (lt_div_iff₀ (show 0 < 2*C by positivity)).mp hp.csmall
  have hQ := (den_range (show 0 ≤ outer N r by unfold outer; positivity) h).1
  have hw := (mem_pairs.mp h).2.2.2.1
  calc
    _ ≤ width K r c*(C*N)*N :=
      mul_le_mul_of_nonneg_right (mul_le_mul hw hd.hi (by positivity)
        (by unfold width; have := hp.cpos; positivity)) (by positivity)
    _ = c*C*K*outer N r := by unfold width outer; ring
    _ ≤ ε*K*outer N r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show c*C ≤ ε by linarith [hp.epos]) (by positivity)) (by unfold outer; positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hQ.le (by have := hp.epos; positivity)

theorem Scale.ratio (hd : Scale N M K q a C r) (hr : 0 < r)
    (hQ : outer N r < Q) : (K:ℝ)*r^2 ≤ (K:ℝ)*Q/q := by
  have hq := hd.qpos
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    ((hd.large hr).trans (div_le_div_of_nonneg_right hQ.le (by positivity))) (by positivity)

theorem Scale.rounding (hd : Scale N M K q a C r) (hp : Parameters b C ε c)
    (hs : Room N C r ε c) (hQ : outer N r < Q) :
    1 ≤ ε * ((K:ℝ)*Q/q) := by
  have hr : 0 < r := by linarith [hs.radius]
  have hK : (1:ℝ) ≤ K := by exact_mod_cast hd.Kpos hr
  have hh := mul_le_mul_of_nonneg_right hK (show 0 ≤ r^2 by positivity)
  exact hs.rounding.trans (mul_le_mul_of_nonneg_left
    ((show r ≤ K*r^2 by nlinarith [hs.radius]).trans (hd.ratio hr hQ)) hp.epos.le)

theorem Scale.target_lower (hd : Scale N M K q a C r)
    (hp : Parameters b C ε c) (hs : Room N C r ε c)
    (hσ : σ = 1 ∨ σ = -1) (hQ : outer N r < Q) :
    (K:ℝ)*r^2/2 ≤ target σ ε K q Q ∧ (K:ℝ)*Q/q/2 ≤ target σ ε K q Q := by
  have hr : 0 < r := by linarith [hs.radius]
  have h₀ := (target_bounds hσ hp.epos hp.esmall (hd.rounding hp hs hQ)).1
  have h₁ := mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-2*ε by linarith [hp.esmall])
    (show 0 ≤ (K:ℝ)*Q/q by positivity)
  constructor <;> linarith [hd.ratio hr hQ]

theorem Scale.target_grows (hd : Scale N M K q a C r)
    (hp : Parameters b C ε c) (hs : Room N C r ε c)
    (hσ : σ = 1 ∨ σ = -1) (hQ : outer N r < Q) :
    K ≤ target σ ε K q Q := by
  have hh := mul_le_mul_of_nonneg_left (show 2 ≤ r^2 by nlinarith [hs.radius]) (Nat.cast_nonneg K)
  exact Nat.cast_le.mp ((show (K:ℝ) ≤ K*r^2/2 by linarith).trans
    (hd.target_lower hp hs hσ hQ).1)

theorem lift_modulus (hs : Room N C r ε c) (hQ : (Q:ℝ) ≤ 2*outer N r) :
    (Q:ℝ)*r ≤ (N:ℝ)^2 := by
  have hr : 0 < r := by linarith [hs.radius]
  unfold outer at hQ
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hQ
  have hm := mul_le_mul_of_nonneg_left hs.radius (show 0 ≤ (Q:ℝ)*r by positivity)
  linarith

theorem lift_large (hs : Room N C r ε c) (hQ : outer N r < Q) : 1 < Q := by
  have hr : 0 < r := by linarith [hs.radius]
  have h₀ : 1 ≤ outer N r := by
    unfold outer
    rw [one_le_div (by positivity)]
    exact pow_le_pow_left₀ hr.le hs.size _
  exact_mod_cast h₀.trans_lt hQ

end BeyondBox.SignedTest
