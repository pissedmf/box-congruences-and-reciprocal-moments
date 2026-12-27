module

public import BeyondBox.ApproxPath.Finite
public import BeyondBox.DigitPath.Growth
public import BeyondBox.DigitPath.Ticket

/-!
# Finite-depth rational tests for intervals around exceptional fractions
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.MultiplierMoment BeyondBox.DigitPath
open scoped Classical

namespace BeyondBox.ApproxPath

/-- A closed circle constraint in the original real coordinate. -/
def Near (α : ℝ) (t : ℤ) (a q : ℕ) (z : ℝ) :=
  ∃ k : ℤ, |t*α-(a:ℝ)/q-k| ≤ z

def integers (T : ℕ) := Icc (-(T:ℤ)) (T:ℤ)

theorem integers_mem {T : ℕ} {t : ℤ} : t ∈ integers T ↔ |(t:ℝ)| ≤ T := by
  rw [integers,mem_Icc,abs_le]
  norm_cast

theorem integers_card (T : ℕ) : (integers T).card = 2*T+1 := by
  rw [integers,Int.card_Icc]
  omega

structure Scheme where
  recipe : Recipe
  T : ℕ
  num : ℕ
  den : ℕ
  hd : 0 < den
  hl : den ≤ num
  hu : num ≤ 2*den

namespace Scheme

variable (s : Scheme) {A : Law} {f : ℕ → ℕ} {a q : ℕ} {j k : ℤ}

def exponent := (s.num:ℝ)/s.den
def radius (q : ℕ) := (q:ℝ)^(-s.exponent)
def pop := (2*s.T+1)*(2*(s.T+3)+1)
def items (q : ℕ) := s.recipe.cap q ×ˢ (integers s.T ×ˢ integers (s.T+3))

def center (q : ℕ) (i : ℕ × ℤ × ℤ) : ℝ := ((i.1:ℝ)/q+i.2.2)/i.2.1

def ticket (q : ℕ) : Ticket where
  depth := (s.T+1)*q
  test := fun u => decide (∃ i ∈ s.items q, i.2.1 ≠ 0 ∧
    |((i.2.1:ℚ)*u - (i.1:ℚ)/q - i.2.2)/2|^s.den * (q:ℚ)^s.num ≤ 1)

theorem exp_bounds : 1 ≤ s.exponent ∧ s.exponent ≤ 2 := by
  have hd : 0 < (s.den:ℝ) := by exact_mod_cast s.hd
  rw [exponent,le_div_iff₀ hd,div_le_iff₀ hd,one_mul]
  exact ⟨by exact_mod_cast s.hl,by exact_mod_cast s.hu⟩

theorem radius_pos (hq : 0 < q) : 0 < s.radius q := by
  unfold radius
  positivity

theorem radius_bounds (hq : 0 < q) :
    1/(q:ℝ)^2 ≤ s.radius q ∧ s.radius q ≤ 1 := by
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
  rw [radius,Real.rpow_neg (by positivity),← one_div]
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hp s.exp_bounds.2
  · exact one_div_le_one_div_of_le zero_lt_one (Real.one_le_rpow hp (by linarith [s.exp_bounds.1]))
      |>.trans (by norm_num)

theorem rational_test (hq : 0 < q) (u : ℚ) (i : ℕ × ℤ × ℤ) :
    |((i.2.1:ℚ)*u - (i.1:ℚ)/q - i.2.2)/2|^s.den * (q:ℚ)^s.num ≤ 1 ↔
    |(i.2.1:ℝ)*(u:ℝ) - (i.1:ℝ)/q - i.2.2| ≤ 2*s.radius q := by
  rw [← Rat.cast_le (K:=ℝ)]
  push_cast
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
    ← le_inv_frac (by positivity) (by positivity) s.hd s.num,
    div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm _ (2:ℝ)]
  rfl

theorem hit_iff (hq : 0 < q) :
    Hit f (s.ticket q) ↔
      ∃ i ∈ s.items q, i.2.1 ≠ 0 ∧
        |(i.2.1:ℝ)*(rat f ((s.T+1)*q):ℝ) - (i.1:ℝ)/q - i.2.2| ≤ 2*s.radius q := by
  simp only [Hit,ticket,decide_eq_true_eq,s.rational_test hq]

theorem approx (hf : A.Valid f) (hq : 0 < q) (hj : j ∈ integers s.T) :
    |(j:ℝ)*value f - j*(rat f ((s.T+1)*q):ℝ)| ≤ s.radius q := by
  let n := (s.T+1)*q
  have ht : ((s.T:ℝ)+1)*q ≤ (rat f n).den := by exact_mod_cast hf.den_lower n
  have hp : (0:ℝ) < q := by positivity
  have hr := (show (0:ℝ)<((s.T:ℝ)+1)*q by positivity).trans_le ht
  rw [← mul_sub,abs_mul]
  refine (mul_le_mul (integers_mem.mp hj) (hf.approx n) (abs_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (s.radius_bounds hq).1
  have hx : (s.T:ℝ) ≤ ((s.T:ℝ)+1)^2 := by nlinarith
  have hy := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow] at hy
  have hm := (mul_le_mul_of_nonneg_right hx (sq_nonneg (q:ℝ))).trans hy
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hm

theorem cover (hf : A.Valid f) (hq : 0 < q) (h : Hit f (s.ticket q)) :
    ∃ i ∈ s.items q, |value f-center q i| ≤ 3*s.radius q := by
  obtain ⟨⟨a,j,k⟩,hi,hj,hb⟩ := (s.hit_iff hq).mp h
  obtain ⟨_,hh⟩ := mem_product.mp hi
  have ht := s.approx hf hq (mem_product.mp hh).1
  change j ≠ 0 at hj
  have hu : 1 ≤ |(j:ℝ)| := by exact_mod_cast (show 1 ≤ |j| by rw [le_abs]; omega)
  have hp : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  refine ⟨(a,j,k),hi,?_⟩
  refine (le_mul_of_one_le_left (abs_nonneg _) hu).trans ?_
  change |(j:ℝ)| * |value f - ((a:ℝ)/q+k)/j| ≤ _
  rw [← abs_mul,mul_sub,mul_div_cancel₀ _ hp,abs_le]
  dsimp only at hb ht
  rw [abs_le] at hb ht
  constructor <;> linarith

theorem detected (hf : A.Valid f) (hq : 0 < q) (hj : j ∈ integers s.T) (hj' : j ≠ 0)
    (ha : a ∈ s.recipe.cap q) (h : Near (value f) j a q (s.radius q)) :
    Hit f (s.ticket q) := by
  obtain ⟨k,hk⟩ := h
  have hp : (0:ℝ) < q := by positivity
  have hu : (a:ℝ)/q < 1 := (div_lt_one hp).mpr (by
    exact_mod_cast (mem_range.mp (mem_filter.mp (s.recipe.reps ha)).1))
  have hv : 0 ≤ (a:ℝ)/q := by positivity
  have ht := s.approx hf hq hj
  have hr := (s.radius_bounds hq).2
  have hu' : value f ∈ Set.Icc (0:ℝ) 1 := by
    have hl : value f ∈ closedCell start := hf.inside 0
    obtain ⟨x,hx,he⟩ := hl
    rw [← he]
    simpa [chart,start] using hx
  have hr' : |(j:ℝ)*value f| ≤ s.T := by
    rw [abs_mul,abs_of_nonneg hu'.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu'.2).trans (integers_mem.mp hj)
  rw [abs_le] at hk ht hr'
  have hb : k ∈ integers (s.T+3) := by
    rw [integers_mem,abs_le]
    push_cast
    constructor <;> linarith
  apply (s.hit_iff hq).mpr
  refine ⟨(a,j,k),mem_product.mpr ⟨ha,mem_product.mpr ⟨hj,hb⟩⟩,hj',?_⟩
  dsimp only
  rw [abs_le]
  constructor <;> linarith

theorem risk {ξ : ℝ} {K : ℕ} (hd : A.Density ξ K) (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (hK : 1 ≤ K) (hq : 0 < q) :
    (A.Cost (s.ticket q):ℝ) ≤ ((12*K*s.pop:ℕ):ℝ)*(q:ℝ)^(s.recipe.p.c-s.exponent*ξ) := by
  have hp : (0:ℝ) < q := by positivity
  have hr := s.radius_pos hq
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hi := hd.risk hξ hξ' hk (s.ticket q) (s.items q) (center q)
    (show 0 < 3*s.radius q by positivity) (fun _ hf h => s.cover hf hq h)
  have hh : ((s.items q).card:ℝ) ≤ (q:ℝ)^s.recipe.p.c * s.pop := by
    rw [items,card_product,card_product,integers_card,integers_card,pop,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (s.recipe.count hq) (by positivity)
  have hg : (3*s.radius q)^ξ ≤ 3*(q:ℝ)^((-s.exponent)*ξ) := by
    rw [Real.mul_rpow (by norm_num) hr.le,Real.rpow_mul hp.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) hξ') (by positivity)
  refine hi.trans ?_
  calc
    _ ≤ ((q:ℝ)^s.recipe.p.c * s.pop) * (4*K*(3*(q:ℝ)^((-s.exponent)*ξ))) := by gcongr
    _ = _ := by
      push_cast
      rw [neg_mul,Real.rpow_sub hp,Real.rpow_neg hp.le]
      ring

end Scheme

end BeyondBox.ApproxPath
