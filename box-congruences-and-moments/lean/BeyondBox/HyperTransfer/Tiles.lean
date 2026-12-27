module

public import BeyondBox.HyperTranslate.Interface

/-!
# Tiling arbitrary rectangles by translated squares
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.HyperTransfer

open scoped Topology

open BeyondBox.HyperTranslate Hyperbola

def window (f : ℕ → ℕ → ℝ) (x y U V : ℕ) : ℝ :=
  ∑ i ∈ Ioc x (x+U), ∑ j ∈ Ioc y (y+V), f i j

def hit (a h : ℤ) (q i j : ℕ) : ℝ :=
  if congr a h q (i,j) then 1 else 0

def covered (a : ℤ) (q K i j : ℕ) : ℝ := ∑ h ∈ Size.segmentN K, hit a h q i j

theorem hit_nn (a h : ℤ) (q i j : ℕ) : 0 ≤ hit a h q i j :=
  ite_nonneg zero_le_one le_rfl

theorem covered_nn (a : ℤ) (q K i j : ℕ) : 0 ≤ covered a q K i j :=
  sum_nonneg fun _ _ => hit_nn _ _ _ _ _

theorem hit_sum (a h : ℤ) (q x y U V : ℕ) :
    window (hit a h q) x y U V =
      count a h q x (x + (U : ℝ)) y (y + (V : ℝ)) := by
  rw [count,Hyperbola.box,domain,← sum_boole,sum_product]
  simp only [window,hit,Hyperbola.strip,← Nat.cast_add,Nat.floor_natCast]

theorem covered_sum (a : ℤ) (q U V K x y : ℕ) :
    window (covered a q K) x y U V = rectSum a q U V K x y := by
  unfold rectSum
  simp_rw [← hit_sum]
  unfold window covered
  rw [sum_comm (s:=Size.segmentN K)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem covered_origin (a : ℤ) (q U V K : ℕ) :
    window (covered a q K) 0 0 U V =
      ∑ h ∈ Size.segmentN K, count a h q 0 U 0 V := by
  simp only [covered_sum,rectSum,Nat.cast_zero,zero_add]

variable {f : ℕ → ℕ → ℝ} {M N L : ℕ} {D E : ℝ}

theorem tiled (F : ℕ → ℝ) (L p : ℕ) :
    ∑ i ∈ Ioc 0 (p*L), F i =
      ∑ j ∈ range p, ∑ i ∈ Ioc (j*L) (j*L+L), F i := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ,← ih,Nat.succ_mul,
      ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le (p*L)) (Nat.le_add_right (p*L) L),
      sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]

theorem tiled_window (f : ℕ → ℕ → ℝ) (L p t : ℕ) :
    window f 0 0 (p*L) (t*L) =
      ∑ x ∈ range p, ∑ y ∈ range t, window f (x*L) (y*L) L L := by
  simp only [window,zero_add]
  rw [tiled]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s:=range t)]
  exact sum_congr rfl fun i _ => tiled (f i) L t

theorem window_le (hf : ∀ i j, 0 ≤ f i j) {m n : ℕ}
    (hm : m ≤ M) (hn : n ≤ N) :
    window f 0 0 m n ≤ window f 0 0 M N := by
  simp only [window,zero_add]
  refine (sum_le_sum (s:=Ioc 0 m) (g:=fun i => ∑ j ∈ Ioc 0 N, f i j)
    fun i _ => sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl hn)
      fun j _ _ => hf i j).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl hm)
    fun i _ _ => sum_nonneg fun j _ => hf i j

theorem tile_estimate
    (hs : ∀ x y, |window f x y L L - D*L^2| ≤ E*L^2)
    (p t : ℕ) :
    |window f 0 0 (p*L) (t*L) - D*(p*L:ℕ)*(t*L:ℕ)| ≤ E*(p*L:ℕ)*(t*L:ℕ) := by
  have hi : |∑ x ∈ range p, ∑ y ∈ range t,
      (window f (x*L) (y*L) L L - D*L^2)| ≤
      ∑ _ ∈ range p, ∑ _ ∈ range t, E*L^2 := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => hs _ _)
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hi
  rw [tiled_window,Nat.cast_mul,Nat.cast_mul]
  rw [show D*((p:ℝ)*L)*((t:ℝ)*L) = p*(t*(D*(L:ℝ)^2)) by ring,
    show E*((p:ℝ)*L)*((t:ℝ)*L) = p*(t*(E*(L:ℝ)^2)) by ring]
  exact hi

theorem tile_lengths (hL : 0 < L) {M : ℝ} (hM : 0 ≤ M) :
    ∃ p : ℕ, p*L ≤ ⌊M⌋₊ ∧ ⌊M⌋₊ ≤ (p+1)*L ∧
      ((p*L:ℕ):ℝ) ≤ M ∧ M ≤ ((p*L:ℕ):ℝ) + L ∧ (((p+1)*L:ℕ):ℝ) ≤ M + L := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast hL
  let p := ⌊M/L⌋₊
  have hi : (p : ℝ)*L ≤ M := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hj : M < ((p:ℝ)+1)*L := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  refine ⟨p,Nat.le_floor (by rwa [Nat.cast_mul]),?_,by rwa [Nat.cast_mul],?_,?_⟩
  · exact_mod_cast (Nat.floor_le hM).trans hj.le
  · rw [Nat.cast_mul]
    linarith
  · push_cast
    linarith

/-- Uniform square errors lead to an explicit boundary term on rectangles.
The sides can be real, which permits rounding after dilation. -/
theorem rectangle_error (hf : ∀ i j, 0 ≤ f i j)
    (hs : ∀ x y, |window f x y L L - D*L^2| ≤ E*L^2)
    (hd : 0 ≤ D) (he : 0 ≤ E) (hL : 0 < L) {U V : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V) :
    |window f 0 0 ⌊U⌋₊ ⌊V⌋₊ - D*U*V| ≤ E*U*V + (D+E)*L*(U+V+L) := by
  obtain ⟨p,hp,hp',hp₁,hp₂,hp₃⟩ := tile_lengths hL hu
  obtain ⟨t,ht,ht',ht₁,ht₂,ht₃⟩ := tile_lengths hL hv
  have hh := (abs_le.mp (tile_estimate hs p t)).1
  have hi := (abs_le.mp (tile_estimate hs (p+1) (t+1))).2
  have hj := window_le hf hp ht
  have hk := window_le hf hp' ht'
  have low : U*V ≤ ((p*L:ℕ):ℝ)*(t*L:ℕ) + L*(U+V+L) := by
    have h₁ := mul_le_mul hp₂ ht₂ hv (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (add_le_add hp₁ ht₁) (Nat.cast_nonneg (α:=ℝ) L)
    linarith
  have h₃ := mul_le_mul_of_nonneg_left low hd
  have h₄ := mul_le_mul_of_nonneg_left
    (mul_le_mul hp₁ ht₁ (Nat.cast_nonneg _) hu) he
  have h₅ := mul_le_mul_of_nonneg_left
    (mul_le_mul hp₃ ht₃ (Nat.cast_nonneg _) (by positivity)) (add_nonneg hd he)
  rw [abs_le]
  constructor
  · linarith only [hh,hj,h₃,h₄,show 0 ≤ E*L*(U+V+L) by positivity]
  linarith only [hi,hk,h₅]

/-- A relative bound that remains useful when the nominal density is tiny. -/
theorem relative_tile (hf : ∀ i j, 0 ≤ f i j) {η : ℝ}
    (hs : ∀ x y, |window f x y L L - D*L^2| ≤ η*E*L^2)
    (hd : 0 ≤ D) (hd' : D ≤ E) (he : 0 ≤ η) (he' : η ≤ 1)
    (hL : 0 < L) {U V : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hl : (L:ℝ) ≤ η*U) (hr : (L:ℝ) ≤ η*V) :
    |window f 0 0 ⌊U⌋₊ ⌊V⌋₊ - D*U*V| ≤ 7*η*E*U*V := by
  have hp := hd.trans hd'
  refine (rectangle_error hf hs hd (mul_nonneg he hp) hL hu hv).trans ?_
  have he₂ : D+η*E ≤ 2*E := by linarith [mul_le_of_le_one_left hp he']
  have h₁ : (L:ℝ) ≤ V := hr.trans (mul_le_of_le_one_left hv he')
  have h₂ : (L:ℝ)*(U+V+L) ≤ 3*η*U*V := by
    linarith only [mul_le_mul_of_nonneg_left hr hu, mul_le_mul_of_nonneg_right hl hv,
      mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg L)]
  have h₃ := mul_le_mul he₂ h₂ (by positivity) (by positivity)
  linarith only [h₃]

end BeyondBox.HyperTransfer
