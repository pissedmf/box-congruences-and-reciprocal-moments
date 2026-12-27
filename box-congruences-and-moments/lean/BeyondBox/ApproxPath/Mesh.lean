module

public import BeyondBox.MultiplierMoment.Initial
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A logarithmic grid of integer initial lengths
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.MultiplierMoment
open scoped Classical

namespace BeyondBox.ApproxPath

/-- The tested positive lengths between a real lower limit and an integer upper limit. -/
def band (X : ℕ) (H : ℝ) := (Icc 1 X).filter (fun n : ℕ => H ≤ (n:ℝ))

variable {x y X : ℕ} {v H : ℝ}

theorem band_mem : x ∈ band X H ↔ 0 < x ∧ x ≤ X ∧ H ≤ x := by
  simp only [band,mem_filter,mem_Icc,and_assoc]
  rfl

def code (v : ℝ) (n : ℕ) := ⌊100*log n/v⌋₊

theorem code_mono (hv : 0 < v) (hx : 0 < x) (hy : x ≤ y) : code v x ≤ code v y := by
  unfold code
  apply Nat.floor_mono
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by exact_mod_cast hy)) (by norm_num)) hv.le

theorem code_ratio (hv : 0 < v) (hv' : v ≤ 1) (hx : 0 < x) (hy : x ≤ y)
    (h : code v x = code v y) : (y:ℝ) ≤ (1+v/20)*x := by
  have hp : 0 < (x:ℝ) := by positivity
  have hq : 0 < (y:ℝ) := hp.trans_le (by exact_mod_cast hy)
  have ht : 0 ≤ log x := log_nonneg (by exact_mod_cast hx)
  have h₁ : (code v x : ℝ) ≤ 100*log x/v := Nat.floor_le (by positivity)
  have h₂ : 100*log y/v < (code v y : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [← h] at h₂
  have h₃ : 100*(log y - log x) ≤ v := by
    rw [le_div_iff₀ hv] at h₁
    rw [div_lt_iff₀ hv] at h₂
    linarith
  have h₄ := log_le_sub_one_of_pos (div_pos hp hq)
  rw [log_div hp.ne' hq.ne'] at h₄
  have h₅ : 100*(1-(x:ℝ)/y) ≤ v := by linarith
  have h₆ := mul_le_mul_of_nonneg_right h₅ hq.le
  rw [mul_assoc,sub_mul,div_mul_cancel₀ _ hq.ne'] at h₆
  have h₇ : (y:ℝ) ≤ 2*x := by linarith [mul_le_mul_of_nonneg_right hv' hq.le]
  linarith [mul_le_mul_of_nonneg_left h₇ hv.le,mul_pos hv hp]

def cell (X : ℕ) (H v : ℝ) (i : ℕ) := (band X H).filter (fun x => code v x = i)

def ends (s : Finset ℕ) : Finset ℕ :=
  if h : s.Nonempty then {s.min' h,s.max' h} else ∅

def mesh (X : ℕ) (H v : ℝ) :=
  (range (code v X + 1)).biUnion (fun i => ends (cell X H v i))

theorem ends_subset (s : Finset ℕ) : ends s ⊆ s := by
  rw [ends]
  split
  · rename_i h
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨min'_mem _ h,max'_mem _ h⟩
  exact empty_subset _

theorem ends_card (s : Finset ℕ) : (ends s).card ≤ 2 := by
  rw [ends]
  split
  · exact (card_insert_le _ _).trans (by simp)
  simp

theorem mesh_subset (X : ℕ) (H v : ℝ) : mesh X H v ⊆ band X H := by
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp (ends_subset _ hi)).1

theorem mesh_card (hv : 0 < v) (hX : 0 < X) (H : ℝ) :
    ((mesh X H v).card : ℝ) ≤ 2 * (100*log X/v + 1) := by
  have h₁ : (mesh X H v).card ≤ (code v X+1)*2 := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ range (code v X + 1), 2 := sum_le_sum fun i _ => ends_card _
      _ = _ := by simp
  have h₂ : 0 ≤ log X := log_nonneg (by exact_mod_cast hX)
  have h₃ : (code v X:ℝ) ≤ 100*log X/v := Nat.floor_le (by positivity)
  have h₄ : ((mesh X H v).card:ℝ) ≤ ((code v X:ℝ)+1)*2 := by exact_mod_cast h₁
  linarith

theorem bracket (hv : 0 < v) (hv' : v ≤ 1) (hx : x ∈ band X H) :
    ∃ lo ∈ mesh X H v, ∃ hi ∈ mesh X H v, lo ≤ x ∧ x ≤ hi ∧
      (hi:ℝ) ≤ (1+v/20)*lo := by
  let i := code v x
  let s := cell X H v i
  have hs : x ∈ s := mem_filter.mpr ⟨hx,rfl⟩
  have hh : s.Nonempty := ⟨x,hs⟩
  obtain ⟨hp,hu,_⟩ := band_mem.mp hx
  have hi : i ∈ range (code v X+1) := mem_range.mpr (Nat.lt_succ_of_le (code_mono hv hp hu))
  have ha := min'_mem s hh
  have hb := max'_mem s hh
  refine ⟨s.min' hh,mem_biUnion.mpr ⟨i,hi,?_⟩,s.max' hh,mem_biUnion.mpr ⟨i,hi,?_⟩,
    min'_le _ _ hs,le_max' _ _ hs,?_⟩
  · change s.min' hh ∈ ends s
    simp [ends,hh]
  · change s.max' hh ∈ ends s
    simp [ends,hh]
  · obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
    have h₃ := (mem_filter.mp hb).2
    exact code_ratio hv hv' (band_mem.mp h₁).1 (min'_le _ _ hb) (h₂.trans h₃.symm)

/-- In three coordinates the predicted main terms vary by at most a quarter
of the target tolerance. -/
theorem cubed (hv : 0 < v) (hv' : v ≤ 1) : (1+v/20)^3 ≤ 1+v/4 := by
  have h₂ : v^2 ≤ v := by nlinarith
  have h₃ : v^3 ≤ v := by nlinarith [mul_le_mul_of_nonneg_right h₂ hv.le]
  linarith

theorem F_mono {l m n x y z q : ℕ} {a : ℤ} (hl : l ≤ x) (hm : m ≤ y) (hn : n ≤ z) :
    F q a (initial l) (initial m) (initial n) ≤ F q a (initial x) (initial y) (initial z) := by
  apply card_le_card
  refine filter_subset_filter _ (product_subset_product ?_ (product_subset_product ?_ ?_))
  all_goals intro u hu; rw [mem_initial] at hu ⊢; omega

theorem D_compare {l m n x y z q : ℕ} (hv : 0 < v) (hv' : v ≤ 1)
    (hl : (x:ℝ) ≤ (1+v/20)*l) (hm : (y:ℝ) ≤ (1+v/20)*m)
    (hn : (z:ℝ) ≤ (1+v/20)*n) :
    D q x y z ≤ (1+v/4)*D q l m n := by
  unfold D
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ((1+v/20)*l) * ((1+v/20)*m) * ((1+v/20)*n) := by gcongr
    _ = (1+v/20)^3 * ((l:ℝ)*m*n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (cubed hv hv') (by positivity)

def error (q : ℕ) (a : ℤ) (x y z : ℕ) :=
  (F q a (initial x) (initial y) (initial z) : ℝ) - D q x y z

theorem interpolate {X q : ℕ} {a : ℤ} {L H : ℝ}
    (hv : 0 < v) (hv' : v ≤ 1)
    (h : ∀ x ∈ mesh X H v, ∀ y ∈ mesh X H v, ∀ z ∈ mesh X L v,
      |error q a x y z| ≤ v/2*D q x y z)
    {x y z : ℕ} (hx : x ∈ band X H) (hy : y ∈ band X H) (hz : z ∈ band X L) :
    |error q a x y z| ≤ v*D q x y z := by
  obtain ⟨l,hl,l',hl',h₁,h₁',c₁⟩ := bracket hv hv' hx
  obtain ⟨m,hm,m',hm',h₂,h₂',c₂⟩ := bracket hv hv' hy
  obtain ⟨n,hn,n',hn',h₃,h₃',c₃⟩ := bracket hv hv' hz
  have hlow := (abs_le.mp (h _ hl _ hm _ hn)).1
  have hhigh := (abs_le.mp (h _ hl' _ hm' _ hn')).2
  have dlow := D_compare (q:=q) hv hv' ((Nat.cast_le.mpr h₁').trans c₁)
    ((Nat.cast_le.mpr h₂').trans c₂) ((Nat.cast_le.mpr h₃').trans c₃)
  have dhigh := D_compare (q:=q) hv hv'
    (c₁.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₁) (by positivity)))
    (c₂.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₂) (by positivity)))
    (c₃.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₃) (by positivity)))
  have hp : 0 ≤ D q x y z := by unfold D; positivity
  have hp' : 0 ≤ D q l m n := by unfold D; positivity
  rw [abs_le]
  unfold error at hlow hhigh ⊢
  constructor
  · have hf : (F q a (initial l) (initial m) (initial n):ℝ) ≤
        F q a (initial x) (initial y) (initial z) := Nat.cast_le.mpr (F_mono h₁ h₂ h₃)
    have ha := mul_le_mul_of_nonneg_left dlow (show 0 ≤ 1-v by linarith)
    have hb := mul_le_mul_of_nonneg_right
      (show (1-v)*(1+v/4) ≤ 1-v/2 by nlinarith) hp'
    linarith only [hlow,hf,ha,hb]
  · have hf : (F q a (initial x) (initial y) (initial z):ℝ) ≤
        F q a (initial l') (initial m') (initial n') := Nat.cast_le.mpr (F_mono h₁' h₂' h₃')
    have ha := mul_le_mul_of_nonneg_left dhigh (show 0 ≤ 1+v/2 by positivity)
    have hb := mul_le_mul_of_nonneg_right
      (show (1+v/2)*(1+v/4) ≤ 1+v by nlinarith) hp
    linarith only [hhigh,hf,ha,hb]

end BeyondBox.ApproxPath
