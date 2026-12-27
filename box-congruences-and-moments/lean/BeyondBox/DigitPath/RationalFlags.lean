module

public import BeyondBox.DigitPath.Integer
public import BeyondBox.CommonFrequency.Domain

/-!
# An executable rational form of the variance blacklist
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


open BeyondBox.CommonFrequency BeyondBox.Pairs.Targets BeyondBox.Pairs.Size

def rationalV (q : ℕ) [NeZero q] (a : ℕ) (x : Choice) : ℚ :=
  (∑ y : ZMod q, ((∑ i ∈ segmentN x.L,
    ((raw (Ioc x.i (x.i+x.n)) x.R a (y + (i:ZMod q))).card:ℚ) / x.R) -
      (x.n:ℚ)/q*x.L)^2) / q

theorem rationalV_nonneg (q : ℕ) [NeZero q] (a : ℕ) (x : Choice) :
    0 ≤ rationalV q a x :=
  div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

theorem rationalV_cast (q : ℕ) [NeZero q] (a : ℕ) (x : Choice) :
    (rationalV q a x:ℝ) = V q 0 a x := by
  simp [rationalV,V,CommonFrequency.variance,CommonFrequency.window,CommonFrequency.row]

def rationalFlags (q : ℕ) [NeZero q] (H r K : ℕ) : Finset ℕ :=
  (range q).filter fun a => a.Coprime q ∧
    ∃ i ∈ range (H+1), ∃ n ∈ range (H+1), ∃ L ∈ range (H+1), ∃ R ∈ Icc r K,
      i+n ≤ H ∧ (q:ℚ) < rationalV q a ⟨i,n,L,R⟩ ^ 5

theorem rationalFlags_eq (q : ℕ) [NeZero q] (H r K : ℕ) :
    rationalFlags q H r K = flagged q 0 H r K ((q:ℝ)^(0.2:ℝ)) := by
  unfold rationalFlags flagged
  apply filter_congr
  intro a _
  apply and_congr_right
  intro _
  have he (x : Choice) : (q:ℚ) < rationalV q a x ^ 5 ↔
      (q:ℝ)^(0.2:ℝ) < V q 0 a x := by
    rw [fifth_cutoff q _ (rationalV_nonneg _ _ _),rationalV_cast]
  constructor
  · rintro ⟨i,_,n,_,L,hL,R,hR,h,hq⟩
    exact ⟨⟨i,n,L,R⟩,⟨h,Nat.le_of_lt_succ (mem_range.mp hL),mem_Icc.mp hR⟩,(he _).mp hq⟩
  rintro ⟨⟨i,n,L,R⟩,hx,hq⟩
  change i+n ≤ H ∧ L ≤ H ∧ r ≤ R ∧ R ≤ K at hx
  exact ⟨i,mem_range.mpr (by omega),n,mem_range.mpr (by omega),L,mem_range.mpr (by omega),
    R,mem_Icc.mpr hx.2.2,hx.1,(he _).mpr hq⟩

def exactList (q : ℕ) : Finset ℕ :=
  if h : q = 0 then ∅ else
    have : NeZero q := ⟨h⟩
    rationalFlags q (2*integerFloor q 645 1000)
      (integerFloor q 2906 10000) (integerFloor q 2909 10000)

theorem exactList_eq : exactList = blacklist := by
  funext q
  unfold exactList blacklist
  split
  · rfl
  rename_i h
  have hp : 0 < q := Nat.pos_of_ne_zero h
  have ht : integerFloor q 645 1000 = lengthTest q :=
    integerFloor_eq _ _ _ hp (by norm_num) (by norm_num : (0.645:ℝ) ≤ 1) (by norm_num)
  have hu : integerFloor q 2906 10000 = minTest q :=
    integerFloor_eq _ _ _ hp (by norm_num) (by norm_num : (0.2906:ℝ) ≤ 1) (by norm_num)
  have hv : integerFloor q 2909 10000 = maxTest q :=
    integerFloor_eq _ _ _ hp (by norm_num) (by norm_num : (0.2909:ℝ) ≤ 1) (by norm_num)
  simp only [ht,hu,hv,rationalFlags_eq]

end BeyondBox.DigitPath
