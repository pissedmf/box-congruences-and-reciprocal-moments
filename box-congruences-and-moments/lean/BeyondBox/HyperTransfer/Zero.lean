module

public import BeyondBox.Hyperbola.Mass
public import BeyondBox.HyperTransfer.Scales

/-!
# The zero residue in a positive rectangle
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.HyperTransfer

open scoped Topology

open Hyperbola BeyondBox.HyperTranslate
open Size (multiple_count)
open Sieve (multiples)

variable {q : ℕ} {a : ℤ} {X Y : ℝ}

/-- An origin box incurs no endpoint loss when the residue is zero. -/
theorem zero_estimate (hq : 0 < q) (ha : IsCoprime a (q:ℤ))
    (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    count a 0 q 0 X 0 Y ≤ X*Y/q*q.divisors.card := by
  rw [count,Hyperbola.box,domain,strip_zero,strip_zero,← sum_boole,sum_product]
  have hl (u : ℕ) :
      ∑ v ∈ Size.segmentN ⌊Y⌋₊, (if congr a 0 q (u,v) then (1:ℝ) else 0) ≤ Y*Hyperbola.row q u := by
    have he : (Size.segmentN ⌊Y⌋₊).filter (fun v => congr a 0 q (u,v)) =
        multiples (Size.segmentN ⌊Y⌋₊) (q/q.gcd u) := by
      ext v
      have h₀ : (q:ℤ) ∣ a*u*(0:ℤ)-0 := by simp
      simp only [mem_filter,multiples,period hq ha h₀,zero_sub,dvd_neg,Int.natCast_dvd_natCast]
    rw [sum_boole,he,multiple_count]
    refine (Arc.cut hy (quotient_pos hq (Nat.gcd_dvd_left q u))).1.trans_eq ?_
    rw [Nat.cast_div_charZero (Nat.gcd_dvd_left q u),Hyperbola.row,
      div_div_eq_mul_div,mul_div_assoc]
  refine (sum_le_sum fun i _ => hl i).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (prefix_mass hq hx) hy).trans ?_
  rw [← mul_assoc,show Y*(X/q) = X*Y/q by ring]
  exact mul_le_mul_of_nonneg_left (Endpoint.gle _) (by positivity)

/-- A uniform pointwise majorant that also applies to all smaller positive integers. -/
theorem divisor_small {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ m : ℕ, 0 < m → (m:ℝ) ≤ x →
      (m.divisors.card:ℝ) ≤ x^δ := by
  let η := min 1 (δ/2)
  have he : 0 < η := lt_min zero_lt_one (half_pos hd)
  have he' : 0 < δ-η := by
    have : η ≤ δ/2 := min_le_right _ _
    linarith
  filter_upwards [(tendsto_rpow_atTop he').eventually
    (eventually_ge_atTop (Tail.cost η)),eventually_gt_atTop 0] with x hx hp
  intro m hm hu
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hi := Tail.pointwise hm he (show η ≤ 1 from min_le_left _ _)
  rw [mul_comm η,← rpow_def_of_pos hm'] at hi
  refine hi.trans ((mul_le_mul hx (rpow_le_rpow hm'.le hu he.le)
    (by positivity) (by positivity)).trans_eq ?_)
  rw [← rpow_add hp,sub_add_cancel]

theorem divisor_ratio {q : ℕ → ℕ} {X : ℕ → ℝ} {c : ℝ}
    (hq : Tendsto q atTop atTop) (hc : 0 < c)
    (hx : ∀ᶠ n in atTop, 0 < X n)
    (hs : Tendsto (fun n => log (X n) / log (q n)) atTop (𝓝 c)) :
    Tendsto (fun n => ((q n).divisors.card : ℝ) / X n) atTop (𝓝 0) := by
  have he : 0 < c/4 := by positivity
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_rpow_neg_atTop he).comp ht) ?_ ?_
  · exact hx.mono fun n hn => div_nonneg (Nat.cast_nonneg _) hn.le
  filter_upwards [hx,ht.eventually (divisor_small he),hq.eventually (eventually_gt_atTop 0),
    scale_lower hq hs hx (half_lt_self hc)] with n hn hh hp hl
  have hq' : 0 < (q n : ℝ) := by exact_mod_cast hp
  refine ((div_le_div_of_nonneg_right (hh _ hp le_rfl) hn.le).trans
    (div_le_div_of_nonneg_left (rpow_pos_of_pos hq' _).le (rpow_pos_of_pos hq' _) hl.le)).trans_eq ?_
  change (q n:ℝ)^(c/4) / (q n:ℝ)^(c/2) = (q n:ℝ)^(-(c/4))
  rw [← rpow_sub hq',show c/4-c/2 = -(c/4) by ring]

/-- The all-zero product class is negligible because the residue interval grows. -/
theorem zero_small {q : ℕ → ℕ} {a : ℕ → ℤ} {A B σ b : ℝ} (h : Admissible σ b)
    (hq : Tendsto q atTop atTop) (hb : logScale q id b)
    (ha : ∀ᶠ n in atTop, IsCoprime (a n) (q n : ℤ)) (hA : 0 < A) (hB : 0 < B) :
    Tendsto (fun n => count (a n) 0 (q n) 0 (A*n) 0 (B*n) *
      (n : ℝ)^σ / (n:ℝ)^2) atTop (𝓝 0) := by
  have ht := divisor_ratio hq h.cp (radius_pos hq zero_lt_one)
    (radius_scale hq hb zero_lt_one)
  have hu := ht.const_mul (A*B)
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => by unfold count; positivity) ?_
  filter_upwards [ha,hq.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0]
    with n hc hn hp
  have hi := zero_estimate hn hc (by positivity : 0 ≤ A*n) (by positivity : 0 ≤ B*n)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi
    (by positivity)) (by positivity)).trans_eq ?_
  unfold radius
  field_simp

end BeyondBox.HyperTransfer

/-! ## Exact rational residue intervals -/

open Finset Real Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.HyperTransfer

open scoped Topology

open Hyperbola Limit

def near (α σ s : ℝ) (n w : ℕ) : Prop :=
  ∃ z : ℤ, |α*w-z| ≤ s / (n : ℝ)^σ

def rectangle (α σ s A B : ℝ) (n : ℕ) : ℝ :=
  (rect (near α σ s n) n A B).card

def value (α σ s : ℝ) (n : ℕ) : ℝ :=
  ((pairs (near α σ s n) n).card : ℝ) * (n:ℝ)^σ / (n:ℝ)^2

theorem near_closed (α σ s : ℝ) (n : ℕ) :
    near α σ s n = closed α (-(s/(n:ℝ)^σ)) (2*s/(n:ℝ)^σ) := by
  funext w
  simp only [near,closed,Set.mem_Icc,abs_le,
    show -(s/(n:ℝ)^σ)+2*s/(n:ℝ)^σ = s/(n:ℝ)^σ by ring]

theorem signed_interval (K : ℕ) (f : ℤ → ℝ) :
    ∑ j ∈ Icc (-(K:ℤ)) (K:ℤ), f j =
      f 0 + (∑ i ∈ Size.segmentN K, f i) + ∑ i ∈ Size.segmentN K, f (-(i:ℤ)) := by
  induction K with
  | zero => simp [Size.segmentN]
  | succ K ih =>
    have h₁ : Icc (-(K.succ:ℤ)) (K.succ:ℤ) =
        insert (-(K.succ:ℤ)) (insert (K.succ:ℤ) (Icc (-(K:ℤ)) (K:ℤ))) := by
      ext j
      simp only [mem_Icc,mem_insert]
      omega
    have h₂ : Size.segmentN K.succ = insert K.succ (Size.segmentN K) := by
      ext j
      simp only [Size.segmentN,mem_Icc,mem_insert]
      omega
    have h₃ : K.succ ∉ Size.segmentN K := by simp [Size.segmentN]
    rw [h₁,sum_insert (by simp only [mem_insert,mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega),ih,h₂,sum_insert h₃,sum_insert h₃]
    ring

def oneSide (a : ℤ) (q K : ℕ) (X Y : ℝ) :=
  ∑ i ∈ Size.segmentN K, count a i q 0 X 0 Y

theorem oneSide_floor (a : ℤ) (q K : ℕ) (X Y : ℝ) :
    oneSide a q K X Y = ∑ i ∈ Size.segmentN K, count a i q 0 ⌊X⌋₊ 0 ⌊Y⌋₊ := by
  simp only [oneSide,count,Hyperbola.box,domain,Hyperbola.strip,Nat.floor_natCast]

theorem negative_count (a j : ℤ) (q : ℕ) (X Y : ℝ) :
    count a (-j) q 0 X 0 Y = count (-a) j q 0 X 0 Y := by
  have he : congr a (-j) q = congr (-a) j q := by
    funext p
    apply propext
    unfold Hyperbola.congr
    rw [show -a*p.1*p.2-j = -(a*p.1*p.2- -j) by ring,dvd_neg]
  rw [count,count,Hyperbola.box,Hyperbola.box,he]

theorem rational_identity (r : ℚ) (σ s A B : ℝ) (n : ℕ) (hs : 0 < s)
    (hx : 0 < (n : ℝ)^σ) (ht : 2*s < (n:ℝ)^σ) :
    rectangle r σ s A B n =
      count r.num 0 r.den 0 (A*n) 0 (B*n) +
      oneSide r.num r.den ⌊s*r.den/(n:ℝ)^σ⌋₊ (A*n) (B*n) +
      oneSide (-r.num) r.den ⌊s*r.den/(n:ℝ)^σ⌋₊ (A*n) (B*n) := by
  set X := (n : ℝ)^σ
  have h₁ :
      rectangle r σ s A B n =
        ∑ k ∈ Restricted.residues r s X, count r.num k r.den 0 (A*n) 0 (B*n) := by
    rw [rectangle,near_closed,rect,← sum_boole]
    simp only [count,Hyperbola.box,domain,strip_zero,← sum_boole]
    rw [sum_comm (s:=Restricted.residues r s X)]
    refine sum_congr rfl ?_
    rintro ⟨u,v⟩ _
    rw [← Restricted.once r (u*v) hx ht]
    refine sum_congr rfl fun k _ => ?_
    have he : Restricted.congruent r (u*v) k ↔ congr r.num k r.den (u,v) := by
      rw [Restricted.congruent,Int.modEq_iff_dvd,Nat.cast_mul,← mul_assoc]
      exact dvd_sub_comm
    simp only [he]
  have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hf : ((⌊s*r.den/X⌋₊ : ℕ) : ℤ) = ⌊s*r.den/X⌋ :=
    Int.natCast_floor_eq_floor (by positivity)
  rw [h₁,Restricted.residues,← hf,signed_interval]
  simp only [oneSide,negative_count]

end BeyondBox.HyperTransfer
