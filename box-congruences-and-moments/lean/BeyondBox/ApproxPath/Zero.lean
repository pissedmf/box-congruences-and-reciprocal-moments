module

public import BeyondBox.ApproxPath.Tests
public import BeyondBox.Limit.Block

/-!
# Positive, negative and zero residues in a centered rational interval
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs BeyondBox.Pairs.Limit
open scoped Classical

namespace BeyondBox.ApproxPath

open Size

variable {q x y N : ℕ} {σ ρ : ℝ}

/-- A rectangle at the origin in the positive integer lattice. -/
def initialBox (P : ℕ → Prop) (x y : ℕ) :=
  ((segmentN x) ×ˢ (segmentN y)).filter (fun u => P (u.1*u.2))

/-- Each divisor contributes one rescaled rectangle. -/
def multBox (x y d e : ℕ) :=
  (segmentN (x/d) ×ˢ segmentN (y/e)).image fun p => (d*p.1,e*p.2)

theorem zero_subset (hq : 0 < q) :
    initialBox (q ∣ ·) x y ⊆ q.divisors.biUnion (fun d => multBox x y d (q/d)) := by
  rintro ⟨i,j⟩ h
  simp only [initialBox,mem_filter,mem_product,segmentN,mem_Icc] at h
  obtain ⟨⟨⟨hi,hx⟩,hj,hy⟩,hd⟩ := h
  let d := q.gcd i
  have hp : 0 < d := Nat.gcd_pos_of_pos_left _ hq
  have ha : d ∣ i := Nat.gcd_dvd_right q i
  have hb : d ∣ q := Nat.gcd_dvd_left q i
  have he : q/d ∣ j := by
    apply Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_div_gcd_div_gcd hp)
    apply Nat.dvd_of_mul_dvd_mul_left hp
    rw [Nat.mul_div_cancel' hb,← mul_assoc,Nat.mul_div_cancel' ha]
    exact hd
  have hu : 0 < q/d := Nat.div_pos (Nat.le_of_dvd hq hb) hp
  refine mem_biUnion.mpr ⟨d,Nat.mem_divisors.mpr ⟨hb,hq.ne'⟩,?_⟩
  refine mem_image.mpr ⟨(i/d,j/(q/d)),mem_product.mpr ⟨?_,?_⟩,?_⟩
  · exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hi ha) hp,Nat.div_le_div_right hx⟩
  · exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hj he) hu,Nat.div_le_div_right hy⟩
  · exact Prod.ext (Nat.mul_div_cancel' ha) (Nat.mul_div_cancel' he)

theorem zero_bound (hq : 0 < q) (x y : ℕ) :
    ((initialBox (q ∣ ·) x y).card : ℝ) ≤ q.divisors.card * ((x:ℝ)*y/q) := by
  have hle := (card_le_card (zero_subset (x:=x) (y:=y) hq)).trans card_biUnion_le
  refine (Nat.cast_le.mpr hle).trans ?_
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d hd
  have ha := (Nat.mem_divisors.mp hd).1
  have hb : d*(q/d) = q := Nat.mul_div_cancel' ha
  apply (Nat.cast_le.mpr (card_image_le (s:=segmentN (x/d) ×ˢ segmentN (y/(q/d)))
    (f:=fun p => (d*p.1,(q/d)*p.2)))).trans
  simp only [card_product,segmentN,Nat.card_Icc,Nat.add_sub_cancel]
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (show x / d * (y / (q / d)) * q ≤ x*y from by
    calc
      _ = x / d * d * (y / (q / d) * (q / d)) := by
        conv => lhs; rhs; rw [← hb]
        ring
      _ ≤ _ := Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _))

def zeroCost (σ ρ : ℝ) := 4 * Tail.cost (ρ/(σ+2*ρ))

theorem zeroCost_pos (σ ρ : ℝ) : 0 < zeroCost σ ρ := by
  unfold zeroCost Tail.cost
  positivity

theorem divisor_decay (hσ : 0 < σ) (hρ : 0 < ρ) (hn : 0 < N) (hq : 0 < q)
    (hd : (N:ℝ)^(σ+2*ρ) ≤ q) :
    (q.divisors.card:ℝ) / q ≤ Tail.cost (ρ/(σ+2*ρ)) * (N:ℝ)^(-σ-ρ) := by
  let e := ρ/(σ+2*ρ)
  have he : 0 < e := by unfold e; positivity
  have hu : e ≤ 1 := by rw [show e = ρ/(σ+2*ρ) from rfl,div_le_iff₀ (by positivity)]; linarith
  have ht := Tail.pointwise hq he hu
  have hq' : 0 < (q:ℝ) := by positivity
  have hN : 0 < (N:ℝ) := by positivity
  rw [mul_comm e,← Real.rpow_def_of_pos hq'] at ht
  refine (div_le_div_of_nonneg_right ht hq'.le).trans ?_
  rw [mul_div_assoc,← Real.rpow_sub_one hq'.ne']
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ Tail.cost e by unfold Tail.cost; positivity)
  calc
    _ ≤ ((N:ℝ)^(σ+2*ρ))^(e-1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hd (by linarith)
    _ = _ := by
      rw [← Real.rpow_mul hN.le]
      congr 1
      unfold e
      field_simp
      ring

theorem zero_saving (hσ : 0 < σ) (hρ : 0 < ρ) (hn : 0 < N) (hq : 0 < q)
    (hd : (N:ℝ)^(σ+2*ρ) ≤ q) (hx : x ≤ 2*N) (hy : y ≤ 2*N) :
    ((initialBox (q ∣ ·) x y).card : ℝ) ≤ zeroCost σ ρ * (N:ℝ)^(2-σ-ρ) := by
  have hp : (0:ℝ) < N := by positivity
  calc
    _ ≤ _ := zero_bound hq x y
    _ = (q.divisors.card:ℝ)/q * (x:ℝ)*y := by ring
    _ ≤ (Tail.cost (ρ/(σ+2*ρ)) * (N:ℝ)^(-σ-ρ)) * (2*N) * (2*N) := by
      have ht := divisor_decay hσ hρ hn hq hd
      have hp' : 0 < Tail.cost (ρ/(σ+2*ρ)) := by unfold Tail.cost; positivity
      have hx' : (x:ℝ) ≤ 2*N := by exact_mod_cast hx
      have hy' : (y:ℝ) ≤ 2*N := by exact_mod_cast hy
      gcongr
    _ = _ := by
      rw [zeroCost,show 2-σ-ρ = -σ-ρ+2 by ring,Real.rpow_add hp,Real.rpow_two]
      ring

open Size Restricted BeyondBox.MultiplierMoment

variable {u : ℚ} {z : ℝ}

theorem cast_initial (x : ℕ) : initial x = (segmentN x).image (Nat.cast : ℕ → ℤ) := by
  ext i
  simp only [mem_initial,mem_image,segmentN,mem_Icc]
  constructor
  · intro h
    exact ⟨i.toNat,by omega,by omega⟩
  rintro ⟨j,h,rfl⟩
  omega

def rowCount (u : ℚ) (R w : ℕ) :=
  ∑ k ∈ initial R, if congruent u w k then (1:ℝ) else 0

theorem F_sum (u : ℚ) (x y R : ℕ) :
    (F u.den u.num (initial x) (initial y) (initial R) : ℝ) =
    ∑ i ∈ segmentN x, ∑ j ∈ segmentN y, rowCount u R (i*j) := by
  have hinj : Function.Injective (Nat.cast : ℕ → ℤ) := Nat.cast_injective
  rw [F,← sum_boole,sum_product,cast_initial x,sum_image hinj.injOn]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_product,cast_initial y,sum_image hinj.injOn]
  simp only [rowCount,congruent,Nat.cast_mul,mul_assoc]

theorem congruent_zero (u : ℚ) (w : ℕ) : congruent u w 0 ↔ u.den ∣ w := by
  rw [congruent,Int.modEq_zero_iff_dvd]
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  exact ⟨u.reduced.symm.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩

theorem split_signs (u : ℚ) (R w : ℕ) :
    (∑ k ∈ Icc (-(R:ℤ)) R, if congruent u w k then (1:ℝ) else 0) =
    rowCount u R w + rowCount (-u) R w + (if u.den ∣ w then 1 else 0) := by
  have he : Icc (-(R:ℤ)) R =
      insert 0 (initial R ∪ (initial R).image Neg.neg) := by
    ext k
    simp only [mem_Icc,mem_insert,mem_union,mem_initial,mem_image]
    constructor
    · intro h
      by_cases hk : k < 0
      · exact Or.inr (Or.inr ⟨-k,by omega,by omega⟩)
      exact or_iff_not_imp_left.mpr fun hh => Or.inl (by omega)
    rintro (rfl|h|⟨j,h,rfl⟩) <;> omega
  have hn : (0:ℤ) ∉ initial R ∪ (initial R).image Neg.neg := by
    simp only [mem_union,mem_initial,mem_image]
    rintro (h|⟨j,h,hj⟩) <;> omega
  have hd : Disjoint (initial R) ((initial R).image Neg.neg) := by
    rw [disjoint_left]
    intro i hi hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    rw [mem_initial] at hi hj
    omega
  rw [he,sum_insert hn,sum_union hd,sum_image (show Function.Injective (Neg.neg : ℤ → ℤ) from neg_injective).injOn,
    congruent_zero,add_comm]
  unfold rowCount
  refine congrArg₂ (· + ·) ?_ (by split_ifs <;> rfl)
  apply congrArg ((∑ k ∈ initial R, if congruent u w k then (1:ℝ) else 0) + ·)
  refine sum_congr rfl fun k _ => ?_
  have ht : congruent u w (-k) ↔ congruent (-u) w k := by
    simp only [congruent,Rat.neg_num,Rat.neg_den,neg_mul,Int.modEq_iff_dvd]
    rw [show -k-u.num*w = -(k- -(u.num*w)) by ring,dvd_neg]
  rw [ht]

theorem count_signs (u : ℚ) (x y : ℕ) (hz : 0 ≤ z) (hu : 2*z < 1) :
    ((initialBox (closeZero u z) x y).card : ℝ) =
      F u.den u.num (initial x) (initial y) (initial ⌊z*u.den⌋₊) +
      (F (-u).den (-u).num (initial x) (initial y) (initial ⌊z*(-u).den⌋₊) : ℝ) +
      (initialBox (u.den ∣ ·) x y).card := by
  have hc : closeZero u z = closed u (-(z/1)) (2*z/1) := by
    funext w
    simp only [closeZero,closed,Set.mem_Icc,abs_le,div_one,show -z+2*z=z by ring]
  have hp : residues u z 1 = Icc (-((⌊z*u.den⌋₊:ℕ):ℤ)) ⌊z*u.den⌋₊ := by
    rw [residues,div_one,Int.natCast_floor_eq_floor (by positivity)]
  rw [F_sum,F_sum,hc]
  simp only [initialBox,← sum_boole,sum_product,← sum_add_distrib,Rat.neg_den]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← once u (i*j) zero_lt_one hu,hp,split_signs]

end BeyondBox.ApproxPath
