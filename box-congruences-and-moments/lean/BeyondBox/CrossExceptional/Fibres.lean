module

public import BeyondBox.CrossExceptional.Vectors
public import BeyondBox.CrossPrime.Progression

/-!
# Simultaneous count over the prime, modulus and root
-/

@[expose] public section

noncomputable section

open Finset Filter Real BeyondBox.CrossBase BeyondBox.TwistAsymptotic
open scoped Classical

namespace BeyondBox.CrossExceptional


open BeyondBox.CrossSmall

variable {A B : ℤ} {K L M : ℝ} {P g j : ℕ} {s : Scale}

def block (A B : ℤ) (K : ℝ) (P : ℕ) (s : Scale) (M : ℝ) (z : Triple)
    (p : ℕ) : Finset Entry :=
  if Good A B P s z ∧ M ≤ (p:ℝ) then
    ((CrossBase.rows K s P z.j z.θ 1 1 z.q).filter (fun x => p ∣ x.2)).image
      (fun x => ⟨z,x⟩)
  else ∅

theorem block_card (D : Budget A B K P s.t L) (hK : 1 ≤ K) (hm : 0 < M)
    (z : Triple) (p : ℕ) :
    ((block A B K P s M z p).card:ℝ) ≤ L*(s.W/M) := by
  have hl := D.pos
  have hw := wpos s
  unfold block
  split
  next h =>
    refine (Nat.cast_le.mpr card_image_le).trans
      ((CrossPrime.progression hK hm h.2 h.1 _ ?_).trans ?_)
    · intro x hx
      obtain ⟨hx,hp⟩ := mem_filter.mp hx
      exact ⟨mem_rows.mp hx,hp⟩
    · rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right D.k (by positivity)
  next =>
    rw [card_empty,Nat.cast_zero]
    positivity

private theorem union_factor {ι : Type*} {a : ℝ} (I : Finset ι) (V : ι → Finset Entry)
    (hI : (I.card:ℝ) ≤ L) (ha : 0 ≤ a)
    (hV : ∀ i ∈ I, ((V i).card:ℝ) ≤ a) :
    ((I.biUnion V).card:ℝ) ≤ L*a := by
  calc
    _ ≤ ∑ i ∈ I, ((V i).card:ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ _i ∈ I, a := sum_le_sum hV
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hI ha

/-- The same pair (a,b) charges the divisors p of b and q of G(a,b).
The congruence root and the progression in u are counted only after this charge. -/
def charge (A B : ℤ) (K : ℝ) (P : ℕ) (s : Scale) (M : ℝ) (j : ℕ)
    (a b : ℤ) : Finset Entry :=
  b.natAbs.divisors.biUnion fun p =>
    (binary A B a b).natAbs.divisors.biUnion fun q =>
      (TwistFrames.rootSet A B q).biUnion fun r =>
        block A B K P s M ⟨j,q,r.2⟩ p

def fibre (A B : ℤ) (K : ℝ) (P : ℕ) (s : Scale) (M : ℝ) (j g : ℕ)
    (v : ℤ × ℤ) : Finset Entry := charge A B K P s M j (g*v.1) (g*v.2)

theorem charge_card (D : Budget A B K P s.t L) (hK : 1 ≤ K) (hm : 0 < M)
    {w : ℤ × ℕ} (hy : 0 < w.2) (hn : binary A B w.1 w.2 ≠ 0)
    (hx : |(w.1:ℝ)| ≤ s.t^1000) (hw : (w.2:ℝ) ≤ s.t^1000) (j : ℕ) :
    ((charge A B K P s M j w.1 w.2).card:ℝ) ≤ L^4*(s.W/M) := by
  have ht := tpos s
  have hl := D.pos
  have hW := wpos s
  have hH : TwistFrames.H (w.1,w.2) ≤ s.t^1000 :=
    max_le hx (by simpa using hw)
  have hc : TwistFrames.coeff A B ≤ s.t := (le_max_right _ _).trans D.threshold
  have hG : ((binary A B w.1 w.2).natAbs:ℝ) ≤ s.t^4000 := by
    refine (TwistFrames.G_bound A B (w.1,w.2)).trans ?_
    have h0 := TwistFrames.H_nonneg (w.1,w.2)
    refine (mul_le_mul hc (pow_le_pow_left₀ h0 hH 3) (by positivity) ht.le).trans ?_
    rw [← pow_mul,← pow_succ']
    exact pow_le_pow_right₀ s.start (by decide)
  have hd := D.divisors _ hy (hw.trans (pow_le_pow_right₀ s.start (by decide)))
  have hp := Int.natAbs_pos.mpr hn
  unfold charge
  rw [Int.natAbs_natCast,show L^4*(s.W/M) = L*(L*(L*(L*(s.W/M)))) by ring]
  refine union_factor _ _ hd (by positivity) (fun p _ => ?_)
  refine union_factor _ _ (D.divisors _ hp hG) (by positivity) (fun q hq => ?_)
  have hq' := (Nat.mem_divisors.mp hq).1
  have hq0 := Nat.pos_of_dvd_of_pos hq' hp
  have hqu := (Nat.cast_le.mpr (Nat.le_of_dvd hp hq')).trans hG
  exact union_factor _ _ (D.roots q hq0 hqu) (by positivity)
    (fun r _ => block_card D hK hm _ p)

theorem fibre_card (D : Budget A B K P s.t L) (hK : 1 ≤ K) (hm : 1 ≤ M)
    (hM : M ≤ s.t^270) {v : ℤ × ℤ} (hv : v ∈ relevant A B P s M g) (j : ℕ) :
    ((fibre A B K P s M j g v).card:ℝ) ≤ L^4*(s.W/M) := by
  obtain ⟨z,p,w,m,_,h⟩ := hv
  obtain ⟨hx,hy⟩ := witness_size hm h
  have hb := full_le D hm hM
  rw [fibre,← h.left,← h.right]
  exact charge_card D hK (zero_lt_one.trans_le hm) h.ypos h.nz (hx.trans hb) (hy.trans hb) j

theorem fibre_mem {y : Entry} (hy : Valid A B K P s y)
    {p m : ℕ} {w : ℤ × ℕ} {v : ℤ × ℤ} (hp : M ≤ (p:ℝ)) (hu : p ∣ y.2.2)
    (h : Witness A B P s y.1 p M w g v m) :
    y ∈ fibre A B K P s M y.1.j g v := by
  rw [fibre,← h.left,← h.right,charge,Int.natAbs_natCast]
  have hd := (dvd_pow_self y.1.q (by decide : (2:ℕ) ≠ 0)).trans
    (TwistFrames.int_sq_dvd.mp h.qdvd)
  have hr : (1,y.1.θ) ∈ TwistFrames.rootSet A B y.1.q := by
    apply TwistFrames.root_mem.mpr
    refine ⟨qpos hy.1,one_dvd _,Nat.coprime_one_left _,?_,?_⟩
    · simpa using hy.1.theta
    · simpa [binary] using hy.1.root
  refine mem_biUnion.mpr ⟨p,Nat.mem_divisors.mpr ⟨h.pdvd,h.ypos.ne'⟩,mem_biUnion.mpr
    ⟨y.1.q,Nat.mem_divisors.mpr ⟨hd,(Int.natAbs_pos.mpr h.nz).ne'⟩,
    mem_biUnion.mpr ⟨(1,y.1.θ),hr,?_⟩⟩⟩
  change y ∈ block A B K P s M y.1 p
  rw [block,ite_eq_left ⟨hy.1,hp⟩]
  exact mem_image.mpr ⟨y.2,mem_filter.mpr ⟨mem_rows.mpr hy.2.toTest,hu⟩,rfl⟩

end BeyondBox.CrossExceptional
