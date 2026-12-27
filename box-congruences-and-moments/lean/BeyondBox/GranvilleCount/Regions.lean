module

public import BeyondBox.GranvilleCount.Forms
public import BeyondBox.GranvilleCount.Accumulate
public import BeyondBox.GranvilleCount.Count

/-!
# The two integer regions and exact finite counts
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.GranvilleCount

open BeyondBox.GranvilleTwists

def integers (T : ℝ) : Finset ℤ :=
  Icc (-(⌊heightCap T⌋₊:ℤ)) (⌊heightCap T⌋₊:ℤ)

theorem integers_mem {T : ℝ} (ht : 1 ≤ T) (x : ℤ) :
    x ∈ integers T ↔ (x.natAbs:ℝ) ≤ heightCap T := by
  rw [integers, mem_Icc, ← abs_le, ← Int.natCast_natAbs, Nat.cast_le,
    Nat.le_floor_iff (zero_le_one.trans (heightCap_ge_one ht))]

def withinLevel {X : Type*} (G : X → ℤ) (n : ℕ) (T : ℝ) (m : ℕ) (x : X) : Prop :=
  G x ≠ 0 ∧ ((G x).natAbs:ℝ) ≤ T^(n:ℝ) * (m:ℝ)^2

def rule {X : Type*} (a : Part) (G : X → ℤ) (m k : ℕ) (x : X) : Prop :=
  a.test (G x) m ∧ ((m*k:ℕ):ℤ)^2 ∣ G x

theorem rule_mod {X : Type*} (a : Part) {G : X → ℤ} {m k : ℕ} {x y : X}
    (h : G x ≡ G y [ZMOD modulus m k]) :
    rule a G m k x ↔ rule a G m k y := by
  rw [modulus, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  exact a.periodic h

def lineRegion (f : ℤ[X]) (T : ℝ) (m : ℕ) : Finset ℤ :=
  (integers T).filter (withinLevel (fun x ↦ f.eval x) f.natDegree T m)

def planeRegion (f : ℤ[X]) (n : ℕ) (T : ℝ) (m : ℕ) : Finset Vector :=
  (integers T ×ˢ integers T).filter (withinLevel (formZ f n) n T m)

variable {f : ℤ[X]} {n : ℕ} {T : ℝ}

theorem planeRegion_mem (ht : 1 ≤ T) (v : Vector) (m : ℕ) :
    v ∈ planeRegion f n T m ↔ supHeight v ≤ heightCap T ∧ withinLevel (formZ f n) n T m v := by
  simp only [planeRegion, mem_filter, mem_product, integers_mem ht, supHeight, max_le_iff]

theorem planeRegion_bound (hd : f.natDegree ≤ n) (hn : 0 < n) (ht : 1 ≤ T)
    {v : Vector} {m : ℕ} (hv : v ∈ planeRegion f n T m) :
    v ≠ 0 ∧ (v.1.natAbs:ℝ) ≤ heightCap T ∧ (v.2.natAbs:ℝ) ≤ heightCap T := by
  obtain ⟨hH,hf,-⟩ := (planeRegion_mem ht v m).mp hv
  refine ⟨fun he ↦ hf ?_, (max_le_iff.mp hH)⟩
  rw [he, formZ, Prod.fst_zero, Prod.snd_zero]
  simpa only [zero_mul, zero_pow hn.ne'] using form_homogeneous hd (0:ℤ) 0 0

theorem lineCount_eq {B : ℝ → Finset (IArg f)} (hb : fullHeight B iHeight)
    (a : Part) (ht : 1 ≤ T) (m k : ℕ) :
    congruenceCount a (iValue f) f.natDegree B 1 T m k =
      ((lineRegion f T m).filter (rule a (fun x ↦ f.eval x) m k)).card := by
  rw [congruenceCount, one_mul, Nat.cast_inj]
  apply card_bij (fun x _ ↦ x.val)
  · intro x hx
    obtain ⟨hb',⟨h₁,h₂⟩,h₃⟩ := mem_filter.mp hx
    have hv := (hb T ht x).mp hb'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(integers_mem ht x.val).mpr (max_le_iff.mp hv).2,
      x.property,h₁⟩, h₂,h₃⟩
  · exact fun _ _ _ _ he ↦ Subtype.ext he
  · intro x hx
    obtain ⟨hx',h₂,h₃⟩ := mem_filter.mp hx
    obtain ⟨hi,hn,h₁⟩ := mem_filter.mp hx'
    let y : IArg f := ⟨x,hn⟩
    have hh : y ∈ B T := (hb T ht y).mpr (max_le (heightCap_ge_one ht) ((integers_mem ht x).mp hi))
    exact ⟨y,mem_filter.mpr ⟨hh,⟨h₁,h₂⟩,h₃⟩,rfl⟩

theorem planeCount_eq {B : ℝ → Finset (RArg f n)} (hb : fullHeight B rHeight)
    (hd : f.natDegree ≤ n) (hn : Even n) (a : Part) (ht : 1 ≤ T) (m k : ℕ) :
    congruenceCount a (rValue f n) n B 2 T m k =
      ((planeRegion f n T m).filter fun v ↦ rule a (formZ f n) m k v ∧ content v = 1).card := by
  let s := (B T).filter fun x ↦ trial a (rValue f n) n T x m ∧ ((m*k:ℕ):ℤ)^2 ∣ rValue f n x
  let r := (planeRegion f n T m).filter fun v ↦ rule a (formZ f n) m k v ∧ content v = 1
  have he (x : RArg f n) (b : Bool) : signed x.val b ∈ r ↔ x ∈ s := by
    simp only [r,s,mem_filter,planeRegion_mem ht,signed_height,signed_primitive,withinLevel,
      rule,form_signed hd hn,trial,rValue,hb T ht x,x.property,ne_eq,not_false_eq_true,true_and,
      and_true,and_assoc]
  have hcard : (s ×ˢ (univ : Finset Bool)).card = r.card := by
    apply card_bij (fun x _ ↦ signed x.1.val x.2)
    · exact fun x hx ↦ (he x.1 x.2).mpr (mem_product.mp hx).1
    · intro x _ y _ he
      have hh := signed_injective he
      exact Prod.ext (Subtype.ext hh.1) hh.2
    · intro v hv
      obtain ⟨x,b,hv'⟩ := signed_surjective v (mem_filter.mp hv).2.2
      have h0 := ((planeRegion_mem ht v m).mp (mem_filter.mp hv).1).2.1
      rw [← hv', form_signed hd hn] at h0
      let y : RArg f n := ⟨x,h0⟩
      exact ⟨(y,b),mem_product.mpr ⟨(he y b).mp (by change signed x b ∈ r; rwa [hv']),
        mem_univ _⟩,hv'⟩
  rw [card_product, card_univ, Fintype.card_bool, mul_comm] at hcard
  change 2 * (s.card:ℝ) = (r.card:ℝ)
  exact_mod_cast hcard

end BeyondBox.GranvilleCount
