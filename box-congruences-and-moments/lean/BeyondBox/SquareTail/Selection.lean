module

public import BeyondBox.SquareTail.Regular
public import BeyondBox.SquareTail.Collisions
public import BeyondBox.SquareTail.Product

/-!
# Choosing the three auxiliary primes and pruning leaves
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareTail

open Real

def children (A : Finset Site) (x : Site) : Axis → Finset ℤ
  | .d => roots A
  | .u => mids A x.1
  | .v => tips A x.1 x.2.1

def passes (A : Finset Site) (T : ℝ) (j : Axis) (p : ℕ) (x : Site) :=
  clean T (children A x j) (coord x j) (boundary x) p

structure SmallLogs (A : Finset Site) (T : ℝ) : Prop where
  value : ∀ x ∈ A, boundary x ≠ 0 ∧ log (boundary x).natAbs ≤ T
  difference : ∀ x ∈ A, ∀ y ∈ A, ∀ j, coord y j ≠ coord x j →
    log (coord y j - coord x j).natAbs ≤ T

variable {A S : Finset Site} {j : Axis} {x : Site} {T M X Y a b c : ℝ}

theorem SmallLogs.mono (h : SmallLogs A T) (hs : S ⊆ A) : SmallLogs S T :=
  ⟨fun x hx => h.value x (hs hx), fun x hx y hy => h.difference x (hs hx) y (hs hy)⟩

theorem child_realized {v : ℤ} (hv : v ∈ children A x j) :
    ∃ y ∈ A, v = coord y j := by
  cases j with
  | d =>
    obtain ⟨u,w,hw⟩ := mem_roots.mp hv
    exact ⟨(v,u,w),hw,rfl⟩
  | u =>
    obtain ⟨w,hw⟩ := mem_mids.mp hv
    exact ⟨(x.1,v,w),hw,rfl⟩
  | v => exact ⟨(x.1,x.2.1,v),mem_tips.mp hv,rfl⟩

theorem stage (hT : 100 ≤ T) (ht : 1 ≤ log T) (hP : PrimeThreshold T)
    (hl : T^25 ≤ M) (hm : log (16*M) ≤ T) (hA : SmallLogs A T)
    (hc : ∀ x ∈ A, ((children A x j).card : ℝ) ≤ M)
    (S : Finset Site) (hs : S ⊆ A) (u v : ℕ) :
    ∃ p : ℕ, ∃ B : Finset Site, Suitable T M p ∧ p ≠ u ∧ p ≠ v ∧ B ⊆ S ∧
      (S.card : ℝ) ≤ 2 * B.card ∧ ∀ x ∈ B, passes A T j p x := by
  obtain ⟨P,hn,hcount,good⟩ := supply hT hP hl hm u v
  have ht' : 0 < T := by linarith
  have hnon : P.Nonempty := card_pos.mp (by exact_mod_cast ht'.trans_le hn)
  have hp (p) (h : p ∈ P) : Nat.Prime p ∧ 1 ≤ log p :=
    ⟨(good p h).1.prime, ht.trans (log_le_log ht' (good p h).1.large.le)⟩
  have hh (x) (hx : x ∈ S) :
      (P.card : ℝ) ≤ 2 * ((P.filter (fun p => passes A T j p x)).card : ℝ) := by
    obtain ⟨hnz,hlen⟩ := hA.value _ (hs hx)
    refine clean_many hT hl hcount hp hnz hlen ?_ (hc x (hs hx))
    intro z hz hne
    obtain ⟨y,hy,rfl⟩ := child_realized hz
    exact hA.difference x (hs hx) y hy j hne
  obtain ⟨p,hp',hg⟩ := choose_prime S hnon (fun x p => passes A T j p x) hh
  exact ⟨p, S.filter (passes A T j p), (good p hp').1,(good p hp').2.1,(good p hp').2.2,
    filter_subset _ _,hg, fun x hx => (mem_filter.mp hx).2⟩

structure Selected (A F : Finset Site) (T a b c : ℝ) (p q l : ℕ) : Prop where
  first : Suitable T a p
  second : Suitable T b q
  third : Suitable T c l
  pq : q ≠ p
  pl : l ≠ p
  ql : l ≠ q
  subset : F ⊆ A
  mass : (A.card : ℝ) ≤ 8 * F.card
  clear : ∀ x ∈ F, passes A T .d p x ∧ passes A T .u q x ∧ passes A T .v l x

theorem select_primes (hT : 100 ≤ T) (ht : 1 ≤ log T) (hP : PrimeThreshold T)
    (hXY : X ≤ Y) (hY : log (16*Y) ≤ T) (hA : SmallLogs A T)
    (h : Regular A T X Y a b c) (ha : T^25 ≤ a) (hb : T^25 ≤ b) (hc : T^25 ≤ c) :
    ∃ p q l : ℕ, ∃ F : Finset Site, Selected A F T a b c p q l := by
  have hlog (m : ℝ) (h₁ : 1 ≤ m) (h₂ : m ≤ Y) : log (16*m) ≤ T :=
    (log_le_log (by linarith) (by linarith : 16*m ≤ 16*Y)).trans hY
  have hd (x : Site) (_ : x ∈ A) : ((children A x .d).card : ℝ) ≤ a := h.first
  have hu : ∀ x ∈ A, ((children A x .u).card : ℝ) ≤ b := by
    rintro ⟨d,u,v⟩ hx
    exact h.second d (mem_roots.mpr ⟨u,v,hx⟩)
  have hv : ∀ x ∈ A, ((children A x .v).card : ℝ) ≤ c := by
    rintro ⟨d,u,v⟩ hx
    exact h.third d (mem_roots.mpr ⟨u,v,hx⟩) u (mem_mids.mpr ⟨v,hx⟩)
  obtain ⟨p,D,hp,_,_,hdA,h₁,hd'⟩ := stage hT ht hP ha (hlog _ h.posA (h.capA.trans hXY))
    hA hd A (Subset.refl _) 0 0
  obtain ⟨q,U,hq,hqp,_,huD,h₂,hu'⟩ := stage hT ht hP hb (hlog _ h.posB (h.capB.trans hXY))
    hA hu D hdA p p
  obtain ⟨l,F,hl,hlp,hlq,hFU,h₃,hv'⟩ := stage hT ht hP hc (hlog _ h.posC h.capC)
    hA hv U (huD.trans hdA) p q
  exact ⟨p,q,l,F,hp,hq,hl,hqp,hlp,hlq,hFU.trans (huD.trans hdA),by linarith,
    fun x hx => ⟨hd' x (huD (hFU hx)),hu' x (hFU hx),hv' x hx⟩⟩

end BeyondBox.SquareTail
