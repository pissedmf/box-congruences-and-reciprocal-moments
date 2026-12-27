module

public import BeyondBox.TwistRootBounds.Main
public import BeyondBox.TwistFrames.Constrained

/-!
# Projective reduction retains each good-prime label
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistRootBounds

open BeyondBox.TwistFrames

theorem good_root_bij {A B : ℤ} {p h : ℕ} (hp : p.Prime) (hh : 0 < h)
    (hg : ¬ (p : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2) :
    Set.BijOn (down p) (rootSet A B (p ^ h) : Set Root) (rootSet A B p : Set Root) := by
  have hd : p ∣ p ^ h := dvd_pow_self p hh.ne'
  have hm : Set.MapsTo (down p) (rootSet A B (p ^ h)) (rootSet A B p) :=
    fun _ hx => root_mem.mpr (down_root hd (root_mem.mp hx))
  have hinf : (down p (p ^ h, 0)).1 = p := Nat.gcd_eq_left hd
  have hfin (x : ℕ) : down p (1, x) = (1, x % (p ^ 2)) := by simp [down]
  have hinj : Set.InjOn (down p) (rootSet A B (p ^ h) : Set Root) := by
    intro r hr s hs he
    change r ∈ rootSet A B (p ^ h) at hr
    change s ∈ rootSet A B (p ^ h) at hs
    rw [prime_power_set A B hp hh, mem_insert, mem_image] at hr hs
    rcases hr with rfl | ⟨x, hx, rfl⟩ <;> rcases hs with rfl | ⟨y, hy, rfl⟩
    · rfl
    · rw [hfin] at he
      exact (hp.ne_one (hinf.symm.trans (congrArg Prod.fst he))).elim
    · rw [hfin] at he
      exact (hp.ne_one (hinf.symm.trans (congrArg Prod.fst he.symm))).elim
    · rw [hfin, hfin] at he
      have he' : x ≡ y [MOD p ^ 2] := (Prod.mk.inj he).2
      rw [← pow_mul] at hx hy
      have hb := good_bij (A := A) (B := B) hp (show 0 < h * 2 by omega) hg
      exact congrArg (fun z => (1, z)) (hb.injOn hx hy (he'.of_dvd (dvd_pow_self _ (by decide))))
  refine ⟨hm, hinj, surjOn_of_injOn_of_card_le _ hm hinj ?_⟩
  have h₁ := good_card (A := A) (B := B) hp (show 0 < (1 : ℕ) by decide) hg
  rw [pow_one] at h₁
  rw [h₁, good_card hp hh hg]

theorem concrete_root_bound {A B : ℤ} (hd : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    RootBound A B := root_bound hd (roots_product A B)

end BeyondBox.TwistRootBounds
