module

public import BeyondBox.TwistCensus.Rational

/-!
# Linear divisibility at every good prime power
-/

@[expose] public section

noncomputable section

open Real Finset Filter BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames BeyondBox.TwistRootBounds
open scoped Classical

namespace BeyondBox.TwistCensus

namespace Branch

variable {A B : ℤ} {p k : ℕ} {r s : Root}

theorem reduction_injective (hd : 4*A^3+27*B^2 ≠ 0) (hp : p.Prime)
    (hu : p ∉ bad A B) (hk : 0 < k)
    (hr : IsRoot A B (p^k) r) (hs : IsRoot A B (p^k) s) (he : down p r = down p s) :
    r = s := by
  have h0 : down p (p^k,0) = (p,0) := by
    simp [down, Nat.gcd_eq_left (dvd_pow_self _ hk.ne')]
  have h1 (x : ℕ) : down p (1,x) = (1,x % p^2) := by simp [down]
  rw [← root_mem,prime_power_set A B hp hk,mem_insert,mem_image] at hr hs
  rcases hr with rfl | ⟨x,hx,rfl⟩ <;> rcases hs with rfl | ⟨y,hy,rfl⟩
  · rfl
  · rw [h0,h1] at he
    exact (hp.ne_one (Prod.mk.inj he).1).elim
  · rw [h1,h0] at he
    exact (hp.ne_one (Prod.mk.inj he).1.symm).elim
  · rw [h1,h1] at he
    have hz : x ≡ y [MOD p^2] := (Prod.mk.inj he).2
    rw [← pow_mul] at hx hy
    have hi := good_bij hp (show 0 < k*2 by omega) (good hd hp hu)
    have hxy := hi.injOn hx hy (hz.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0)))
    rw [hxy]

/-- Reduction of the projective root to a rational branch forces all
powers of the assigned prime into its integral linear form. -/
theorem divides (hd : 4*A^3+27*B^2 ≠ 0) (hp : p.Prime)
    (hu : p ∉ bad A B) (hk : 0 < k) (hr : IsRoot A B (p^k) r)
    {i : I A B} (he : down p r = residue p i) {v : Vec} (hv : Span (p^k) r v) :
    (p:ℤ)^(2*k) ∣ cross v (vec i) := by
  obtain ⟨hs,hw⟩ := residue_spec (pow_pos hp.pos k) i
  have hh := dvd_pow_self p hk.ne'
  have h' : down p (residue (p^k) i) = residue p i :=
    (tag_eq (prim i) (down_root hh hs) (span_down hh hs hw)).symm
  rw [reduction_injective hd hp hu hk hr hs (he.trans h'.symm)] at hv
  simpa only [Int.natCast_pow, ← pow_mul, Nat.mul_comm k 2] using span_cross hs hv hw

lemma size (hd : 4*A^3+27*B^2 ≠ 0) (hp : p.Prime) (hu : p ∉ bad A B) :
    (rootSet A B p).card = 1 + (roots A B p).card := by
  simpa using good_card hp (show 0 < 1 by decide) (good hd hp hu)

end Branch

end BeyondBox.TwistCensus
