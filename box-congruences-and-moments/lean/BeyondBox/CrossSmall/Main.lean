module

public import BeyondBox.CrossSmall.Short
public import BeyondBox.CrossSmall.Primitive

/-!
# Extracting the exceptional primitive vector after cancelling the test prime
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossSmall

open BeyondBox.TwistAsymptotic BeyondBox.CrossBase

variable {A B : ℤ} {s : Scale} {P : ℕ} {z : Triple}

/-- Cancellation leaves one power of the test prime in the positive
second coordinate. This makes the prime retrievable from that coordinate. -/
theorem extract (hP : 0 < P) (ht : threshold A B P ≤ s.t) (hz : Good A B P s z)
    {p : ℕ} {M : ℝ} (hp : p.Prime) (hc : p.Coprime z.q) (hu : (p:ℝ) ≤ s.t^270)
    (hm : M ≤ (p:ℝ)) (hm' : (p:ℝ) < 2*M) (hr : Resonant s P z.j z.θ p p z.q) :
    ∃ (w : ℤ × ℕ) (g : ℕ) (v : ℤ × ℤ) (m : ℕ), Witness A B P s z p M w g v m := by
  obtain ⟨k,x,hk,hk',he,hx⟩ := hr
  let y := k*z.j*p*P
  have hj := jpos hz
  have hp' := hp.pos
  have hy : 0 < y := by unfold y; positivity
  have hpy : p ∣ y := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hxy : (z.q:ℤ)^2 ∣ x - (z.θ:ℤ)*y := by
    have hcop : IsCoprime (z.q:ℤ) (p:ℤ) := by
      apply Int.isCoprime_iff_nat_coprime.mpr
      simpa only [Int.natAbs_natCast] using hc.symm
    apply hcop.pow_left.dvd_of_dvd_mul_left
    unfold y
    push_cast
    convert he using 1
    ring
  have hub : (y:ℝ) ≤ C P * s.t^62 * M := y_large hP hz hm' hk'
  have hyb : (y:ℤ) ≤ ⌊s.t^400⌋ := by
    have h0 := tpos s
    have h1 := C_pos hP
    apply Int.le_floor.mpr
    rw [Int.cast_natCast]
    calc
      _ ≤ C P * s.t^62 * M := hub
      _ ≤ C P * s.t^62 * s.t^270 := by gcongr; exact hm.trans hu
      _ ≤ s.t * s.t^62 * s.t^270 := by gcongr; exact C_le ht
      _ = s.t^333 := by ring
      _ ≤ _ := pow_le_pow_right₀ s.start (by norm_num)
  have hn := separated_nonzero hz.balanced hxy (by exact_mod_cast hy) hyb
  have hd := cubic_congruence hz.root hxy
  obtain ⟨g,v,m,hg,h1,h2,hc',hv,hn',hm0,hs,hq⟩ :=
    primitive_factor hy (qpos hz) hz.qfree hd hn
  exact ⟨(x,y),g,v,m,hy,hpy,hxy,hd,hn,x_large hz hm' hx,hub,hg,h1,h2,hc',hv,hn',hm0,hs,hq⟩

end BeyondBox.CrossSmall
