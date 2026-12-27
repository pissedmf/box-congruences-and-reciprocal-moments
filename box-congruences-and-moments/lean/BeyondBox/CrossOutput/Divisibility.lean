module

public import BeyondBox.CrossBase.Main

/-!
# Cubic divisibility and passage through the late exclusions
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.CrossBase BeyondBox.TwistAsymptotic
open scoped Classical

namespace BeyondBox.CrossOutput

variable {A B : ℤ} {P : ℕ} {s : Scale} {z : Triple} {x : Row} {L : ℝ} {y : Entry}

theorem G_dvd (good : Good A B P s z) (t : Test L s P z.j z.θ 1 1 z.q x) :
    (z.q:ℤ)^2 ∣ G A B z x := by
  apply cubic_congruence good.root
  rw [b,Nat.cast_mul,Nat.cast_pow,← mul_assoc]
  exact t.cong

theorem survives (h : Valid A B L P s y) (hs : ¬ BigSquare A B s y)
    (hc : ¬ BigCommon s y) (he : ¬ Exceptional s y) : Survives A B L P s y := by
  refine ⟨h.1,h.2.toTest,h.2.qcop,h.2.jcop,?_,?_⟩
  · intro p hp hj
    rcases le_or_gt (p:ℝ) (s.t^270) with hm|hm
    · exact he ⟨p,hp,hm,hj⟩
    · exact hc ⟨p,hp,hm,hj⟩
  · intro p hp hprim hbad
    rcases le_or_gt (p:ℝ) (s.t^5) with hm|hm
    · exact h.2.small p hp hm hprim hbad
    · exact hs ⟨hprim,p,hp,hm,hbad⟩

end BeyondBox.CrossOutput
