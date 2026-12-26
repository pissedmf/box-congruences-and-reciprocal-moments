module

public import BeyondBox.Primitive.Avoid

/-!
# Heath-Brown's prime-transfer argument with explicit costs
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Size

namespace Primitive

open Point

variable {β A B D : ℝ} {s : Finset Point}

variable {p : ℕ} {v w : Point} {P : ℝ} {S : Finset ℕ}

open PrimeBins Sieve

variable {U V : ℝ}

def estimate (A B D U V : ℝ) (k : ℕ) :=
  (28+24*V)*A*B*D + 12*(A+B)*exp (-U) + 6*(A*(2*exp 2*U/V) + exp (k*V))

theorem one_side (m : Mertens) (ha : 0 < A) (hb : 0 < B) (hd : 0 < D)
    (h : ∀ v ∈ s, In β A B D v) (hu : 20 ≤ U) (hv : U ≤ V)
    {k : ℕ} (hk : Even k) (hl : 3*(log V+2) ≤ k*log 2) :
    (s.card:ℝ) ≤ estimate A B D U V k := by
  let p (v : Point) := present (segment U V) v.mul
  have ha' := occupied ha hb hd (s := s.filter p)
    (fun _ h' => h _ (mem_filter.mp h').1) (show 0 ≤ U by linarith)
    (show 0 ≤ V by linarith) (fun _ h' => (mem_filter.mp h').2)
  have hb' := missing m ha hb hd (s := s.filter (fun v => ¬p v))
    (fun _ h' => h _ (mem_filter.mp h').1) hu hv hk hl
    (fun _ h' => (mem_filter.mp h').2)
  rw [← card_filter_add_card_filter_not p,Nat.cast_add]
  exact (add_le_add ha' hb').trans_eq (by unfold estimate; ring)

theorem transfer (m : Mertens) (ha : 0 < A) (hb : 0 < B) (hd : 0 < D)
    (h : ∀ v ∈ s, In β A B D v) (hu : 20 ≤ U) (hv : U ≤ V)
    {k : ℕ} (hk : Even k) (hl : 3*(log V+2) ≤ k*log 2) :
    (s.card:ℝ) ≤ (28+24*V)*A*B*D + 12*(A+B)*exp (-U) +
      6*(min A B*(2*exp 2*U/V) + exp (k*V)) := by
  rcases le_total A B with hab|hab
  · rw [min_eq_left hab]
    exact one_side m ha hb hd h hu hv hk hl
  have hh : ∀ v ∈ s.image swap, In β B A D v := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact (h w hw).swap
  rw [min_eq_right hab,← card_image_of_injective s swap_injective]
  exact (one_side m hb ha hd hh hu hv hk hl).trans_eq (by unfold estimate; ring)

end Primitive

end BeyondBox.Pairs
