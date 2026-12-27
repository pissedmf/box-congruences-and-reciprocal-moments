module

public import BeyondBox.DigitPath.Budget

/-!
# A deterministic least-digit rule using finite rational sums
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


namespace Law

variable {ι : Type*} (A : Law)

def precision (v : Node) : ℕ :=
  v.level + 1 + ∑ j ∈ A.kids v, (A.child v j).mass.den

def score (T : ι → Ticket) (trunc : ℕ → Finset ι) (v : Node) (j : ℕ) : ℚ :=
  A.forecast T (trunc (A.precision v)) (A.child v j)

def minima (v : Node) (g : ℕ → ℚ) := (A.kids v).filter fun j => ∀ k ∈ A.kids v, g j ≤ g k

theorem minima_nonempty (v : Node) (g : ℕ → ℚ) : (A.minima v g).Nonempty := by
  have hv : (A.kids v).Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,A.Bpos _⟩⟩
  obtain ⟨j,hj,hm⟩ := exists_min_image (A.kids v) g hv
  exact ⟨j,mem_filter.mpr ⟨hj,hm⟩⟩

def choose (T : ι → Ticket) (trunc : ℕ → Finset ι) (v : Node) :=
  (A.minima v (A.score T trunc v)).min' (A.minima_nonempty _ _)

/-- A deterministic path from any finite-test procedure and finite truncation rule. -/
def select (T : ι → Ticket) (trunc : ℕ → Finset ι) :=
  A.digits (A.choose T trunc)

theorem choose_spec (T : ι → Ticket) (trunc : ℕ → Finset ι) (v : Node) :
    A.choose T trunc v ∈ A.kids v ∧ ∀ j ∈ A.kids v,
      A.score T trunc v (A.choose T trunc v) ≤ A.score T trunc v j :=
  mem_filter.mp (Finset.min'_mem _ (A.minima_nonempty _ _))

theorem select_valid (T : ι → Ticket) (trunc : ℕ → Finset ι) :
    A.Valid (A.select T trunc) :=
  A.digits_valid _ (fun v _ => (A.choose_spec T trunc v).1)

variable {A} {v : Node} {T : ι → Ticket} {trunc : ℕ → Finset ι}

theorem Legal.precise (h : A.Legal v) {j : ℕ} (hj : j ∈ A.kids v) :
    (1/2:ℚ)^A.precision v / (A.child v j).mass ≤ (1/2:ℚ)^(v.level+1) := by
  let q := (A.child v j).mass
  let m := ∑ i ∈ A.kids v, (A.child v i).mass.den
  have hq : 0 < q := (h.step hj).mass_pos
  have hm : q.den ≤ m := single_le_sum (f:=fun i => (A.child v i).mass.den) (fun _ _ => Nat.zero_le _) hj
  have hd : (q.den:ℚ) ≤ 2^m := by exact_mod_cast hm.trans Nat.lt_two_pow_self.le
  have hp : 1 ≤ (q.num:ℚ) := by
    have hn : 0 < q.num := Rat.num_pos.mpr hq
    exact_mod_cast (show 1 ≤ q.num by omega)
  have hs : 1 / (2:ℚ)^m ≤ q := by
    have hv : 0 < (q.den:ℚ) := by exact_mod_cast q.den_pos
    have hh : (q.num:ℚ) / q.den = q := by
      rw [← Rat.cast_def,Rat.cast_id]
    nth_rw 1 [← hh]
    exact div_le_div₀ (by linarith) hp hv hd
  rw [precision,pow_add,div_le_iff₀ hq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_pow,one_pow]
  exact hs

theorem Tail.one_step (ht : A.Tail T trunc) (h : A.Legal v)
    (F G : Finset ι) :
    (∑ k ∈ G, A.now (T k) v) / v.mass +
      A.forecast T F (A.child v (A.choose T trunc v)) ≤
    A.forecast T (G ∪ trunc (A.precision v)) v + (1/2:ℚ)^(v.level+1) := by
  have hc := A.choose_spec T trunc v
  have hu := ht.control (h.step hc.1) (A.precision v) F
  have hv := h.precise hc.1
  have hh := h.discount T (trunc (A.precision v)) G (i:=A.choose T trunc v) hc.2
  linarith

end Law


end BeyondBox.DigitPath
