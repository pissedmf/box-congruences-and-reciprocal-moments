module

public import BeyondBox.Discs.Weights

/-!
# From a lower bound on every admissible sequence to the upper bound at zero

No weak convergence of the empirical distribution of departure depths is
needed. The choice of Q is made once, before selecting the varying discs.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology
open scoped Classical

namespace BeyondBox.Discs

variable {ι : Type*} [Fintype ι] {x y r s : ℝ}

variable {γ C Q δ : ℝ}

variable {S : Type*} {l : Filter S} [l.NeBot] {M : S → Marks}

/-- The lower bound supplied by the Gauss norm argument. The input
may vary with the index, subject to a bounded mass condition. -/
def Lower (l : Filter S) (M : S → Marks) (γ : ℝ) : Prop :=
  ∀ d : ∀ n, (M n).Disc, ∀ B : ℝ, (∀ᶠ n in l, (d n).cost ≤ B) →
    ∀ ε : ℝ, 0 < ε → ∃ᶠ n in l, -ε < (d n).change + γ*(d n).loss

theorem lower_of_limits
    (h : ∀ d : ∀ n, (M n).Disc, ∀ B : ℝ, (∀ᶠ n in l, (d n).cost ≤ B) →
      ∃ u v : ℝ, Tendsto (fun n => (d n).change) l (𝓝 u) ∧
        Tendsto (fun n => (d n).loss) l (𝓝 v) ∧ -γ*v ≤ u) : Lower l M γ := by
  intro d B hB ε hε
  obtain ⟨u,v,hu,hv,hg⟩ := h d B hB
  exact ((hu.add (hv.const_mul γ)).eventually (lt_mem_nhds (by linarith))).frequently

omit [l.NeBot] in
theorem upper (hC : ∀ᶠ n in l, ∑ j, (M n).w j ≤ C)
    (hγ : 0 ≤ γ) (h : Lower l M γ) (hx : γ < x) :
    ¬ ∀ᶠ n in l, x ≤ (M n).value := by
  intro he
  obtain ⟨Q,δ,hQ,hδ,hg⟩ := Kernel.choose_weight C hx
  have hx' : ∀ᶠ n in l, ∃ d : (M n).Disc, d.cost ≤ Q+C ∧ d.change + γ*d.loss < -δ := by
    filter_upwards [hC,he] with n hn h₀
    exact Marks.pick hn hQ hγ hδ hx hg h₀
  let d (n : S) := if h : ∃ d : (M n).Disc, d.cost ≤ Q+C ∧ d.change + γ*d.loss < -δ
    then h.choose else (M n).zero
  have hd : ∀ᶠ n in l, (d n).cost ≤ Q+C ∧ (d n).change + γ*(d n).loss < -δ := by
    filter_upwards [hx'] with n hn
    unfold d
    rw [dite_eq_left hn]
    exact hn.choose_spec
  have hh := h d (Q+C) (hd.mono fun _ ht => ht.1) δ hδ
  exact hh (hd.mono fun _ ht => ht.2.not_gt)

omit [l.NeBot] in
theorem balance (hC : ∀ᶠ n in l, ∑ j, (M n).w j ≤ C)
    (hγ : 0 ≤ γ) (h : Lower l M γ)
    (hv : Tendsto (fun n => (M n).value) l (𝓝 y)) : y ≤ γ := by
  by_contra! hy
  obtain ⟨x,hx,hx'⟩ := exists_between hy
  exact upper hC hγ h hx (hv.eventually (le_mem_nhds hx'))

end BeyondBox.Discs
