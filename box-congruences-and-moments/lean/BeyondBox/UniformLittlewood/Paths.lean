module

public import BeyondBox.UniformLittlewood.Tree

/-!
# C10. Paths through the retained cells avoid every late constraint
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.UniformLittlewood

variable {A : Schedule} {u : Node A} {x : Input} {y : ℝ}

theorem follows_exists (u : Node A) (x : Input) : ∃ y : ℝ, Follows u x y := by
  let v := fun i : ℕ => (advance^[i] (u,x)).1
  let a := fun i : ℕ => (v i).z / (2:ℝ)^(v i).n
  let b := fun i : ℕ => ((v i).z + 1) / (2:ℝ)^(v i).n
  have h (i : ℕ) : a i ≤ b i := div_le_div_of_nonneg_right
    (by linarith : (v i).z ≤ (v i).z+1) (by positivity)
  have hm : Antitone (fun i : ℕ => (v i).cell) := by
    apply antitone_nat_of_succ_le
    intro i
    unfold v
    rw [Function.iterate_succ_apply']
    exact Node.subset _ (Node.fits _ _)
  have hab (i j : ℕ) : a i ≤ b j := by
    let k := max i j
    have ha : a k ∈ (v k).cell := by rw [Node.cell_eq]; exact ⟨le_rfl,h k⟩
    have hi := hm (show i ≤ k from le_max_left _ _) ha
    have hj := hm (show j ≤ k from le_max_right _ _) ha
    change a k ∈ (v i).cell at hi
    change a k ∈ (v j).cell at hj
    rw [Node.cell_eq] at hi hj
    exact hi.1.trans hj.2
  refine ⟨sSup (Set.range a),fun i => ?_⟩
  rw [Node.cell_eq]
  refine ⟨le_csSup ⟨b 0,?_⟩ ⟨i,rfl⟩, csSup_le (Set.range_nonempty a) ?_⟩
  · rintro _ ⟨j,rfl⟩
    exact hab j 0
  · rintro _ ⟨j,rfl⟩
    exact hab j i

theorem Follows.avoids (h : Follows u x y) : y ∉ u.T :=
  u.avoids (u.fits x) h.next.here

theorem Follows.misses (h : Follows u x y) : ∀ k ≥ u.n, y ∉ A.P k := by
  intro k hk
  suffices hh : ∀ m : ℕ, ∀ (v : Node A) (w : Input), Follows v w y →
      v.n ≤ k → k < v.n+m → y ∉ A.P k from
    hh (k+1) u x h hk (by omega)
  intro m
  induction m with
  | zero => intro v w _ _ _; omega
  | succ m ih =>
    intro v w h' hv hv'
    have hl := A.large v.n v.late
    by_cases hh : k < v.n + A.L v.n
    · intro hy
      apply h'.next.avoids
      exact ⟨k-v.n,mem_range.mpr (by omega),by rwa [Nat.add_sub_of_le hv]⟩
    exact ih (v.next w) _ h'.next (le_of_not_gt hh)
      (by change k < v.n + A.L v.n + m; omega)

/-- The first differing digits separate two infinite paths proportionately
to the distance between their ranks. -/
theorem Follows.apart {x' : Input} {y' : ℝ} (h : Follows u x y) (h' : Follows u x' y')
    (hi : digit u.radix x < digit u.radix x') :
    |(x:ℝ)-x'| ≤ 8 * (2^u.n * |y-y'|)^A.s := by
  let i := digit u.radix x
  let j := digit u.radix x'
  have hj : 2*j < u.allowed.card :=
    (Nat.mul_lt_mul_of_pos_left (u.fits x') (by decide : 0 < 2)).trans_le u.enough
  have hg : (alternate u.allowed i:ℝ)+2*(j:ℝ) ≤ (alternate u.allowed j:ℝ)+2*(i:ℝ) := by
    exact_mod_cast alternate_gap hi.le hj
  have hx : 2^(u.n+A.L u.n) * y ≤ 2^(A.L u.n) * u.z + alternate u.allowed i + 1 :=
    h.next.here.2
  have hx' : 2^(A.L u.n) * u.z + alternate u.allowed j ≤ 2^(u.n+A.L u.n) * y' :=
    h'.next.here.1
  have h₀ : (i:ℝ)+1 ≤ j := by exact_mod_cast hi
  have h₁ : (j:ℝ)-i ≤ 2^(A.L u.n)*(2^u.n*|y-y'|) := by
    rw [← mul_assoc,mul_comm ((2:ℝ)^(A.L u.n)),← pow_add]
    have hh := mul_le_mul_of_nonneg_left (neg_le_abs (y-y'))
      (show (0:ℝ) ≤ 2^(u.n + A.L u.n) by positivity)
    linarith
  have h₂ : (u.radix:ℝ) * |(x:ℝ)-x'| ≤ 2*((j:ℝ)-i) := digits_apart hi
  have he : (2:ℝ)^(A.L u.n) = 4*(u.radix:ℝ) := by exact_mod_cast u.radix_eq.symm
  rw [he] at h₁
  have h₃ : |(x:ℝ)-x'| ≤ 8*(2^u.n * |y-y'|) := by
    apply le_of_mul_le_mul_left _ (show 0 < (u.radix:ℝ) by
      exact_mod_cast (by have := u.radix_two; omega : 0 < u.radix))
    linarith
  have h₄ : 2^u.n * |y-y'| ≤ 1 := by
    rw [← abs_of_pos (by positivity : (0:ℝ) < 2^u.n),← abs_mul,mul_sub,abs_le]
    constructor <;> linarith [h.here.1,h.here.2,h'.here.1,h'.here.2]
  exact h₃.trans (mul_le_mul_of_nonneg_left
    (Real.self_le_rpow_of_le_one (by positivity) h₄ A.small.le) (by norm_num))

end BeyondBox.UniformLittlewood
