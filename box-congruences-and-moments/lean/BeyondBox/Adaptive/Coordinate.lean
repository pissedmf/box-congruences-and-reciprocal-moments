module

public import BeyondBox.Adaptive.Missing

/-!
# Ordinary estimates for every one of the adaptive cutoffs
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins
open Tail (top gap)

namespace Thin

variable {A B C D X J V U H P β Δ δ ε K W R b k t : ℝ}
  {s : Finset Point} {r : ℚ} {p i n j : ℕ} {v : Point}

open BeyondBox.Pairs.Dilation (sample tile)
open scoped Topology

variable {c u F Z Y q : ℝ} {S T E M : Finset ℕ} {w m d : ℕ}
  {L : Finset (ℕ × ℕ)}

open PrimeSum Buckets
open scoped ContDiff

def oneError (C K W J ε : ℝ) := movedError C K J ε (loss W (base ε J))

def trouble (l : Slice ε J) (bad : ℕ → Prop) (x : Pair) :=
  ((x.1*x.2).divisors.card:ℝ) ≤ exp (20*J) ∧ l.belongs x.1 x.2 ∧ bad x.1

variable (g : Setup C X J H ε K c u r M) (h : Sides C X J A B)
    (hC : C ≤ exp J) (a : Average W) (hw : 1 ≤ W) (mt : Mertens) (l : Slice ε J)
include g h l

theorem Setup.covers (P : ℝ) (_hp : 1 ≤ P) (hu : P ≤ exp (exp l.z)) :
    l.fixed ⊆ primesTo (A/P) := by
  have hj := g.jp
  have hh : 2*stop ε J + 2*J ≤ log X := by
    nlinarith [g.room,g.big,g.lo,g.upper]
  have hy : exp (J-l.q) ≤ log X/2 := by
    rw [exp_sub,g.time]
    exact div_le_div_of_nonneg_left (log_pos g.base).le (by norm_num) l.large_exp.le
  have hi : exp (exp (J-l.q)) ≤ A/P := by
    have hv : 0 < P := zero_lt_one.trans_le _hp
    rw [le_div_iff₀ hv]
    refine (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans (le_trans ?_ h.low)
    rw [le_div_iff₀ (exp_pos _),← exp_add,← exp_add,← le_log_iff_exp_le g.xp]
    linarith [l.ceiling]
  intro p hp
  obtain ⟨hp,hu⟩ := l.high hp
  have ht : (p:ℝ) < exp (exp (J-l.q)) := (log_lt_iff_lt_exp (by exact_mod_cast hp.pos)).mp hu
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,Nat.le_floor (ht.le.trans hi)⟩,hp⟩

include hC hw in
theorem Setup.trouble_bound {bad : ℕ → Prop}
    (hm : RareAfter A (start ε J) (exp l.z) (loss W l.q) bad) :
    Counts (Size.box M ⌊A⌋₊ ⌊B⌋₊) (trouble l bad) ((X/H)*oneError C K W J ε) := by
  intro L hs ht
  have he : ∀ x ∈ L, Exception M A B J (start ε J) (exp l.z) bad x := by
    intro x hx
    exact ⟨hs hx,(ht x hx).1,(ht x hx).2.1.1,(ht x hx).2.2⟩
  refine (g.summed h hC l.ceiling (loss_nn hw _) hm he).trans ?_
  have h₀ := g.xp
  have h₁ := g.hp
  have h₂ := g.cp'
  have h₃ := g.jp
  have h₄ := l.up
  have h₅ := zero_lt_one.trans_le hw
  have hi : -l.q/100000000 ≤ -(base ε J)/100000000 := by linarith [l.large]
  unfold oneError movedError loss decay
  gcongr

include hC a hw mt in
theorem Setup.atypical :
    Counts (Size.box M ⌊A⌋₊ ⌊B⌋₊) (trouble l (fun i => ¬l.standard i))
      (X/H * (9999*oneError C K W J ε)) := by
  have ha := g.trouble_bound h hC hw l
    (g.many h hC l.ceiling a hw mt (g.covers h l) l.qp.le (l.mass_fixed mt))
  let small (j : BoxIndex) (i : ℕ) := distinct (l.bin j) i < 0.9995*l.q
  have hb (j : BoxIndex) : Counts (Size.box M ⌊A⌋₊ ⌊B⌋₊) (trouble l (small j))
      (X/H * oneError C K W J ε) := by
    have hh (P) (hp : 1 ≤ P) (hu : P ≤ exp (exp l.z)) : l.bin j ⊆ primesTo (A/P) :=
      fun _ h' => g.covers h l P hp hu (mem_union_right _ (l.bin_le j h'))
    exact g.trouble_bound h hC hw l (g.few h hC l.ceiling a hw mt
      (fun _ h' => l.band_le (l.bin_le j h')) hh l.qp.le
      (by linarith [(abs_le.mp (l.exact_width mt j)).1]))
  have he := ha.add (Counts.union (R:=fun j => trouble l (small j)) hb)
  rw [show Fintype.card BoxIndex = 9998 from Fintype.card_fin _] at he
  push_cast at he
  rw [show X/H*(9999*oneError C K W J ε) = X/H*oneError C K W J ε +
    9998*(X/H*oneError C K W J ε) by ring]
  apply he.mono
  intro x _ hx
  obtain ⟨ht,hb,hn⟩ := hx
  unfold Slice.standard at hn
  by_cases h' : tau l.fixed x.1 ≤ exp (16*l.q)
  · obtain ⟨j,hj⟩ := not_forall.mp (fun hh => hn ⟨h',hh⟩)
    exact Or.inr ⟨j,ht,hb,lt_of_not_ge hj⟩
  exact Or.inl ⟨ht,hb,lt_of_not_ge h'⟩

end Thin

end BeyondBox.Pairs
