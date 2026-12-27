module

public import BeyondBox.CurveValuation.Code
public import Mathlib.Order.Filter.Curry
public import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# An auxiliary scale slower than every original null sequence
-/

@[expose] public section

noncomputable section

open Filter BeyondBox.Size
open scoped Classical Topology

namespace BeyondBox.CurveValuation

/-- A finite list of quantities to control, a scale index and a
finite-contact problem. The contact index is the inner limit. -/
abbrev Stage (ι K : Type) := (Finset K × ℕ) × ι

namespace Stage

variable {ι K : Type}

def active (s : Stage ι K) := s.1.1
def index (s : Stage ι K) := s.2
def rho (s : Stage ι K) : ℝ := 1 / ((s.1.2:ℝ)+1)

theorem pos (s : Stage ι K) : 0 < rho s := by unfold rho; positivity

def inner (U : Stream ι) (K : Type) : Filter (Stage ι K) :=
  Filter.curry atTop U.l

instance proper (U : Stream ι) (K : Type) : (inner U K).NeBot := by
  apply Filter.neBot_iff.2
  intro h
  have hh : ∀ᶠ _ in inner U K, False := by rw [h]; simp
  rw [inner,eventually_curry_iff] at hh
  obtain ⟨_,he⟩ := hh.exists
  exact he.exists.choose_spec

def ultra (U : Stream ι) (K : Type) := Ultrafilter.of (inner U K)

abbrev l (U : Stream ι) (K : Type) : Filter (Stage ι K) := ultra U K

theorem lift {U : Stream ι} {P : Stage ι K → Prop}
    (h : ∀ᶠ a in (atTop : Filter (Finset K × ℕ)), ∀ᶠ i in U.l, P (a,i)) :
    ∀ᶠ s in l U K, P s :=
  (show ∀ᶠ s in inner U K, P s from eventually_curry_iff.mpr h).filter_mono
    (Ultrafilter.of_le _)

theorem project (K : Type) {U : Stream ι} {P : ι → Prop} (h : ∀ᶠ i in U.l, P i) :
    ∀ᶠ s in l U K, P (index s) := lift (Eventually.of_forall fun _ => h)

theorem contains (U : Stream ι) (x : K) :
    ∀ᶠ s in l U K, x ∈ active s := by
  apply lift
  filter_upwards [eventually_ge_atTop (({x}:Finset K),0)] with a ha
  exact Eventually.of_forall fun _ => ha.1 (Finset.mem_singleton_self _)

theorem tends (U : Stream ι) (K : Type) :
    Tendsto rho (l U K) (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro t ht
    exact Eventually.of_forall fun s => ht.trans (pos s)
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_gt (1/t)
  apply lift
  filter_upwards [eventually_ge_atTop ((∅:Finset K),n)] with a ha
  refine Eventually.of_forall fun i => ?_
  have hg : (n:ℝ) ≤ a.2 := by exact_mod_cast ha.2
  change 1 / ((a.2:ℝ)+1) < t
  rw [div_lt_iff₀ (by positivity),mul_comm]
  exact (div_lt_iff₀ ht).mp (by linarith)

theorem slower (K : Type) {U : Stream ι} {f : ι → ℝ}
    (hf : Tendsto f U.l (𝓝 0)) :
    Tendsto (fun s => f (index s) / rho s) (l U K) (𝓝 0) := by
  refine (show Tendsto (fun s => f (index s) / rho s) (inner U K) (𝓝 0) from ?_).mono_left
    (Ultrafilter.of_le _)
  intro S hS
  apply eventually_curry_iff.mpr
  refine Eventually.of_forall fun a => ?_
  have h : Tendsto (fun i => f i / (1 / ((a.2:ℝ)+1))) U.l (𝓝 0) := by
    simpa only [zero_div] using hf.div_const (1 / ((a.2:ℝ)+1))
  exact h hS

end Stage

end BeyondBox.CurveValuation
