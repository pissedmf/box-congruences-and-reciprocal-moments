module

public import BeyondBox.DigitPath.Address
public import BeyondBox.DigitPath.Growth

/-!
# Paths induced by deterministic node rules and real addresses
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


namespace Law

variable (A : Law)

def walk (g : Node → ℕ) : ℕ → Node
  | 0 => root
  | n+1 => A.child (walk g n) (g (walk g n))

def digits (g : Node → ℕ) (n : ℕ) := g (A.walk g n)

theorem walk_level (g : Node → ℕ) (n : ℕ) : (A.walk g n).level = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem walk_frame (g : Node → ℕ) (n : ℕ) : (A.walk g n).p = cf (A.digits g) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (A.walk g n).p.advance (A.digits g n) = _
    rw [ih,cf]

theorem walk_valid (g : Node → ℕ) (h : ∀ v, A.Legal v → g v ∈ A.kids v) (n : ℕ) :
    A.Legal (A.walk g n) := by
  induction n with
  | zero => exact Legal.root
  | succ n ih => exact ih.step (h _ ih)

theorem digits_valid (g : Node → ℕ) (h : ∀ v, A.Legal v → g v ∈ A.kids v) :
    A.Valid (A.digits g) := by
  intro n
  have hv := h _ (A.walk_valid g h n)
  rwa [kids,A.walk_level] at hv

def stationed (x : ℝ) := A.walk (A.read x)

def path (x : ℝ) := A.digits (A.read x)

def imageValue (x : ℝ) := value (A.path x)

variable {A} {x : ℝ}

theorem station (A : Law) (hx : x ∈ root.room) (n : ℕ) :
    A.Legal (A.stationed x n) ∧ x ∈ (A.stationed x n).room := by
  induction n with
  | zero => exact ⟨Legal.root,hx⟩
  | succ n ih =>
    have hs := ih.1.read_spec ih.2
    exact ⟨ih.1.step hs.1,hs.2⟩

theorem path_valid (A : Law) (hx : x ∈ root.room) : A.Valid (A.path x) := by
  intro n
  have ht := A.station hx n
  have hu := (ht.1.read_spec ht.2).1
  rwa [kids,stationed,A.walk_level] at hu

theorem image_mem (A : Law) (hx : x ∈ root.room) (n : ℕ) :
    A.imageValue x ∈ closedCell (A.stationed x n).p := by
  rw [stationed,A.walk_frame]
  exact (A.path_valid hx).inside n

variable {v : Node}

theorem Legal.from_root (h : A.Legal v) : v.room ⊆ DigitPath.root.room := by
  induction h with
  | root => exact Set.Subset.rfl
  | step h hj ih => exact (h.sub hj).trans ih

theorem Legal.station_eq (h : A.Legal v) (hx : x ∈ v.room) :
    A.stationed x v.level = v := by
  induction h with
  | root => rfl
  | @step v h j hj ih =>
    change A.child (A.stationed x v.level) (A.read x (A.stationed x v.level)) = _
    rw [ih (h.sub hj hx),h.read_eq hj hx]

theorem Legal.limit_mem (h : A.Legal v) (hx : x ∈ v.room) :
    A.imageValue x ∈ closedCell v.p := by
  have ht := A.image_mem (h.from_root hx) v.level
  rwa [h.station_eq hx] at ht

theorem Legal.rat_eq (h : A.Legal v) (hx : x ∈ v.room) :
    rat (A.path x) v.level = frac v.p := by
  change frac (cf (A.digits (A.read x)) v.level) = _
  rw [← walk_frame]
  exact congrArg (fun z : Node => frac z.p) (h.station_eq hx)

end Law

end BeyondBox.DigitPath
