module

public import BeyondBox.RankAssembly.Packet

/-!
# Choosing the slack or binding calculation from the actual labels
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.TwistRank BeyondBox.TwistParameters OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.RankAssembly.Packet

variable {E : Cubic} {r : ℕ} {pos : Bool} {K A : Type}
    {L : Charts E r pos K A} {c : ℝ} {s : Finset (Model E r pos)} {j : K × ℝ}
    (P : Packet L c s j)


def m (a : P.J) := a.val.1.shape.degree

def Slack := ∃ a : P.J, (P.m a : ℝ) * j.2 < 4*c

theorem rate (hL : L.shape = modelShape E r pos) (a : P.J) :
    j.2 = min (2 / (P.n:ℝ)) (4*c / P.m a) := by
  have h : L.tag c a.val.1 = j := (mem_filter.mp (P.member a)).2
  have hd : 1 / ((a.val.1.shape.genus:ℝ) + 1) = 2 / (P.n:ℝ) := by
    rw [P.genus a]
    push_cast
    field_simp
  rw [← congrArg Prod.snd h]
  unfold Atlas.tag
  rw [hL]
  exact congrArg (fun x => min x (4*c / P.m a)) hd

variable [Nonempty P.J]

theorem six (hr : 2 ≤ r) : 6 ≤ P.n := by
  let a := Classical.arbitrary P.J
  rw [P.genus a]
  have h := a.val.1.shape.rank_le
  omega

include P in
theorem positive (hc : 0 < c) :
    0 < j.2 := by
  let a := Classical.arbitrary P.J
  have h : L.tag c a.val.1 = j := (mem_filter.mp (P.member a)).2
  exact (L.shape a.val.1).rate_pos hc |>.trans_eq (congrArg Prod.snd h)

theorem transition (hL : L.shape = modelShape E r pos) (hr : 2 ≤ r) :
    j.2 * (P.n:ℝ) ≤ 2 := by
  have hn : 0 < (P.n:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 6) (P.six hr)
  rw [P.rate hL (Classical.arbitrary P.J)]
  exact (le_div_iff₀ hn).mp (min_le_left _ _)

theorem slack_exponent (hL : L.shape = modelShape E r pos) (hr : 2 ≤ r)
    (a : P.J) (ha : (P.m a : ℝ) * j.2 < 4*c) : j.2 * (P.n:ℝ) = 2 := by
  have hm : j.2 < 4*c / (P.m a:ℝ) :=
    (lt_div_iff₀ a.val.1.shape.degree_pos).mpr (by rwa [mul_comm])
  have hn : 0 < (P.n:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 6) (P.six hr)
  have he := P.rate hL a
  rw [he] at hm
  have hlt := (min_lt_iff.mp hm).resolve_right (lt_irrefl _)
  rw [he,min_eq_left hlt.le,div_mul_cancel₀ _ hn.ne']

omit [Nonempty P.J] in
theorem binding (hL : L.shape = modelShape E r pos) (h : ¬ P.Slack) (a : P.J) :
    (P.m a:ℝ) * j.2 = 4*c := by
  have he := (P.rate hL a).le.trans (min_le_right _ _)
  have hv := (le_div_iff₀ a.val.1.shape.degree_pos).mp he
  rw [mul_comm] at hv
  exact le_antisymm hv (le_of_not_gt (fun hx => h ⟨a,hx⟩))

def degrees (hL : L.shape = modelShape E r pos) (hc : 0 < c) (h : ¬ P.Slack) :
    Degrees P.J (Fin r) := by
  let a := Classical.arbitrary P.J
  have hm (b : P.J) : P.m b = P.m a := by
    have hβ := P.positive hc
    exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ hβ.ne'
      ((P.binding hL h b).trans (P.binding hL h a).symm))
  exact {
    m := P.m a
    positive := Nat.cast_pos.mp a.val.1.shape.degree_pos
    degree := fun b i => (b.val.1.maps i).degree
    upper := fun b i => (b.val.1.upper i).trans_eq (hm b)
    attained := fun b => by
      obtain ⟨i,hi⟩ := b.val.1.attained
      exact ⟨i,hi.trans (hm b)⟩ }

/-- The bounded height comparison from a single slack tuple controls the
entire union at this tag. -/
theorem from_slack (hL : L.shape = modelShape E r pos) (hr : 2 ≤ r) (hc : 0 < c)
    (v : TruncatedHeightInequality) (h : P.Slack) (bw : RankSlack.BW P.f P.n pos)
    (hu : ∀ a : P.J, ∃ B : ℝ, ∀ w i, 2 * P.point w a i ≤
      ((a.val.1.maps i).degree:ℝ) * Real.log (Binary.H w) + B) :
    Reduction P.accepted Binary.H j.2 := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨B,hB⟩ := hu a
  refine RankSlack.slack (u := fun w i => P.point w a i) (bad := P.bad) (B := B)
    (P.six hr) P.lower P.upper P.simple P.sign bw P.models v (P.positive hc)
    (P.slack_exponent hL hr a ha) a.val.1.shape.degree_pos ha ?_ ?_ ?_
  · exact fun _ _ hw => (P.exact_test.mp hw).2.1
  · intro w i
    have hl : 0 ≤ Real.log (Binary.H w) := Real.log_nonneg (Binary.one_le_height w.property.1)
    exact (hB w i).trans (add_le_add_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (a.val.1.upper i)) hl) _)
  · exact fun _ _ hb hx ht => P.exact_test.mpr ⟨hb,hx,a,ht⟩

end BeyondBox.RankAssembly.Packet
