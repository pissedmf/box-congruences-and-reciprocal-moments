module

public import BeyondBox.FibreFamily.Original
public import BeyondBox.FibreFamily.Approximation

/-!
# One polynomial equation and its differentiated representatives
-/

@[expose] public section

noncomputable section

open Finset Filter Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size BeyondBox.Jet
open scoped Classical

namespace BeyondBox.FibreFamily

variable {ι : Type} {U : Stream ι} {d N : ℕ} {γ : Fin 2 → ℝ}
local instance : Module ℤ U.Limit := AddCommGroup.toIntModule _
local instance (i : ι) : Module ℤ (U.F i) := AddCommGroup.toIntModule _

namespace Sequence

variable (H : Sequence U d N γ) (Q : ∀ i, Control (H.site i))

def scalar (Q : ∀ i, Control (H.site i)) (e : Exponent) : U.Ring :=
  ⟨fun i => (H.site i).scalar (H.z i) e,by
    intro t ht
    filter_upwards [H.negligible (-t) (by linarith)] with i hi
    exact (U.D i).lower ((H.site i).scalar_bound (Q i) (H.gauss i) e) (by linarith)⟩

def equation (Q : ∀ i, Control (H.site i)) : Plane U.Limit :=
  ∑ e ∈ shape d, MvPolynomial.monomial e (U.take (H.scalar Q e))

theorem coeff (e : Exponent) : (H.equation Q).coeff e = U.take (H.scalar Q e) := by
  rw [equation,MvPolynomial.coeff_sum,sum_eq_single e]
  · rw [MvPolynomial.coeff_monomial,ite_eq_left rfl]
  · intro i _ hi
    rw [MvPolynomial.coeff_monomial,ite_eq_right hi.symm]
  intro he
  have hh : H.scalar Q e = 0 := by
    apply Subtype.ext
    funext i
    have hs : e ∉ (H.site i).equation.support := fun h => he ((H.site i).support (Q i) h)
    change (H.site i).scalar (H.z i) e = 0
    rw [Contact.scalar,MvPolynomial.notMem_support_iff.mp hs]
    simp
  simp [hh]

theorem killed (e : Exponent) : H.source.direction.main ((H.equation Q).coeff e) = 0 := by
  let L := H.source.samples.data
  rw [H.coeff Q]
  change L.main.act _ = _
  rw [Action.induced]
  have hm : L.main.move (H.scalar Q e) = 0 := by
    apply Subtype.ext
    funext i
    have hi := L.belongs i
    exact (H.site i).scalar_fixed (hi.kills _ (Set.mem_insert _ _)) hi.fixed e
  rw [hm,map_zero]

def evaluation (Q : ∀ i, Control (H.site i)) : U.Ring :=
  ∑ e ∈ shape d, H.scalar Q e *
    ((H.source.coordinate 0)^(e 0) * (H.source.coordinate 1)^(e 1))

theorem read_evaluation (i : ι) :
    U.read i (H.evaluation Q) = (H.site i).value (H.z i) := by
  rw [evaluation,map_sum,(H.site i).formula (Q i) (H.gauss i).exact_z.nz]
  apply sum_congr rfl
  intro e _
  rw [map_mul,map_mul,map_pow,map_pow]
  rfl

theorem evaluated : MvPolynomial.eval (fun j => U.take (H.source.coordinate j))
    (H.equation Q) = U.take (H.evaluation Q) := by
  rw [equation,evaluation,map_sum,map_sum]
  apply sum_congr rfl
  intro e _
  rw [MvPolynomial.eval_monomial,Finsupp.prod_pow,Fin.prod_univ_two,map_mul,
    map_mul,map_pow,map_pow]

theorem equation_jet (n : ℕ) :
    ∃ y : U.Ring, U.take y =
      jet H.source.direction.main n
        (MvPolynomial.eval (fun j => U.take (H.source.coordinate j)) (H.equation Q)) /
        (n.factorial:U.Limit) ∧
      ∀ᶠ i in U.l, ∃ p : Polynomial (H.A i),
        U.read i y = aeval (H.z i) p / (H.z i)^((d+1)*H.b i) ∧
        p.natDegree ≤ (4*d+3)*H.m i ∧ X^(H.m i+(d+1)*H.b i) ∣ p ∧
        ∀ c, (U.D i).high (p.coeff c) (-(((d:ℝ)+1)*(H.b i*(1/(H.m i:ℝ))))) := by
  let L := H.source.samples.data
  obtain ⟨x,hx,he⟩ := realized L.main (H.evaluation Q) n
  change U.take x = jet H.source.direction.main n _ at hx
  rw [H.evaluated Q,← hx]
  refine divide_approx x (Nat.factorial_pos n) H.grows one_pos
    (fun i y => ∃ p : Polynomial (H.A i),
      y = aeval (H.z i) p / (H.z i)^((d+1)*H.b i) ∧
      p.natDegree ≤ (4*d+3)*H.m i ∧ X^(H.m i+(d+1)*H.b i) ∣ p ∧
      ∀ c, (U.D i).high (p.coeff c) (-(((d:ℝ)+1)*(H.b i*(1/(H.m i:ℝ)))))) ?_
  filter_upwards [unit_scalar H.grows (Nat.factorial_pos n)] with i hn
  obtain ⟨p,hp,ha,hv,hd⟩ := (H.site i).representative (L.belongs i) (Q i) (H.poles i) n hn
  refine ⟨_,⟨p,rfl,hp,ha,hv⟩,?_⟩
  rw [he,H.read_evaluation Q]
  rw [show H.window.z i = H.z i from rfl] at hd
  rw [hd,sub_self]
  exact (U.D i).zero _

end Sequence

end BeyondBox.FibreFamily
