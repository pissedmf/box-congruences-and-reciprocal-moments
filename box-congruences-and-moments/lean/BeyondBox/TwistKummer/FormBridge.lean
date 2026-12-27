module

public import BeyondBox.TwistKummer.Samples
public import BeyondBox.RadicalBound.Blowup

/-!
# Compatible blowup presentations for primitive binary covers
-/

@[expose] public section

noncomputable section

open BeyondBox.RadicalBound
open scoped Classical

namespace BeyondBox.TwistKummer.BinaryForm


variable {g : ℕ} (F : BinaryForm g)

def form : Form F.height F.size (2*g+2) where
  rep := Subtype.val
  injective := Subtype.val_injective
  primitive x := x.property.1
  measured _ := rfl
  coeff := Pair.coefficients (2*g+2) F.poly
  value x := congrArg Int.natAbs (F.coeff_value x.val)
  pos x := Int.natAbs_pos.mpr x.property.2

/-- The prime contacts and branch data on the line and on the
iterated blowups are supplied once for each form. -/
def model (P : Presented F.form (2*g+2)) : F.Model :=
  P.models (j := 2) (by norm_num)

end BeyondBox.TwistKummer.BinaryForm
