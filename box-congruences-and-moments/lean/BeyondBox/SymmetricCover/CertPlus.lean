module

public import BeyondBox.SymmetricCover.Exponents

/-!
# The positive character cancellation certificate
-/

@[expose] public section

noncomputable section

open BeyondBox.SymmetricCover.Piece
open scoped Classical

namespace BeyondBox.SymmetricCover

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem initialPlus (x : ℝ) :
    total initial (pieces false) x = lowPlus.value x := by
  norm_num [pieces, piecesFor, acceleration, total, initial, trunc, argument, sign,
    lowPlus, Sparse.value]
  ring

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
private theorem identityPlus (x : ℝ) :
    x * numPlus.d x - (1 + numPlus.value x) * lowPlus.value x =
      x ^ 50 * remPlus.value x := by
  norm_num [numPlus, lowPlus, remPlus, Sparse.d, Sparse.value]
  ring

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
theorem certPlus : LogCertificate numPlus remPlus (pieces false) where
  degrees := by decide
  small := by decide
  bound := by decide
  positive := by decide
  cost := by decide
  algebra := fun x => by rw [initialPlus]; exact identityPlus x

end BeyondBox.SymmetricCover
