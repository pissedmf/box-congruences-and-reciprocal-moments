module

public import BeyondBox.SymmetricCover.Exponents

/-!
# The negative character cancellation certificate
-/

@[expose] public section

noncomputable section

open BeyondBox.SymmetricCover.Piece
open scoped Classical

namespace BeyondBox.SymmetricCover

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem initialMinus (x : ℝ) :
    total initial (pieces true) x = lowMinus.value x := by
  norm_num [pieces, piecesFor, acceleration, total, initial, trunc, argument, sign,
    lowMinus, Sparse.value]
  ring

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
private theorem identityMinus (x : ℝ) :
    x * numMinus.d x - (1 + numMinus.value x) * lowMinus.value x =
      x ^ 50 * remMinus.value x := by
  norm_num [numMinus, lowMinus, remMinus, Sparse.d, Sparse.value]
  ring

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
theorem certMinus : LogCertificate numMinus remMinus (pieces true) where
  degrees := by decide
  small := by decide
  bound := by decide
  positive := by decide
  cost := by decide
  algebra := fun x => by rw [initialMinus]; exact identityMinus x

end BeyondBox.SymmetricCover
