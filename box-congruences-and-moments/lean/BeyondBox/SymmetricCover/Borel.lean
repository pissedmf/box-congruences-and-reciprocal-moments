module

public import BeyondBox.SymmetricCover.PadicLaw

/-!
# Canonical Borel structure for the two exceptional places
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Classical

namespace BeyondBox.SymmetricCover.PadicBorel

scoped instance measurable {p : ℕ} [Fact p.Prime] : MeasurableSpace ℤ_[p] := borel _

scoped instance borelSpace {p : ℕ} [Fact p.Prime] : BorelSpace ℤ_[p] := ⟨rfl⟩

end BeyondBox.SymmetricCover.PadicBorel
