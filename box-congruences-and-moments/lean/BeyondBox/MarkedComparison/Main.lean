module

public import BeyondBox.MarkedComparison.GridAtlas
public import BeyondBox.MarkedComparison.SubboxAtlas
public import BeyondBox.MarkedComparison.Endpoint

/-!
# Localised Titchmarsh sums. Comparison of the successful marked records

* `Layout.labelled_comparison` specialises this to the ordered residue lists in a box.
* `marked_from_external` uses ordinary maximal theta errors and the Hughes estimate.
* `marked_saving` gives a finite error bound under explicit numerical conditions.
* `success_comparison` records the individual error terms, before numerical savings.
* `Atlas.tuple_coupling` constructs a coupling from the complete record laws.

The Hughes and progression error hypotheses remain external analytic inputs.
-/
