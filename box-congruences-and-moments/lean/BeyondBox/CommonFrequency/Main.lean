module

public import BeyondBox.CommonFrequency.Center
public import BeyondBox.CommonFrequency.Mirror
public import BeyondBox.CommonFrequency.Bridge
public import BeyondBox.CommonFrequency.Translated

/-!
# Shared frequency and exceptional multipliers

The explicit finite estimates are `unconditional`, `signed_uniform`,
and `subset_average`. Their power versions use
`controlled_eventually`. In particular `uniform_eventually` handles both
translations and `TwoTranslations.integer` recovers literal integer counts.

The continued fraction construction uses `digit_test` and
`blacklist_size_small`.
-/
