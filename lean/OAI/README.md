# Euclidean Steinitz–Bergström formalization

The Lean sources in this directory come from the OpenAI Math Release,
commit [adc7f1241b42e322a6451854ab7e4b4c146bf78a](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/Steinitz).
They are distributed under the included Apache 2.0 license. Files
changed for the Lean 4.33 and Mathlib port carry a notice in the source.

The upstream result is the Euclidean signing theorem for all ordered
prefixes. The additional endpoint constraints and probabilistic
amplification are in the `KomlosSteinitz` namespace.
