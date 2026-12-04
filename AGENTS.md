# Gimle Lean development

This package contains general mathematics, using Mathlib and Atlas. Do not import
application libraries, checker code, or generated application data. Reuse Atlas
results rather than maintaining copies. Keep provenance and original licenses.

Use feature branches, small changes and meaningful mathematical regressions.
Every Lean file is a `module`; exported imports are `public import`, with public
declarations in an `@[expose] public section`. Never add `sorry` or new axioms.
Check axiom reports; only `propext`, `Classical.choice` and `Quot.sound` are allowed.

Keep compatibility wrappers in consuming repositories. Review substantial
changes with mathematical, integration and content-boundary judges. Run the
relevant Lean checks before committing and stage files explicitly.
