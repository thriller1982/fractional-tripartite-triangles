# Verification record

## Checks reported by the original cloud environment

- Lean 4.37.0 (commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`).
- Mathlib v4.37.0 (commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`).
- `lake build Challenge Solution Tripartite.Sharpness` completed. The sole
  intentional `sorry` is in the independent Challenge module; it does not
  occur in or feed the proved Solution. The main theorem and each of the
  three sharpness declarations print only the standard axioms
  `propext`, `Classical.choice`, and `Quot.sound`.
- Lean's Comparator accepted the exported Challenge and Solution as matching
  and passed its axiom check. Its full sandboxed run did not finish on this
  host: bubblewrap could not mount its filesystem layout or start its network
  namespace. The direct kernel rechecks used the same exported Solution.
- This is a local verification record, not a Palomar registry result, paper
  review, or GitHub submission.

For the selected main theorem, direct Lean kernel re-import exited
successfully and the independent `con-ron` checker accepted 19,855
exported declarations. The sources in this bundle do not rely on
`native_decide` or any custom axiom.

## Branch checks

[Lean verification](../.github/workflows/verify.yml) builds the challenge, solution, sharpness and threshold modules and checks seven axiom lists. [Full preflight](../.github/workflows/palomar-preflight.yml) runs the Palomar pipeline on the main theorem in the maintainer's repository. It does not submit a registry entry. The v1.1.0 release report predates the threshold module. For local reproduction follow the [build instructions](README.md).
