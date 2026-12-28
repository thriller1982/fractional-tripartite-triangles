# Fractional triangle decompositions of balanced tripartite graphs

**Qingyong Liu** · [ORCID 0009-0005-9968-512X](https://orcid.org/0009-0005-9968-512X) · [Version 1.2.0](https://doi.org/10.5281/zenodo.25654564) · 26 December 2026

[Read the paper (PDF)](fractional-tripartite-triangles.pdf) · [LaTeX source](fractional-tripartite-triangles.tex)

For every positive integer n, suppose each vertex in a balanced tripartite graph has equally many neighbours in the two other parts, at least 3n/4 in each. The paper proves that nonnegative weights can be assigned to the triangles so that the weights covering each edge sum to one. A family of examples shows that the constant 3/4 is sharp.

The proof optimizes a linear functional with a quartic penalty over nonnegative circulations. The transfer theorem of Barber, Kühn, Lo, Osthus and Taylor then yields the asymptotic Daykin–Häggkvist conjecture. The integral conclusion requires positive slack.

## Lean 4 formalization

The [original preprint](https://doi.org/10.5281/zenodo.25649775) and LaTeX source are unchanged. [Version 1.1.0](https://doi.org/10.5281/zenodo.25653957) introduced the following machine-checked results.

- [Solution.lean](Lean/Solution.lean) proves `FractionalTripartite.fractional_decomposition` at the non-strict bound for every part size.
- [Sharpness.lean](Lean/Tripartite/Sharpness.lean) proves the size, regularity and obstruction for a family with part size 4q+4 and degree 3q+2. The ratios approach 3/4 from below.

## Exact fractional threshold

Version 1.2.0 proves that the exact fractional threshold is **3/4**. [Threshold.lean](Lean/Threshold.lean) defines the threshold as the infimum of the constants that suffice for all sufficiently large part sizes. It proves `fractional_threshold_eq` by combining the endpoint result with counterexamples beyond every size cutoff for each smaller constant. Version 1.2.0 covers the fractional results. The [separate Lean project](https://github.com/thriller1982/asymptotic-daykin-haggkvist) proves the integral transfer application and the asymptotic Daykin–Häggkvist conjecture with positive slack ([Zenodo v1.0.0](https://doi.org/10.5281/zenodo.25702999)).

[Build instructions](Lean/README.md) · [Lean verification](https://github.com/thriller1982/fractional-tripartite-triangles/actions/workflows/verify.yml) · [Palomar preflight](https://github.com/thriller1982/fractional-tripartite-triangles/actions/workflows/palomar-preflight.yml)

Every push and pull request checks the release files, builds the Lean modules and audits seven declarations. CI compares the three threshold definitions between the challenge and proof. The full preflight checks both theorem statements and their proofs on the release branch or by manual dispatch. It does not register the project with Palomar.

## Rebuild

Run `pdflatex fractional-tripartite-triangles.tex` twice to resolve references.

## Acknowledgements

I thank Ben Barber, Daniela Kühn, Allan Lo, Deryk Osthus and Amelia Taylor (BKLOT) for the transfer theorem and the reduction to partial Latin square completion. I thank Juan Pablo Traverso Gianini for formalizing the tripartite transfer and the Latin square reduction in Lean.

## Provenance and license

OpenAI Codex (GPT-6.3 Astra) developed the proof and drafted the manuscript in response to the author's problem statement. A ChatGPT agent produced the initial Lean formalization. OpenAI Codex added the threshold proof and verification checks. AI tools also assisted with internal checks and release preparation. This preprint has not undergone external peer review.

© 2026 Qingyong Liu. The manuscript, original Lean code and documentation are licensed under [CC BY 4.0](LICENSE). External dependencies retain their own licenses.
