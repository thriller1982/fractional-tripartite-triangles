# Fractional triangle decompositions of balanced tripartite graphs

Cloud formalization of Qingyong Liu, *Fractional triangle decompositions
of balanced tripartite graphs*, v1.0.0, DOI
[10.5281/zenodo.25649775](https://doi.org/10.5281/zenodo.25649775).
The source revision used is
[b370f89d4c499f92ef5004d46c3d0de42ac45793](https://github.com/thriller1982/fractional-tripartite-triangles/tree/b370f89d4c499f92ef5004d46c3d0de42ac45793).

The Comparator target is `FractionalTripartite.fractional_decomposition`.
It uses three Boolean adjacency matrices on `Fin n`; the orientation A → B → C → A
only selects a unique index for every cross-edge. Local balance makes the bounds
on the three outgoing degrees bounds on both partite degrees at every vertex.
The hypothesis `3 * n ≤ 4 * D` includes equality and avoids rounding or dividing
natural numbers. The weight function is zero outside the set of triangles.
This is the fractional conclusion, not an integer decomposition at equality or
a formalization of the asymptotic integer transfer.

## Verification commands

Requires the pinned Lean toolchain and a Linux installation with bubblewrap for
Comparator. From this directory:

```sh
lake exe cache get
lake build Challenge Solution Tripartite.Sharpness Threshold
lake env lean Audit.lean
lake comparator --paranoid --config comparator.json
```

`Challenge.lean` intentionally has a single statement placeholder; it is not
imported by the solution. Neither creating a local Comparator configuration nor
running it submits anything to Palomar or modifies the original repository.

## Sharpness and verification scope

`Tripartite/Sharpness.lean` machine-checks the two-half family:
`half_partSize`, `half_regular`, and `half_obstruction` give part size
(4q+4), local degree (3q+2), and nonexistence of fractional decomposition,
respectively. The limiting ratio is (3/4). This uses an equivalent indexing
of the construction in the paper (the paper's parameter is (q+1)).
[Threshold.lean](Threshold.lean) reindexes the obstruction on `Fin (4*q+4)`.
For any real c < 3/4 and any cutoff N, choose q ≥ N with (3−4c)(q+1) > 1.
Then 3q+2 > c(4q+4). Thus `arbitrarily_large_obstructions` rules out
each smaller constant. Together with `endpoint_sufficient`, this proves
`fractional_threshold_eq` for the infimum defined in the paper.

Comparator targets the original upper bound. Lean audits the sharpness and
threshold declarations separately. The literature transfer
to asymptotic integral decompositions and Latin-square completion is not
formalized here.

The formalization was checked with Lean 4.37.0 and the pinned Mathlib.
See [VERIFICATION.md](VERIFICATION.md) for exactly which Comparator stages and kernel checks
were run. Local verification is not registration or editorial review.

The original manuscript and its attribution notice are retained in
[the original LaTeX file](../fractional-tripartite-triangles.tex). The source repository identifies the manuscript as CC BY 4.0.
The Lean development was produced with AI assistance for the author; see the
provenance and scope in `formalization.yaml`.
