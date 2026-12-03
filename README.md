# Optimal Recovery under Subspace Uncertainty

Lean proofs for the paper *Optimal Recovery under Subspace Uncertainty* by Chengxiang Lou.

## Formalization

The [proof index](RESULTS.md) links each result to its Lean declarations. The [proof notes](docs/ERRATA-AND-DEVIATIONS.md) describe differences between the proofs in the paper and in Lean.

- [Paper](Paper/) contains the covariance model and the main recovery results.
- [ScalarPrice](ScalarPrice.lean) gives the geometric characterization of the cost of linear recovery for scalar targets.
- [Topology](Topology/PlateauTopology.lean) uses the Borsuk–Ulam theorem to prove Proposition 3.4.

## Verification

With Git, Python and Elan installed, run the following command from the repository root:

```sh
python verify.py --statements
```

This builds the Lean projects, replays the proofs in the kernel and runs the statement checks.
