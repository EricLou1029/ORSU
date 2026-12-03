# Proof correspondence

For the Lean declarations corresponding to each result, see the [proof index](../RESULTS.md).

| Topic | Formal argument |
|---|---|
| Spectral window upper bound | Lean projects the observations and targets, applies the recovery estimate at noise radius `2 ε`, and uses reflection to control the omitted tail. This proves the spectral window bounds. The manuscript’s intermediate estimate `3 r₁ + R` uses the optimal linear risk on a restricted covariance class at radius `2 ε / 3`. That specific intermediate estimate is outside the scope of the Lean result. [Window bound](../Paper/NoiseWindowBound.lean) · [Transfer](../Paper/NoiseWindowTransfer.lean) |
| Flat-vector estimate | The manuscript compresses a Fourier multiplier to obtain a matrix with zero diagonal. The Lean proof obtains the flat-vector estimate and the resulting lower bound from the cross Gram matrix of two orthonormal systems, with diagonal `2 / π`. [Gram construction](../Paper/TriangularLower.lean) · [Flat-vector estimate](../Paper/FlatTriangle.lean) · [Diagonal check](../checks/main/Readback.lean) |

## Statement checks

- The spectral bounds use enumerations of the retained, deep-tail and window indices. A [statement check](../checks/main/SourceChecks.lean) constructs the required enumerations from the covariance model.
- The [joint moment decoder check](../checks/main/AppendixF.lean) quantifies over every optimal multiplier. Additional checks cover [two-level covariance models](../checks/main/AppendixC.lean), [the second derivative of the squared semiaxis](../checks/main/AxisDerivative.lean) and [simultaneous reporting intervals](../checks/main/OrdinaryIntervals.lean).
- The Lean proof of the multiscale triangular estimate uses a discrete dyadic grid. The continuous interpolation in the paper and some intermediate steps in the covariance comparison have no direct formal counterparts. The sharpness of the general Euclidean projection constant is a result cited in the paper.
- The [clipping estimate](../Paper/SolidGaugeClipping.lean#L84) applies to coordinatewise solid gauges. The separated-top-eigenvalue argument includes the [convex hull identity](../Paper/RankOneHullEquality.lean#L30) and the [planar projection identity](../Paper/RankOnePlaneEquality.lean#L173).
