# Proposition `prop: regularity ball`: field-based bounds (2026-09-25)

`MMNNTrain/Paper/RegularityBall.lean` proves the Jacobian component of the
paper proposition directly from the initialized whole-ball first-field event
and projected-row energy. The initial output amplitudes contribute a
dimension-free hidden-response energy `(T + H)²`; the moving amplitude
contributes `R Q` by operator-norm Cauchy--Schwarz. Consequently the actual
network first variation has the ballwise energy bound

`J² = 1 + n + 2 (n + 1) ((T + H)² + R Q)`.

The targeted `lake env lean` source check passed under Lean 4.34.0-rc2;
`#print axioms` on the two headline declarations lists only `propext`,
`Classical.choice`, and `Quot.sound`, and the file has no `sorry` or `admit`.
This removes the artificial `O(n² log n)` Jacobian scale from the prior
coarse ball cap. The same source module now proves the pointwise network
Hessian bound

`2 sqrt(R(n+1)) + (n+1)(Tmatrix + H + sqrt(F Q))`,

using the initialized matrix-field event, projected-row energy, row-fourth
control, and amplitude-displacement energy. Targeted `lake env lean` passed
again; the Hessian declaration also lists only the three standard axioms.
This is not yet the full paper proposition: hidden-site ball inclusion,
amplitude-energy and row-event caps must be instantiated together at the
manuscript schedule, and the resulting constants must be checked against the
stopped-step tests.
