# Proposition `prop: regularity ball`: Jacobian checkpoint (2026-09-25)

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
coarse ball cap. It is not yet the full paper proposition: the geometric
hidden-site ball inclusion and amplitude-energy cap must be instantiated on
the common initialization event, and the corresponding Hessian/response
regularity bound still has to be joined at the manuscript schedule.
