# TODO

- [x] Separate the certificate checker from the soundness proofs of the libraries. The goal: adding a new theory does not touch the
  checker.
- [ ] Arjun and CryptoMiniSat write certificates in this format themselves. Today a tool makes them afterwards, and has to derive Arjun's clauses
  again. They would have to log: why a clause is dropped, the definition of each removed variable, the hints of the steps that the oracle
  finds, and one numbering of clauses and variables for all stages.
- [x] A library for satisfiable / unsatisfiable, `sat.lib`.
