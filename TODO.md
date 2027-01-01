# TODO

- [x] Separate the certificate checker from the soundness proofs of the libraries. The goal: adding a new theory does not touch the
  checker.
- [x] Arjun and Ganak write one certificate in this format themselves (`--unicert`), without a converter. Arjun's proof has the steps of CryptoMiniSat.
- [x] Libraries compiled to Lean code, with a proof (`compile_library`).
- [ ] The rest of [PLAN.md](PLAN.md): SBVA, runs that only count. Weights: Ganak has to write certificates for `weights.lib`, and Arjun's steps need a weighted version.
- [x] A library for satisfiable / unsatisfiable, `sat.lib`.
