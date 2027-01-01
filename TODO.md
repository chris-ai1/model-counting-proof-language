# TODO

- [x] Separate the certificate checker from the soundness proofs of the libraries. The goal: adding a new theory does not touch the
  checker.
- [x] Arjun and Ganak write one certificate in this format themselves (`--unicert`), without a converter. Arjun's proof has the steps of CryptoMiniSat.
- [x] Libraries compiled to Lean code, with a proof (`compile_library`).
- [ ] The rest of [PLAN.md](PLAN.md): SBVA, runs that only count. Weights: Ganak and Arjun write certificates for `warjun.lib`, also for Arjun's steps (`wmove`); weights of hidden variables and `c MUST MULTIPLY BY` are read and certified (`scaled.lib`); missing are weights of variables of `c p optshow` that are not shown (in some of Arjun's outputs), and weighted tables, diagrams and covers; see [docs/weighted-projected.md](docs/weighted-projected.md).
- [x] A library for satisfiable / unsatisfiable, `sat.lib`.
