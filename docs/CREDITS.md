# Credits

- **Matthew Rosenzweig**: project lead and contributor. The formalization was carried out under his direction.
- **Manuscript.** The Hexagon record of 2612.02022v1 declares its text origin as primarily AI-generated, with the declared AI tool OpenAI ChatGPT Astra-6.3.
- **Lean formalization.** The Lean statements, proofs, repairs and checks were produced by AI systems under Matthew Rosenzweig's direction:
  - **Claude models (Anthropic) in Claude Code:** Claude Opus 5.5, Claude Sonnet 5.5 and Claude Haiku 5.5. These agents coordinated the work. They wrote and froze 53 of the 59 shipped headline statements. The other six (`cor_global`, the three `cor_weak` declarations, `cor_contig` and `pr_gibbs_failure`) were drafted by external sessions; the Claude agents reviewed them independently and froze them. Every frozen statement and frozen shared definition was approved by the coordinating Claude agent, under authority delegated by Matthew Rosenzweig. The agents also wrote most of the modules in the `KineticRiesz/Impl/Lane…` directories and in `KineticRiesz/LaneG/`, and ran the build and audit checks.
  - **External AI sessions (unverified tool).** These delivered:
    - most of the modules under `KineticRiesz/Pro/` and `KineticRiesz/Ext/`, including those for `thm:main`, `th:main`, `th:round`, `thm:fluct`, `thm:tagged`, `cor:cov`, `pr:many` and `cor:equal`, and the proof bodies of the frozen `lem:packet`, literal `lem:gavg`, `th:failure` and `prop:gradient` statements;
    - the proof of `th:class`: the provider `KineticRiesz/Impl/LaneF/ThClass.lean` and the proof body of the frozen statement file `KineticRiesz/Frozen/LaneF/ThClass.lean`;
    - the modules for `th:slow`, `pr:gibbs` and `pr:continuum`, under `KineticRiesz/Impl/LaneH/SlowUltra/`, `KineticRiesz/Impl/LaneH/GibbsUltra/` and `KineticRiesz/Impl/LaneF/ContinuumUltra/`, with related files in `KineticRiesz/Impl/LaneH/` and `KineticRiesz/Frozen/LaneH/`, and the draft of the failure-clause statement of `pr:gibbs` (`pr_gibbs_failure`);
    - the statements and proofs of `cor:global`, `cor:weak` and `cor:contig`, and the proof of `th:contrast`, with their supporting modules in `KineticRiesz/Impl/LaneA/`, `KineticRiesz/Impl/LaneC/` and `KineticRiesz/Impl/LaneG/`.
  - **Later changes by the Claude agents.** Many of the externally delivered modules were afterwards re-laid out into the `KineticRiesz/Ext/` tree, ported to Lean modules, stripped of heartbeat options, or repaired. None of these changes alters a frozen statement; each recorded repair was independently reviewed or hash-verified.
  - **Origin not fully recorded** for files of the in-house tree that carry no author record: `KineticRiesz/ODE/` (1 file), `KineticRiesz/Shared/` (3), `KineticRiesz/Support/` (4), and 68 of the 69 files in `KineticRiesz/Frozen/Shared/`. This summary does not assign their authorship; the frozen definitions among them were approved as described above.
- **Statement review.** Each Lean statement was compared with the manuscript by a Claude agent that had not written it.
- **Ported code.** See [THIRD-PARTY.md](../THIRD-PARTY.md).

## License

The ported and adapted files listed in [THIRD-PARTY.md](../THIRD-PARTY.md) keep their own notices. The Mathlib-derived file carries its Apache-2.0 header; the license text is in [`LICENSES/Apache-2.0.txt`](../LICENSES/Apache-2.0.txt). The Lean code in this Palomar repository, including the 19 previously approved ported copies, is released under Apache-2.0 with Matthew Rosenzweig's authorization. The checked TeX source is not part of this repository; its separate license is unchanged.
