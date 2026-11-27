# Unfinished searches

## Twelve ordinary questions

The three-hole ordinary game has four birds. The packed source records three candidate starting profiles, 23,298 states and 97,342 edges in the certificate. The table is split into 971 small Lean row lemmas. The 195 row groups are packaging for those lemmas. At the checkpoint, compiled outputs existed for groups 000 through 107. The historical log next announced group 108. Completion of group 108, the full table theorem and the transfer to the general PHP(5,4) bound were not established.

The included sources are sufficient to generate the modular 12-question Lean files using Python. In a writable copy, run:

```sh
cd ordinary12
python3 check_orbit_modules.py 12 --faster --prepare
python3 quotient_orbit12.py
```

The first command writes source files under `module-cache-Orbit12Packed-fast/`. The second independently checks the stored orbit/dominance transitions in Python and produces `Orbit12StateStream.txt`. The complete Lean source and the independently generated table are starting points for a fresh kernel replay. The generator's Docker run mode uses the original workstation's local image tag; the prepare-only path above needs no image. The [three starting profiles and state counts](ordinary12/balanced-twelve-graph.log) are included.

## Seven-gate mixed circuits

The verified reduction [fourth_case_scans](../frontier/ActualWordSearch.lean) applies to a normalized trace of at most 103 lines with four retained nonsingleton questions and at least three weakenings. A successful trace supplies an indexed circuit passing the scan. The outstanding work is (1) proving that the topology enumeration includes every legal candidate, and (2) certifying the exclusion of those candidates at the four-parity budget in Lean.

The local solver audit reported UNSAT at budget four across the enumerated shapes: 6 with four gates, 208 with five, 4,250 with six and 75,407 with seven. The first pass left 1,719 seven-gate shapes unresolved; the second pass resolved all 1,719. See [the audit summary](three-hole/mixed-shape-audit.log). These are external solver results; they do not close a Lean proof obligation.

As a positive control at the different budget of **seven** general parity queries, the [recorded results](three-hole/three-hole-seven-unrestricted.log) on the [1,641 prefiltered inputs](three-hole/three-hole-7-shapes.txt) contain four SAT rows, numbered 32, 33, 263 and 707. Row numbers are zero-based within this input file. [AllMixedGraphs.cs](three-hole/AllMixedGraphs.cs) enumerates candidate shapes, and [SevenMixedShapes.cs](three-hole/SevenMixedShapes.cs) searches a supplied list. The verified target for circuit-to-trace reasoning is in the `frontier/` sources.
