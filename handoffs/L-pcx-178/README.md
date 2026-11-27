# L-pcx-178 research handoff

**The unconditional result is 103 lines.** For the project's original PHP(5,4) refutation predicate, every Res(⊕) refutation has length at least 103. The official target is to exclude every refutation of length at most 106. Four lengths remain open in this handoff: 103, 104, 105 and 106. The work was prepared under the handle Nemutti. No official proof PR was submitted.

**日本語**　5羽・4穴の鳩の巣原理について、すべての反駁が少なくとも103行かかることをLeanで検証した。弱化がちょうど2回のトレースでは107行以上まで示せた。弱化回数を自由にした場合には、103〜106行の反駁をすべて排除する証明がまだ必要になる。

## Start with the unconditional theorem

[PHP54Compact103.lean](PHP54Compact103.lean) is the complete, standalone proof. Search for `PEqualNP.Outside.Astra178.php54_at_least_103` at the end of the file. Its statement takes a list π and a proof of `IsLinRefutation (PHP 5 4) π` and concludes `103 ≤ π.length`. Its SHA-256 is `465bf519827482ac2078103210f2b9f83d762d7a8c6bb57251dd4a036804d3b6`.

The proof converts a refutation to a no-longer trace with distinct outputs. One part counts axioms, resolution and weakening steps in the proof graph. Another restricts the trace to assignments placing one bird in each hole. On every such assignment the remaining questions must identify a missing bird. Lower bounds on the cost of this search rule out traces of length at most 102.

## What is proved beyond 103

| Situation | Consequence | Source |
|---|---|---|
| An empty-clause trace has W ≤ 2 weakenings | At least 105 + W lines. An original refutation with a trace using exactly two weakenings therefore has length at least 107. | [Trace theorem](weakening/Actual105.lean) and [refutation theorem](weakening/TwoWeak107.lean) |
| A normalized refuting trace has at most 104 lines | At most five retained questions have support size different from one. | [IntermediateParity](frontier/IntermediateParity.lean) |
| A normalized refuting trace has at most 105 lines | At most eight such questions. Eight require exactly 105 lines, nine weakenings and six weakenings of raw collision clauses. | [IntermediateParity](frontier/IntermediateParity.lean) |
| A normalized refuting trace has at most 106 lines | At most ten such questions. Ten require exactly 106 lines and one of the five tuples below. | [HighParityLimit](frontier/HighParityLimit.lean) |

Here a normalized trace derives the empty clause and has pairwise distinct outputs. The question count is an occurrence count after the trace restriction. For the ten-question case let W count all weakenings, r count weakenings of raw collision clauses, z count weakenings of noncollision inputs containing no negative singleton literal, and n count all resolutions whose pivot support size differs from one. The remaining (W,r,z,n) are (10,6,1,10), (10,7,2,10), (11,8,2,10), (11,8,2,11) and (11,8,3,10).

## Where to resume

1. **For the 106-line target**, start with the exact statements in [HighParityLimit](frontier/HighParityLimit.lean). When W = 11 and ten questions remain, [TenOwnerLimit](frontier/TenOwnerLimit.lean) forces a list of exactly sixteen receipts at sixteen distinct cells. Each receipt records a cell and an optional issuing clause. [TenOwnerCover](frontier/TenOwnerCover.lean) shows that the cells omit exactly one bird per hole and different issuers get disjoint sets of cells. Ruling out all five tuples would close the ten-question case. Traces with at most nine questions require further arguments.
2. **For an unconditional improvement from 103 to 104**, focus on length 103. With three retained nonsingleton questions, [NoThreeSix](frontier/NoThreeSix.lean) rules out six weakenings. With two such questions and five weakenings, [PinNonminimal](frontier/PinNonminimal.lean) excludes the case with three raw collision weakenings. For four such questions, [ActualWordSearch](frontier/ActualWordSearch.lean) yields a three-hole circuit with at most seven indexed gates, at most four paid parity questions and a positive scan result. The missing implication is that every such legal circuit must fail. The computation on enumerated circuit shapes and its coverage both need a Lean proof.
3. **For zero or one weakening**, the ordinary 12-question search is a route beyond the existing 105 + W bound. [The unfinished certificate](unfinished/ordinary12/Orbit12PackedCertificate.lean) contains a proposed full table over 23,298 states for three starting profiles. At the handoff, Lean had compiled row groups 000–107 (108 of 195); no completed end-to-end certificate was recorded. A recipient can resume by rebuilding those rows, finishing the remaining ones, then connecting the result to the four-hole trace. See [the unfinished-work notes](unfinished/README.md).

## Reproduce the checks

Use the [pinned project checkout](https://github.com/open-goat/pequalnp-proofs/tree/37402f4f303eedd2b7cf2a08a607ca51ba9cc4cb). It selects Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The following shell commands assume Git, Elan/Lake and Python 3.8 or newer. Replace `/absolute/path/to/L-pcx-178-handoff` with the directory containing this README.

```sh
git clone https://github.com/open-goat/pequalnp-proofs.git
git -C pequalnp-proofs checkout --detach 37402f4f303eedd2b7cf2a08a607ca51ba9cc4cb
cd pequalnp-proofs/lean
lake exe cache get
lake build PEqualNP.Defs.ProofComplexityLin
HANDOFF=/absolute/path/to/L-pcx-178-handoff
lake env lean -j1 -M 2300 "$HANDOFF/PHP54Compact103.lean"
```

The last command checks the 103-line theorem directly. For the modular results, run the following from the same `lean/` directory. On Windows, `python` can replace `python3`.

```sh
lake env python3 "$HANDOFF/replay.py" weakening
lake env python3 "$HANDOFF/replay.py" frontier
lake env python3 "$HANDOFF/replay.py" refinements
```

Each command checks the file hashes, compiles sources in dependency order and uses a fresh temporary directory for the resulting modules. Use `python3 "$HANDOFF/replay.py" frontier --list` to verify file hashes and see the build order without launching Lean. [Evidence](evidence/) contains theorem names and axiom lists extracted from the successful local check logs. The final 103-line theorem uses only `propext`, `Classical.choice` and `Quot.sound`. The same three appear in the final conditional trace bounds. No precompiled Lean objects are needed from this package.

The official checker accepts the exact posted theorem in one Lean file. This branch shares intermediate work for other researchers. The [project's submission and handback rules](https://pequalnp.com/join.txt) describe the separate official process.
