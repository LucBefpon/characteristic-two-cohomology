# Additional Lean proofs for the characteristic-two paper

[Guide to the mathematics](GUIDE.md) · [Reproduction instructions](REPRODUCE.md) · [Source entry point](src/SupplementChecks.lean) · [Base theorem index](../Index.md)

The comparison proofs connect the coordinate-ring statements of the [v2 development](../README.md) with other constructions used in the paper. For instance, the [orbit theorem](src/JointEightTheorem.lean#L26) puts one marked splitting **before** the choice of an embedding. This is the order needed for simultaneous compatibility. The [guide](GUIDE.md) explains what the surrounding lemmas supply and which assumptions the reader must still identify in a geometric application.

The extra sources include alternative proofs, interfaces and inspection modules. They do not change the statements or files in the [original archive](../verified/). The proofs use explicit models. The transfer to a different presentation of schemes, the interpretation of the written proofs and citations, and the historical significance of the results require separate judgment.

## What was checked

* Lean 4.36.0 compiled [766 additional modules](evidence/ledger.jsonl) against a clean build of the 6,753 base modules. A [fresh kernel replay](evidence/joint-run.log) of the combined import covered 7,519 project modules.
* The [inventory](evidence/axioms.log) distinguishes 108,975 project names, including 108,841 logical roots and 134 compiler-generated auxiliaries. The union of axiom dependencies consists of `propext`, `Classical.choice` and `Quot.sound`. The [additional paths](evidence/additional-paths.tsv) record dependencies found by a broader graph traversal. They introduce no further axiom. [Selected signatures](evidence/signatures.log) complement the whole-project audit.
* The [proof stream](evidence/export/seal.json) contained 180,215 declarations including dependencies. The [expression check](evidence/export/expressions.json) compared the term dependencies with the environment inventory and counted 72,606,217 expressions. The [run log](evidence/export-run.log) records four successful checks on the same uncompressed bytes. Two checkers use Lean's kernel code. These tests share inputs and assumptions.
* The four logs are from [Nanoda](evidence/export/nanoda_bin.log), [Lean](evidence/export/leanchecker.log), [Lean in paranoid mode](evidence/export/leanchecker-paranoid.log) and [Lean4Lean](evidence/export/lean4lean.log). Their counting units differ. The [inventory](evidence/export/inventory.json) distinguishes declaration names and exported blocks.

AI systems developed the proofs and assisted with the mathematical comparisons. These records document automated checks on one host. They establish neither human refereeing nor unrestricted formal coverage of the prose.

## Checking the records

From the repository root, run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS`. File hashes check integrity. To rebuild and recheck the proofs, follow [REPRODUCE.md](REPRODUCE.md).

The [validation record](evidence/validation.json) binds the replay to the sources, tools, input inventories and audit outputs. The module ledger records the hashes of each source, compiled object and compiler log. The [export record](evidence/export/seal.json) links the proof stream to that validation and to the four executable hashes. The hash labeled `raw` identifies the 4,045,254,639 uncompressed bytes. Compression details may differ between runs.

For distribution, `walk.tsv`, `axioms.tsv` and `seeds.tsv` are gzip-compressed. Compare their uncompressed content to the respective evidence hashes. Other hashes of files ending in `.gz` refer to the compressed files as recorded. The compiled objects, per-module compiler transcripts and multi-gigabyte proof stream can be regenerated locally. The base manifests and the new ledger distinguish their provenance. The terms of the repository are unchanged.
