# Verification records

These records describe separate runs with different inputs. Counts include generated declarations and auxiliary theorems. They do not count independent mathematical results.

| Scope | Evidence |
| --- | --- |
| 1,985 base modules in `CharTwo` and `Frontier` | [Source hashes](integrated19-sources.sha256), [independent project rebuild and fresh kernel replay](clean19b-summary.txt), [axiom audit](base-all-axioms.txt), [Lean version](base-version.txt). The rebuild used existing dependency binaries. |
| Base plus the [standalone statement client](../audit/Statements.lean) | [Export summary](export19-summary.txt), [inventory](export19-inventory.txt), [checker identities](export19-binaries.sha256) and [statement correspondence](statements.md). |
| 15 `Extension` and 7 `ExtensionA204` modules | Imported by the combined audit. These modules are outside the base export. Inspect the umbrella files for individual results and qualifications. |
| 6 `Extension2C` modules | [Separate build and replay record](extension2c.txt). The fresh replay ran separately after the initial script. Paths are relative to the original extension project. |
| All 2,013 modules | [Combined axiom audit](all-axioms.txt) covering 49,832 kernel declarations, including 38,626 theorem constants. This run used existing compiled modules. The combined import and audit driver are additional entry points outside that count. |

## External checks of the base

The two earlier exports had the same SHA-256 digest, `e93ed3e1f29e7f24689319a75df087c988ee24beabaa930daa2f2395f06bbf48`. The stream included the safe, total project declarations, the standalone client and their dependencies. The following checker runs succeeded.

- [Nanoda](export19-nanoda_bin.txt)
- [Lean checker](export19-leanchecker.txt)
- [Lean checker in paranoid mode](export19-leanchecker-paranoid.txt)
- [Lean4Lean](export19-lean4lean.txt)

The [export script](../audit/export-base.sh) regenerates the base stream from the library. The [exporter](../audit/Export.lean) selects the roots. The historical summaries refer to build directories, source snapshots and intermediate files from the original runs. The paper and source paths have since changed. The recorded digests identify those runs, and a new export may differ byte for byte.

## Checking integrity

From the root, run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS`. The same commands accept `verification/integrated19-sources.sha256` for the original base files or `proof-sources.sha256` for the complete module set. The included checksums identify the files distributed with this version.

The uncompressed export, compiled dependencies and local build caches can be regenerated and are omitted. The paper's scope statement describes the remaining mathematical limitations, including hypotheses on the orbit calculations and the extent of the parabolic verification.
