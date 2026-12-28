# The cohomology ring of the first Frobenius kernel in characteristic two

**Lucas Wolff** · [Read the revised paper](editions/2026-12-28/cohomology.pdf) · [LaTeX](editions/2026-12-28/cohomology.tex) · [Source ZIP](editions/2026-12-28/cohomology.zip) · [December 28 revision and proof index](editions/2026-12-28/README.md)

The [edition history](editions/2026-12-28/README.md#editions-and-verification) connects the revised manuscript with the Lean proofs. The new table uses the revised page and line numbers. The original statement index retains the page and line numbers for [Hexagon 2612.04230v2](https://hexagonmath.org/2612.04230v2).

## Expanded Lean supplement

[Supplement](hexagon-v2/README.md) · [Original statement index](hexagon-v2/Index.md) · [Verification guide](hexagon-v2/verified/VERIFICATION.md)

The [combined theorem](hexagon-v2/verified/client/PhaseTwo/ManuscriptArticle.lean#L73) treats Theorem A and Corollary 7.5 over arbitrary fields of characteristic two and Theorems B–D over algebraically closed fields of characteristic two. The [edition note](hexagon-v2/README.md) explains the scope, the additional field cases and the limits of the correspondence with the paper. To check the archived records, run `(cd hexagon-v2/verified && ./verify.sh --files-only)`.

The [comparison supplement](hexagon-v2/comparisons/) extends the checked import to 7,519 project modules. Its [guide](hexagon-v2/comparisons/GUIDE.md) explains the extra hypotheses and gives direct links to the proofs.

The [geometric applications](hexagon-v2/applications/) have a separate [verification record](hexagon-v2/applications/REPRODUCE.md) and include the [Section 8 examples](hexagon-v2/examples/).

## Earlier manuscript and development

The files at the repository root, including the PDF in `paper/` and the root verification script, belong to the earlier edition. The instructions below describe that edition. The expanded supplement is self-contained in [hexagon-v2](hexagon-v2/).

**Lucas Wolff** · Preprint and accompanying Lean 4 development · [Version 1.0.1](https://github.com/LucBefpon/characteristic-two-cohomology/releases/tag/v1.0.1)

[Read the paper (PDF)](paper/cohomology.pdf) · [LaTeX source](paper/cohomology.tex) · [Standalone source ZIP](paper/cohomology.zip) · [Verification records](verification/README.md)

The paper studies the first Frobenius kernel of a connected reductive group in characteristic two. It relates its cohomology ring to the reduced square-zero cone in the Lie algebra and to Tate cohomology for inversion on the group. It then studies the grading, orbit correspondence and integration of the resulting splitting.

The paper gives the mathematical arguments independently of software. Its Methodology section describes the author's contributions, AI involvement and review process. The final section, *Scope of formal verification* (pp. 50–51), identifies which arguments have been formalized and where extra hypotheses enter.

## What Lean checks

The Lean files follow successive drafts. **The formalization is partial.** In particular, the statements named `Article.main_A` and `Article.main_B` concern the earlier formulation. Neither is a verification of the corresponding theorem in full as printed here. The axiom audit checks what the Lean declarations depend on. It cannot establish that their hypotheses or conclusions match every claim in the paper.

| Entry point | Contents |
| --- | --- |
| [Base library](CharTwo.lean) and [statement checks](audit/Statements.lean) | Evaluation, symbols, weights, descent and related results. The [statement table](verification/statements.md) maps earlier claims to declarations. |
| [First extension](Extension/All.lean) | Root and face data, fixed vectors, splitting and orbit geometry. |
| [Further extensions](ExtensionA204/All.lean) | Examples, obstructions, orbit calculations and integration under the stated hypotheses. |
| [Hilbert series and parabolics](Extension2C/All.lean) | Full-cone Hilbert numerator calculation and conditional orbit-closure results. For Proposition 11.8, the general degree-two weight-zero case is reduced to a Levi restriction problem. |
| [Combined import](Cohomology.lean) and [axiom audit](audit/All.lean) | All 2,013 project modules. The audit permits only `propext`, `Classical.choice` and `Quot.sound`. |

The earlier draft's theorem numbers and internal file names survive in some comments. Consult the actual declarations for precise hypotheses. The [verification notes](verification/README.md) distinguish the earlier clean build and four export checks from the combined axiom audit.

## Reproduce the checks

Use a fresh checkout, Git, a POSIX shell and [Elan](https://github.com/leanprover/elan). Lean 4.36.0 and the dependencies are pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). The first build downloads dependencies and can take considerable disk space and time.

```sh
git clone --branch v1.0.1 --depth 1 https://github.com/LucBefpon/characteristic-two-cohomology.git
cd characteristic-two-cohomology
./verify.sh
```

The script checks file digests, requests the Mathlib cache for the direct imports, builds the combined library, checks the earlier statements, audits dependencies on axioms and runs a fresh kernel replay. Use `./verify.sh --from-source` in a fresh checkout to skip the binary cache. No precompiled project files are distributed.

For the optional export check of the **base** library, run `./audit/export-base.sh` after the build. It writes the proof stream and seed list under `.lake/base-export/` and runs the four checkers listed in [verification](verification/README.md). The uncompressed export alone takes about 1.5 GB.

## Supplementary calculations

Run from the repository root with Python 3.14.2. The scripts compare fresh outputs with the saved results. These finite tests cover examples and identities. They do not prove the general theorems.

```sh
python3 -B checks/manuscript/verify.py short
python3 -B checks/earlier/replay.py
python3 -B checks/replay.py
```

Use `python3 -B checks/manuscript/verify.py all` for all eleven manuscript checks, including the memory-intensive degree-four calculations for E7 and E8. The earlier and later review suites contain 20 and 21 additional checks respectively.

## Build the paper

The [source ZIP](paper/cohomology.zip) contains a single self-contained TeX file with the bibliography included. With a TeX installation providing pdfLaTeX and the listed packages, run the following in a temporary directory containing that file.

```sh
for pass in 1 2 3 4; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode cohomology.tex || exit 1
done
```

[SHA256SUMS](SHA256SUMS) covers the release files except itself. [proof-sources.sha256](proof-sources.sha256) covers the 2,013 proof modules alone. Lean and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) are external dependencies and retain their own licenses.
