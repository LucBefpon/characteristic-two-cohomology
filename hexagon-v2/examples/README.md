# Applying the Section 8 proofs

These optional examples show how to use the [comparison supplement](../comparisons/README.md) without asking the caller to construct the splitting. They concern the explicit models in that supplement. Read the [guide](../comparisons/GUIDE.md) for the hypotheses on the group, the embedding and the action.

## Which choices are uniform?

* [Dense open, Lemma 8.1](JointEightDense.lean#L83). The proof takes one Tate operator from [coordinated](../comparisons/src/FrobBridgeChoices.lean#L78) that works for every dense mark. For each mark it fixes the source splitting before the target embedding is specified. Along a fixed eligible immersion, the unique extension of this splitting preserves the ideals of all closed G(k)-stable sets and all B(k)-stable prime divisors.
* [Paired orbits, Theorem 8.6](JointEightOrbits.lean#L64). One cup operator works for every Lie point with $x^{[2]}=0$. At each point the operators on the two untwisted invariant rings satisfy `W (e r) = e (V r)` under the matched isomorphism. On each side the [conclusion](JointEightOrbits.lean#L23) gives normality of reduced G(k)-orbit closures. Given a presentation of that same target as an integral projective locus, it also gives global F-regularity. The [involution corollary](JointEightOrbits.lean#L89) includes the identity.

The two files illustrate separate applications. To retain both families and their ambient comparisons in one choice, use [simultaneous_sheaves](../comparisons/src/FrobBridgeMain.lean#L35). The examples do not identify an arbitrary scheme with one of the supplied locally ringed spaces.

## Reproducing the checks

These files were compiled with Lean 4.36.0 and checked in a separate fresh replay of [Applications](Applications.lean). They are outside the 7,519-module import and its four export checks. See the [build record](evidence/checked.json), [compiler and replay status](evidence/check.log), [replay output](evidence/replay.log) and axiom reports for the [dense](evidence/JointEightDense.log) and [paired](evidence/JointEightOrbits.log) examples. The three modules include the import file. In the build record, object hashes refer to the local build and log hashes refer to the unmodified compiler output, empty for the import.

The commands assume that `examples/` and `comparisons/` are siblings under `hexagon-v2/`. Follow the [comparison build](../comparisons/REPRODUCE.md) through successful validation. In that same shell with the absolute paths already set, run

```sh
set -eu
cd "$C/../examples"
E="$(mktemp -d "$O/applications.XXXXXX")"
export LEAN_PATH="$E:$O/obj:$P:$L" LEAN_NUM_THREADS=1
for m in JointEightDense JointEightOrbits Applications
do
  "$T/bin/lean" -j1 -DwarningAsError=true -R. "$m.lean" -o "$E/$m.olean"
done
"$T/bin/leanchecker" --fresh --verbose Applications
```

Require exit status zero throughout. Check for `replaying Applications with --fresh` and inspect the five axiom reports (four theorems and one definition). Each should list only `propext`, `Classical.choice` and `Quot.sound`. These are AI-developed proofs. The interpretation of the encoded models still requires mathematical judgment.
