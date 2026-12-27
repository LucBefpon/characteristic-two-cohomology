# The square-zero ideal for the general linear group

The [presentation theorem](../client/PhaseTwo/ManuscriptLinearPresentation.lean#L59) covers TeX lines 4018–4022. It includes the ideal assertion attributed there to Weyman. The Lean proof uses the straightening argument of §12 and a polynomial family of square-zero matrices. No presentation of the reduced cone is assumed. See [the group and minimality checks](LinearGroup.md) for grading, the determinant polynomial and the individual equations.

Let \(X\) be the generic \(n\times n\) matrix. The field has characteristic two. The [selected equations](../client/PhaseTwo/ManuscriptLinearScalar.lean#L35) consist of the entries of \(X^2\) and the specified scalar coefficients. The proof of primality works over the given field. Algebraic closedness enters the identification with the ideal of the closed-point set and the cohomology statement.

## Spanning modulo the equations

* Interleave the row and column labels and form the [alternating block matrix](../client/PhaseTwo/ManuscriptLinearBlock.lean#L26) with off-diagonal blocks \(X,X^\top\). Its principal Pfaffian on row labels \(I\) and column labels \(J\) is the [minor with these labels](../client/PhaseTwo/ManuscriptLinearMinor.lean#L30) when their sizes agree, and zero for unbalanced labels. Signs disappear in characteristic two. [Paired principal sums](../client/PhaseTwo/ManuscriptLinearScalar.lean#L27) give the characteristic coefficients.
* [Straightening](../client/PhaseTwo/ManuscriptLinearSpan.lean#L53) first uses the mixed admissibility relations and the [block comparison](../client/PhaseTwo/ManuscriptLinearTwoSides.lean#L50), then [row and column shuffles](../client/PhaseTwo/ManuscriptLinearShuffle.lean#L16). Ordering the two lists [simultaneously](../client/PhaseTwo/ManuscriptLinearOrder.lean#L87) gives a spanning family of products of minors in the quotient.
* In an [ordered list](../client/PhaseTwo/ManuscriptLinearSpan.lean#L17), row and column lists each satisfy the flag order. A factor of size \(k\) has \(1\le k\le\lfloor n/2\rfloor\). For every initial segment of size \(t\), the total number of its entries among the two label sets of a factor is at most \(t\). This is the [bridge](../client/PhaseTwo/ManuscriptLinearFlags.lean#L83) between the two halves of the tableau below.

## Independence and the vanishing ideal

Use the [family](../client/PhaseTwo/ManuscriptLinearFamily.lean#L17)
\[
 Y\,\operatorname{diag}(d)\,\operatorname{revrows}(\operatorname{adj}Y),
 \qquad d_i=0\ \text{for}\ i\ge\lfloor n/2\rfloor
\]
with indices starting at zero. Reversing the rows of \(\operatorname{adj}Y\) turns \((\operatorname{adj}Y)Y\) into a scalar times the reversal matrix. The two diagonals kill that matrix, so the square is zero.

[Complementary minors of the adjugate](../client/PhaseTwo/ManuscriptLinearAdjugate.lean#L78) give a factor of \(\det(Y)^{k-1}\) for each size-\(k\) minor. The [weighted polynomial specialization](../client/PhaseTwo/ManuscriptLinearFrame.lean#L16) singles out one term of the minor expansion. The leading monomial of a product encodes [a tableau](../client/PhaseTwo/ManuscriptLinearTableau.lean#L13) whose columns, in order, are the full columns for the determinant powers, the column complements in reverse list order and the row sets in list order.

[Recovery](../client/PhaseTwo/ManuscriptLinearRecover.lean#L68) first reconstructs the ordered tableau from the exponent counts. Removing the full columns leaves exactly twice as many columns as there are factors. Splitting this list in half recovers both lists of labels even when \(2k=n\). This gives [linear independence](../client/PhaseTwo/ManuscriptLinearIndependent.lean#L46).

The [map of the quotient into the polynomial family](../client/PhaseTwo/ManuscriptLinearDomain.lean#L61) is therefore injective. Its target is a domain. [All scalar coefficients](../client/PhaseTwo/ManuscriptLinearPresentation.lean#L25) give the same ideal before taking radicals. The [Nullstellensatz step](../client/PhaseTwo/ManuscriptLinearPresentation.lean#L44) proves equality with the defining ideal, and evaluation on Ext is the square of restriction of the polynomial.
