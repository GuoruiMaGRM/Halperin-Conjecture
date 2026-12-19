# Reverse audit of the forward implication

The review starts from [the public theorem](Standard/Transport.lean) and works back to its definitions. [Check.lean](audit/Check.lean) tests whether that theorem supplies a proof of a statement in which the hypotheses of ellipticity and the required zero maps have been written out separately.

## Quantifiers and definitions

| Question | Result of the source check |
| --- | --- |
| Which spaces are quantified over? | [Fibration](SerreSpaces.lean) specifies a continuous map, a base point, path connectivity and lifting against every finite cube, including dimension zero. The fibre is the subspace over the chosen point. [Conjecture](Standard/Serre.lean) quantifies over every such fibration and each point of its fibre. The universe is `TopCat.{0}`. |
| What do the space hypotheses mean? | [kSpace](Standard/Structure.lean) requires Hausdorffness and closedness detected on compact subsets. The total space, base and fibre are simply connected. [The proof](Standard/ClassicalInputs.lean) can even derive the compact generation of the fibre from that of the total space and Hausdorffness of the base. |
| Which finiteness condition is used? | [finiteFamily](Standard/Cubes.lean) means finite dimension in each degree and vanishing beyond a bound. It applies to fibre cohomology and to homotopy groups tensored with the rationals starting at degree two at every basepoint. The base has no finite-type hypothesis. |
| Does nonzero Euler characteristic get silently strengthened? | [fixedPresentation](Standard/ClassicalInputs.lean) uses nonnegativity on the CW approximation and invariance of the Euler sum to obtain strict positivity. The public statement only asks for a nonzero Euler characteristic. |
| Can the spectral sequence be chosen arbitrarily? | [Z and N](Standard/Filtration.lean) use the cubical coboundary and the filtration by the number of initial coordinates needed by the projected cube. The page is the quotient by the intersection of Z with N. [Restriction](Standard/VertexQuotient.lean) discards values outside the vertex-based cubes. [compute](Standard/VertexSerre.lean) identifies the quotient product on representatives. |
| What is the differential? | In column i and total degree n, the representative maps to its coboundary in column i+r and total degree n+1. This has bidegree (r,1-r). [criterion](Standard/Filtration.lean) equates the membership statement to equality with the zero map. |
| Can zero pages or an empty class of fibrations explain the theorem? | [Nonvacuity](Standard/Nonvacuity.lean) proves that the degree (0,0) class of 1 survives on each page and provides an actual point fibration with the stated space hypotheses. These checks do not prove the external propositions. |
| Is the algebraic vanishing statement too weak? | [Negative](Statements.lean) quantifies over every homogeneous representative, including the case where the target weight is negative. The equivalence with the integer-indexed grading is proved there. The variable and equation families share a finite index set. Positive weights, positive relation degrees, homogeneity and a finite-dimensional quotient are explicit. |

## Where the literature enters

The [seven inputs](README.md#the-seven-external-results) are propositions, including existence statements. A graded vector-space isomorphism alone cannot replace either of the two multiplicative comparisons. In particular:

* [CartanSerre](Standard/SingularRing.lean) extends the natural linear comparison with the assertion that representatives of the image classes give the image product under the Alexander–Whitney formula. The same comparison is used for pullback, Euler characteristic and the quotient presentation. The comparison on cohomology is assumed directly. The project does not derive it from a chain-level theorem on normalized simplices.
* [StructureLaw](Standard/SingularRing.lean) asks for a graded presentation of the cohomology of a space. The project does not start with only a pure minimal model. The map from singular cohomology to the polynomial quotient is linear, multiplicative on representatives and graded in the specified direction. [quotientTransfer](Standard/Transport.lean) proves multiplicativity on sums and preservation of the unit. [reflectGrade](Standard/ClassicalInputs.lean) supplies the reverse grading implication.
* [Vertex.Second](Standard/VertexSerre.lean) asks for a bigraded isomorphism on the specified second page with the standard tensor sign. It contains no fields for later pages, vanishing of differentials, edge maps or collapse. [Signed.unsigned](Standard/Signed.lean) removes the sign only after deriving parity. [Rows.collapse](Standard/TensorPage.lean) builds the later identifications by induction.

## Proposition C.7

The target [propositionC7](C7.lean) quantifies over each permissible ordering, both exponents, every prefix decomposition, and every column in the full quotient. The numerical [test](audit/Check.lean) restates the bound using the integer sum of degree differences and expands the pairing and ideal membership. The second test specializes to $m=0$ with explicit lifting and nilpotence hypotheses and no numerical inequalities. The target takes no conductor estimate, auxiliary basis, or matrix as an argument.

| Point to check | Interpretation |
| --- | --- |
| Ordering and branches | Coverage and absence of repetitions turn the list into an ordering. [Criterion](LocalPass.lean) tests every maximal ideal of the normalization. It requires prime-to-characteristic ramification and separability over the fraction field of the polynomial ring on the remaining parameters. |
| Length and degree | The length is the vector space dimension of the terminal quotient. [socleInt](C7Signed.lean) verifies that natural subtraction agrees with the signed sum. [height](C7Bound.lean) uses the second element of the ordered list for length at least three. |
| Generator choices | [simultaneous](C7.lean) chooses one family before the two powers. The universal version needs only the prefix radical identities and the final variable set. This includes the prescribed homogeneous families. |
| Quantifiers on columns | [Pass](Transition.lean) takes every column, with no homogeneity or lifting condition, and gives divisibility by the next equation for every next row. The column entries are outside the Frobenius in [pairing](Concrete.lean). |
| Alternative conditions | [NilTest](C7All.lean) runs over all generic fibres. [NormalStages](C7Bound.lean) asserts surjectivity onto the normalization of the image of the first localization after reduction, only when the tail is nonempty. The proof also allows $r=0$ when its hypotheses hold. |
| Boundary cases | [start](C7First.lean) treats the empty prefix by integral closedness. The final stage has no tail coefficient. [short and normal](C7Bound.lean) bypass the general degree estimate. |

### Proof of the conductor estimate

The formal proof uses Frobenius projections in place of the manuscript's trace pairing. This is a proof of the same bound by a different argument. In particular it does not certify the individual trace identities in the manuscript.

Fix a stage with parameter $t$ of degree $d$ and write $P=A_0[t]$ for the parameter ring. Choose homogeneous lifts $b_i$ of a basis of the terminal quotient, of weights $a_i$. [Lifting](C7Lift.lean) and [regularity](C7Conductor.lean) give a free basis over $P$. The coordinates of $b_i^Q$ have $t$-degree at most $Qa_i/d$. Differentiating the cancelled Hilbert polynomial identity at one gives $2\sum_i a_i=\ell s_A$ in [C7Weight](C7Weight.lean).

Take any preliminary conductor exponent $M$ and any power $Q_0$ killing the generic nilradical. Write $c=M Q_0$. Choose an auxiliary Frobenius power $Q$ divisible by $Q_0$ with $Q>dc$. If the image of $x$ in the reduced generic fibre is $t^v z$ with $z$ in the normalization, lift $t^M z^{Q/Q_0}$ to the first localization. Raising to $Q_0$ kills the ambiguity. [Contraction](C7Scale.lean) then gives $t^{vQ}\mid t^c x^Q$ already in the original stage ring.

Apply the [projections](C7Projection.lean) to each coordinate of $t^c x^Q$. Each additive projection satisfies $g(u^Q y)=u g(y)$ and divides the degree bound by $Q$ with rounding down. These maps separate polynomials, including over imperfect fields. The resulting linear forms vanish together only on elements with zero reduced image. They take values divisible by $t^v$ on the elements above. On column $i$ their degrees satisfy $d\deg_t L(b_i)\le a_i$ because $dc<Q$.

[Select independent rows and pivot columns](C7Minor.lean) over the fraction field. The resulting nonzero polynomial determinant has degree at most $\sum_i a_i/d$. [Cramer's rule](C7Solve.lean) clears the projected coordinates simultaneously. Vanishing on the chosen rows forces vanishing on every row. After localization the factor of the determinant prime to $t$ is a unit, giving the desired conductor bound. [C7FrobBound](C7FrobBound.lean) combines these steps. No bound on the auxiliary $Q$ enters the statement.

Finally [C7Stage](C7Stage.lean) uses $ef\le\ell$ and the actual branch conditions. [C7Power](C7Power.lean) and [C7All](C7All.lean) transport nilpotence through the consecutive quotient and contract the last divisibility. The kernel replay checks that the public theorem reaches the proof of the estimate and avoids the earlier eventual-power argument.

## Verification boundary

The original 174 source modules are unchanged from the Part 26 archive with SHA-256
`7a85811f6785fc3abb764c252fdb68039708876a9803c03e026e8e14ae716058`.
They were rebuilt from source using the Lean 4.19.0 compiler and cached external mathlib dependencies. The 17 additional modules prove Proposition C.7. The test file in [Check.lean](audit/Check.lean) was compiled separately. The repository ships no local object files.

[ReplayFinal.lean](audit/ReplayFinal.lean) imports the external dependencies into an environment that contains no project module, checks declarations with Lean's kernel and checks selected dependency paths. Three repeated equation theorem names with identical types are documented in the log. Compiler-generated unsafe or partial entries are not evidence of mathematical results. The axiom scan checks each named theorem and the union of the dependencies. This is a second run of Lean's kernel, not an independent implementation of type theory.

The review found no additional caller-supplied mathematical data for the stated forward direction. It does not verify the seven classical results, the converse, edge surjectivity under the same inputs, or every assertion of the manuscript.
