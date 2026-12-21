# The Halperin conjecture and negative derivations

**Guorui Ma** · Lean 4.19.0 · mathlib v4.19.0

[Read the paper](Halperin%20conj.pdf) · [LaTeX source](Halperin%20conj.tex) · [Reverse audit](AUDIT.md)

Let $X \to E \to B$ be a Serre fibration of simply connected spaces. If $X$ is rationally elliptic and $\chi(X) \ne 0$, the rational cohomology Serre spectral sequence collapses at $E_2$.

The forward proof of collapse is **formalized in Lean modulo explicitly stated classical topological results**. The [source-level theorem](Standard/Sources.lean) takes seven explicit propositions. Two of them are consequences of the same proposition of Félix, Halperin and Thomas. Lean proves the passage between finite rational homology and finite rational cohomology. The vanishing theorems for weighted Artinian complete intersections are proved independently of these topological inputs.

| Paper | Lean declaration |
| --- | --- |
| Main Theorem A | [R6.Statements.mainA](Statements.lean#L52-L54) |
| Main Theorem B | [R6.Statements.mainB](Statements.lean#L56-L62) |
| Halperin conjecture | [Standard.halperinFHT and Standard.collapseFHT](Standard/Sources.lean) |

[Independent statement checks](audit/Check.lean#L143) use the integer grading, the dimension threshold and ordinary singular cohomology of the fibre. The last check proves vanishing in column $a$ and total degree $a+b$ for every $a,b$ and every $r$ from 2 onward.

## Proof tree

Read from the conclusion down to its ingredients. The numbers in blue follow the numbering in the table below. The tree shows mathematical dependencies. The [kernel replay log](audit/results/ReplayFinal.txt) records checks on the Lean dependencies.

```mermaid
flowchart TD
  H["Halperin conjecture<br/>Every differential from page 2 vanishes"]
  H --> M["A first nonzero differential would<br/>induce a negative derivation"]
  H --> R["The fibre has no<br/>negative derivations"]
  M --> T["Identify page 2 and<br/>remove the tensor sign"]
  M --> P["Descend the cup product and<br/>advance across zero differentials"]
  T --> S["7 · Multiplicative Serre theorem"]
  T --> J["Fixed-vertex restriction<br/>and tensor products"]
  J --> K["6 · Fixed-vertex homology"]
  T --> W["Trivialize local systems"]
  T --> V["Cube lifting implies lifting<br/>for finite polyhedra"]
  P --> L["Last-coordinate normalization,<br/>Leibniz rule and page quotients"]
  R --> A["Main Theorem A<br/>Characteristic zero"]
  R --> F["Present the fibre algebra<br/>on positive even generators"]
  A --> B["Specialization and Main Theorem B<br/>Characteristic larger than length"]
  B --> D["Ramification bounds, Frobenius<br/>and successive division"]
  F --> U["Alexander–Whitney product<br/>and comparison on cocycles"]
  U --> C["3 · Comparison isomorphism"]
  F --> Y["1–2 · CW approximation<br/>and weak invariance"]
  F --> G["Singular duality, finiteness<br/>and Euler characteristic"]
  G --> E["4–5 · Euler inequality and<br/>complete intersection structure"]
  classDef cited fill:#dbedff,stroke:#397bb5,color:#132942
  class S,K,C,Y,E cited
```

## Proposition C.7

[The explicit Frobenius bound](C7.lean) is a separate algebraic result. It uses no topological inputs. Write $\ell=\dim_k A$, $s_A=\sum_i(d_i-w_i)$ and order the relations by nondecreasing degree. Let $a_i$ be the degrees of a homogeneous basis of $A$, counted with multiplicity. For at most two variables put $H=0$. Otherwise the bound in the revised Proposition C.7 is

$$H=\sum_{i=1}^{\ell}\left\lfloor\frac{a_i}{d_2}\right\rfloor\le\left\lfloor\frac{\ell s_A}{2d_2}\right\rfloor.$$

Rounding down each column degree before adding gives a strict improvement for three quadrics forming a regular sequence in three weight-one variables. Here $H=4$ and the right side is $6$.

Under the branch hypotheses, $p^m\ge\ell H$ and $p^r\ge\ell$ give the same exponent $q=p^{m+r}$ for every stage and every column. The second inequality can be replaced by the vanishing of the $p^r$-th power of every nilpotent in each generic fibre. If the reduced local rings already equal their normalizations at every stage with a nonempty tail, one can set $m=0$.

* [propositionC7Sharp](C7.lean) works for every family generating the prefix radicals with the specified final variables.
* [simultaneousSharp](C7.lean) constructs a homogeneous basis and a finite family before quantifying over both exponents.
* [sharpHeight_le](C7.lean) proves the comparison. The older endpoints propositionC7 and simultaneous remain available for the coarser bound.
* [The reverse audit](AUDIT.md#proposition-c7) explains the proof using Frobenius and polynomial minors. The auxiliary power in the conductor estimate is independent of the power tested in the conclusion.

```mermaid
flowchart TD
  Q["Specified power for every column"] --> R["Reduced differential rows"]
  Q --> L["Lift and contract"]
  R --> E["Branch degree and ramification"]
  L --> N["Nilpotence at adjacent stages"]
  L --> C["Conductor bound"]
  C --> D["Degree of a nonzero minor"]
  D --> W["Columnwise degree floors"]
  D --> F["Frobenius projections"]
  D --> B["Homogeneous basis over the parameters"]
  W --> B
  H["Comparison with the older bound"] --> W
  H --> I["Hilbert polynomial identity"]
```

## What to check

See the [reverse audit](AUDIT.md) for the quantifiers, cochain conventions and verification boundary.

| Statement | Lean declaration | What it proves |
| --- | --- | --- |
| Main Theorem A | [`R6.Statements.mainA`](Statements.lean) | A derivation of strictly negative weight vanishes in characteristic zero. |
| Main Theorem B | [`R6.Statements.mainB`](Statements.lean) | The same conclusion holds in characteristic $p$ above the ratio of the products of relation degrees and variable weights. [The length formula](LengthFormula.lean) identifies that ratio with the dimension. |
| Ramification criterion | [`R6.BranchTheorem.tame`](BranchTheorem.lean) | A separate sufficient condition using an admissible order of the equations. |
| Collapse | [`Standard.halperinFHT`](Standard/Sources.lean) | The seven inputs imply [`Standard.Conjecture`](Standard/Serre.lean). [Check.lean](audit/Check.lean) spells out the hypotheses and asks Lean for the actual zero maps. |

The topological statement uses small compactly generated Hausdorff spaces, with [cube lifting and the actual fibre](SerreSpaces.lean). Rational ellipticity means finite total rational cohomology and finite total rational homotopy in degrees at least two. No finite-type assumption is imposed on the base. In [the filtration](Standard/Filtration.lean), column $i$ and total degree $n$ index bidegree $(i,n-i)$. The conclusion concerns every $r \ge 2$. It asserts neither a splitting of the cohomology ring of the total space nor the converse implication in Appendix A. The separate historical endpoint for surjectivity of restriction has additional hypotheses.

## The seven external results

The numbering agrees with the paper and the first seven arguments of [`Standard.collapseFHT`](Standard/Sources.lean#L19-L37). The two unnumbered assertions in Serre are identified by section and page. The [original paper](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/serre.pdf) also specifies the filtration, signs and product used in the last row.

| No. | Exact input | Mathematical content and source |
| --- | --- | --- |
| 1 | [`CWApprox`](Standard/Structure.lean) | Existence of a connected CW approximation. [Hatcher, Algebraic Topology](https://math.uchicago.edu/~farb/algtop2023/Hatcher.pdf), Proposition 4.13 and Example 4.14. |
| 2 | [`Singular.Hatcher`](Standard/Simplex.lean) | A weak homotopy equivalence induces degreewise bijections on rational singular cohomology. Hatcher, Proposition 4.21. |
| 3 | [`Singular.Theta.Isomorphism chain`](Standard/Theta.lean) | Bijectivity of the map on cohomology induced by the explicit cube-to-simplex map. Serre, Ch. II, §1, p. 442, comparison paragraph. Serre states bijectivity there without giving its proof. |
| 4 | [`Singular.homEulerLaw`](Standard/FHT.lean) | Nonnegative Euler characteristic of a simply connected elliptic CW complex. [Félix–Halperin–Thomas, Rational Homotopy Theory](https://link.springer.com/book/10.1007/978-1-4613-0105-9), §32(e), Proposition 32.16, pp. 447–448, first inequality. See also [Félix–Oprea–Tanré](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/tanre.pdf), Definition 2.73 and Theorem 2.75(2), pp. 84–85. |
| 5 | [`Singular.homPresentation iso`](Standard/FHT.lean) | For such a space with positive Euler characteristic, use the graded presentation on positive even generators with equally many homogeneous relations from Félix–Halperin–Thomas, Proposition 32.16 (i) ⇒ (ii), pp. 447–448. Proposition 32.10, p. 444, concerns Sullivan algebras. |
| 6 | [`Based.Homology`](Standard/VertexChains.lean) | For a path-connected space, inclusion of cubes with all vertices fixed induces an isomorphism on homology. Serre, Ch. II, §3, p. 444, unnumbered assertion, used over the rationals. |
| 7 | [`Based.serreProduct iso s`](Standard/OneProduct.lean) | The multiplicative bigraded second page with fixed vertices. Serre, Ch. II, §§3–4, pp. 444–446, §8, Proposition 6, equation (5) and Theorem 3, pp. 454–456, §10(b), Proposition 8, pp. 458–459, field case with degreewise finite fibre cohomology. |

### How the statements are connected

* [Singular chains](Standard/SingularChains.lean) are finite rational combinations of simplices. [Evaluation](Standard/SingularDuality.lean) identifies cohomology with the dual of homology in each degree, including degree zero. Lean derives finite dimensionality in both directions, eventual vanishing and equality of the Euler sums. [FHT](Standard/FHT.lean) uses these results for inputs 4 and 5.
* Input 7 refers to one [fixed product](Standard/OneProduct.lean). [Uniqueness on pure tensors](Standard/ProductUniqueness.lean) proves the version quantified over all products with that formula. Independently, `Singular.canonicalProduct` proves that the Alexander–Whitney formula specifies a unique multiplication on the singular direct sum.

* The [comparison](Standard/Theta.lean) uses all singular simplices and Serre’s [last-coordinate normalization](Standard/Cubes.lean). Lean proves [the differential formula](Standard/ThetaBoundary.lean) and [the cup formula](Standard/ThetaCup.lean). Naturality follows by composition. [Associativity](Standard/Associativity.lean) on cubical cohomology follows by injectivity from the Alexander–Whitney formula. Cochain associativity for arbitrary cubes is no longer needed.
* The singular [Leibniz rule](Standard/AWRule.lean) and [independence of representatives](Standard/AWProduct.lean) give the cup formula for arbitrary cohomology representatives in [Presentation](Standard/Presentation.lean). The external presentation is a graded algebra isomorphism. It has no field specifying a product on representatives.
* Lean [dualizes the fixed-vertex assertion](Standard/VertexChains.lean), [trivializes local systems](Standard/LocalTrivial.lean), computes [products on pure tensors](Standard/VertexRing.lean) and [transports the bidegrees and signs](Standard/SerreBridge.lean). [Condition R](Standard/SerreLifting.lean) follows from the lifting hypothesis. [Fibre parity](Standard/Signed.lean) removes the sign and [induction](Standard/Advance.lean) handles all later pages.

The earlier [source statements](Standard/Sources.lean) and [transport endpoints](Standard/Transport.lean) remain available. See [the audit](AUDIT.md) for the equivalences.

## Reproduce the checks

With elan, Git, Python 3 and access to the dependencies, run the following from the repository root.

```sh
lake update
lake exe cache get
lake build
lake env lean audit/Check.lean
lake env python3 audit/verify26.py
```

The last command also builds the auxiliary audit modules, runs four batches of axiom checks and verifies [ten convention tests](audit/SerreConvention.lean) separately. The [test output](audit/results/SerreConvention.txt) includes the definition and the axiom dependencies. On a memory-limited machine set `max_workers=1` in [verify26.py](audit/verify26.py). To check the downloaded files, run `sha256sum --check SHA256SUMS` before rebuilding.

The audit covers 214 project modules and [973 named theorems](audit/results/Names.txt), including intermediate and historical results. The independent tests in [Check.lean](audit/Check.lean) test collapse and the explicit Frobenius bound. The [axiom report](audit/results/Axioms.txt) lists only `propext`, `Classical.choice` and `Quot.sound` in the union. Explicit theorem arguments do not appear in that list. Inspect the theorem type as well. The [replay](audit/ReplayFinal.lean) uses Lean's own kernel. Matching a mathematical reference to a Lean proposition remains a human review task.
