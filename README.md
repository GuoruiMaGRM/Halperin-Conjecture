# The Halperin conjecture and negative derivations

**Guorui Ma** · Lean 4.19.0 · mathlib v4.19.0

[Read the paper](Halperin%20conj.pdf) · [LaTeX source](Halperin%20conj.tex) · [Reverse audit](AUDIT.md)

Let $X \to E \to B$ be a Serre fibration of simply connected spaces. If $X$ is rationally elliptic and $\chi(X) \ne 0$, the rational cohomology Serre spectral sequence collapses at $E_2$.

The forward proof of collapse is **formalized in Lean modulo explicitly stated classical topological results**. The [source-level theorem](Standard/Literature.lean) takes seven explicit propositions. The list has changed. Associativity on cohomology is proved, and Serre’s fixed-vertex assertion is now listed separately. The vanishing theorems for weighted Artinian complete intersections are proved independently of these topological inputs.

| Paper | Lean declaration |
| --- | --- |
| Main Theorem A | [R6.Statements.mainA](Statements.lean#L52-L54) |
| Main Theorem B | [R6.Statements.mainB](Statements.lean#L56-L62) |
| Halperin conjecture | [Standard.halperinSources and Standard.collapseFromSources](Standard/Literature.lean) |

[Independent statement checks](audit/Check.lean#L143) use the integer grading, the dimension threshold and ordinary singular cohomology of the fibre. The last check proves vanishing in column $a$ and total degree $a+b$ for every $a,b$ and every $r$ from 2 onward.

## Proof tree

Read from the conclusion down to its ingredients. The numbers in blue follow the original numbering in the table below. The tree shows mathematical dependencies. The [kernel replay log](audit/results/ReplayFinal.txt) records checks on the Lean dependencies.

```mermaid
flowchart TD
  H["Halperin conjecture<br/>Every differential from page 2 vanishes"]
  H --> M["A first nonzero differential would<br/>induce a negative derivation"]
  H --> R["The fibre has no<br/>negative derivations"]
  M --> T["Identify page 2 and<br/>remove the tensor sign"]
  M --> P["Descend the cup product and<br/>advance across zero differentials"]
  T --> S["7b · Multiplicative Serre theorem"]
  T --> J["Fixed-vertex restriction<br/>and tensor products"]
  J --> K["7a · Fixed-vertex homology"]
  T --> W["Trivialize local systems"]
  T --> V["Cube lifting implies lifting<br/>for finite polyhedra"]
  P --> L["Last-coordinate normalization,<br/>Leibniz rule and page quotients"]
  R --> A["Main Theorem A<br/>Characteristic zero"]
  R --> F["Present the fibre algebra<br/>on positive even generators"]
  A --> B["Specialization and Main Theorem B<br/>Characteristic larger than length"]
  B --> D["Ramification bounds, Frobenius<br/>and successive division"]
  F --> U["Alexander–Whitney product<br/>and comparison on cocycles"]
  U --> C["4 · Comparison isomorphism"]
  F --> Y["2–3 · CW approximation<br/>and weak invariance"]
  F --> E["5–6 · Euler inequality and<br/>complete intersection structure"]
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
| Collapse | [`Standard.halperinSources`](Standard/Literature.lean) | The seven inputs imply [`Standard.Conjecture`](Standard/Serre.lean). [Check.lean](audit/Check.lean) spells out the hypotheses and asks Lean for the actual zero maps. |

The topological statement uses small compactly generated Hausdorff spaces, with [cube lifting and the actual fibre](SerreSpaces.lean). Rational ellipticity means finite total rational cohomology and finite total rational homotopy in degrees at least two. No finite-type assumption is imposed on the base. In [the filtration](Standard/Filtration.lean), column $i$ and total degree $n$ index bidegree $(i,n-i)$. The conclusion concerns every $r \ge 2$. It asserts neither a splitting of the cohomology ring of the total space nor the converse implication in Appendix A. The separate historical endpoint for surjectivity of restriction has additional hypotheses.

## The seven external results

The rows follow the arguments of [`collapseFromSources`](Standard/Literature.lean), before the fibration and its hypotheses. We keep the earlier numbering to make the change auditable. Former input 1 is discharged by [`Singular.classAssoc`](Standard/Associativity.lean). Former input 7 is now two separately quantified statements. Each row is a mathematical proposition, sometimes a specialization of several passages in a source.

| No. | Exact input | Mathematical content and source |
| --- | --- | --- |
| 2 | [`CWApprox`](Standard/Structure.lean) | Existence of a connected CW approximation. [Hatcher, Algebraic Topology](https://math.uchicago.edu/~farb/algtop2023/Hatcher.pdf), Proposition 4.13 and Example 4.14. |
| 3 | [`Singular.Hatcher`](Standard/Simplex.lean) | A weak homotopy equivalence induces degreewise bijections on rational singular cohomology. Hatcher, Proposition 4.21. |
| 4 | [`Singular.Theta.Isomorphism chain`](Standard/Theta.lean) | Bijectivity of the map on cohomology induced by the explicit cube-to-simplex map. Serre, Ch. II, §1, p. 442, comparison paragraph. Serre states bijectivity there without giving its proof. |
| 5 | [`Singular.EulerLaw`](Standard/SingularRing.lean) | Nonnegative Euler characteristic of a rationally elliptic CW complex. [Félix–Oprea–Tanré, Algebraic Models in Geometry](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/tanre.pdf), Definition 2.73 and Theorem 2.75(2), pp. 84–85. |
| 6 | [`Singular.Presentation (Singular.classAssoc iso) iso`](Standard/Presentation.lean) | The positive Euler characteristic case has a graded complete intersection presentation. [Amann (2022)](https://ems.press/content/serial-article-files/39025), §1 immediately before (1.1), [Amann–Kennard (2015)](https://ltkennar.expressions.syr.edu/wp-content/uploads/2021/04/AmannKennard15.pdf), Remark 4.5, and [Kennard–Wu (2023)](https://doi.org/10.1080/00927872.2023.2186705), Definition 2.1 and Example 2.3. See also Félix–Halperin–Thomas, Proposition 32.10, cited there. Only the graded presentation is used. |
| 7a | [`Based.Homology`](Standard/VertexChains.lean) | For a path-connected space, inclusion of cubes with all vertices fixed induces an isomorphism on homology. Serre, Ch. II, §3, p. 444, unnumbered assertion, used over the rationals. |
| 7b | [`Based.prop8 s`](Standard/SerreBridge.lean) | The multiplicative bigraded second page with fixed vertices. Serre, Ch. II, §§3–4, pp. 444–446, §8, Proposition 6, equation (5) and Theorem 3, pp. 454–456, §10(b), Proposition 8, pp. 458–459, field case with degreewise finite fibre cohomology. |

### How the statements are connected

* The [comparison](Standard/Theta.lean) uses all singular simplices and Serre’s [last-coordinate normalization](Standard/Cubes.lean). Lean proves [the differential formula](Standard/ThetaBoundary.lean) and [the cup formula](Standard/ThetaCup.lean). Naturality follows by composition. [Associativity](Standard/Associativity.lean) on cubical cohomology follows by injectivity from the Alexander–Whitney formula. Cochain associativity for arbitrary cubes is no longer needed.
* The singular [Leibniz rule](Standard/AWRule.lean) and [independence of representatives](Standard/AWProduct.lean) give the cup formula for arbitrary cohomology representatives in [Presentation](Standard/Presentation.lean). The external presentation is a graded algebra isomorphism. It has no field specifying a product on representatives.
* Lean [dualizes the fixed-vertex assertion](Standard/VertexChains.lean), [trivializes local systems](Standard/LocalTrivial.lean), computes [products on pure tensors](Standard/VertexRing.lean) and [transports the bidegrees and signs](Standard/SerreBridge.lean). [Condition R](Standard/SerreLifting.lean) follows from the lifting hypothesis. [Fibre parity](Standard/Signed.lean) removes the sign and [induction](Standard/Advance.lean) handles all later pages.

The earlier [transport endpoints](Standard/Transport.lean) remain available as intermediate implications. The manuscript in this repository describes the earlier interface. The list above applies to the new Lean endpoint. See [the audit](AUDIT.md) for the exact distinction.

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

The audit covers 208 project modules and [946 named theorems](audit/results/Names.txt), including intermediate and historical results. The independent tests in [Check.lean](audit/Check.lean) test collapse and the explicit Frobenius bound. The [axiom report](audit/results/Axioms.txt) lists only `propext`, `Classical.choice` and `Quot.sound` in the union. Explicit theorem arguments do not appear in that list. Inspect the theorem type as well. The [replay](audit/ReplayFinal.lean) uses Lean's own kernel. Matching a mathematical reference to a Lean proposition remains a human review task.
