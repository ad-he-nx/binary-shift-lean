# Counterexamples to a conjecture of Einsiedler and Lindenstrauss

Adam Henriksson · [Zenodo](https://zenodo.org/records/25712284) · [Statements](Challenge.lean) · [Proofs](Solution.lean)

For each rank $R\ge 2$, put $n=2R+2$ and let

$$
X=\mathrm{SL}_n(\mathbb R\times\mathbb Q_3)\,/\,\mathrm{SL}_n(\mathbb Z[1/3]).
$$

The denominator uses the same element of $\mathbb Z[1/3]$ at both places. A closed discrete diagonal copy of $\mathbb Z^R$ preserves a compact set $C\subset X$ with a continuous factor onto the two-sided binary shift. Every lower-rank factor arising from the group homomorphisms below is constant on $C$. The symbolic factor distinguishes points there.

## Which conjecture?

[Einsiedler and Lindenstrauss, Conjecture 2.4](https://math.huji.ac.il/~elon/Publications/ICM2006.pdf) asks about homogeneity and lower-rank algebraic factors for higher-rank diagonal actions. The example uses a compact twist by powers of the 3-adic unit 4. This places it outside the class-A hypotheses of [Lindenstrauss, Conjecture 4](https://arxiv.org/abs/2101.11114v1). The full positive real diagonal action on real unimodular lattices is a separate problem.

A compact average of translates of a homogeneous measure can already exhibit nonhomogeneity. See [Einsiedler and Lindenstrauss, §3.1](https://arxiv.org/abs/1502.05133v2). The singularity statement here rules out even such averages. [Wang, §9](https://arxiv.org/abs/1309.6223v1) gives a related obstruction to invariant fibrations in a nilmanifold setting.

## The common construction

`BinaryShift.Counterexample.unrestricted` states the principal assertions of Theorem 2 and the counterexample on the full quotient. Inside Lean, $r=R-2$. In particular rank two gives dimension six. The group, $C$, the action $T$, the factor map $\pi$ and a smooth compactly supported function reading the zeroth digit are fixed before the input law is chosen.

For each shift-ergodic binary probability $\eta$ that gives zero mass to every prescribed one-sided future, an ergodic probability $\mu$ on $C$ projects to $\eta$. For $a\in\mathbb Z^R$, the factor action is the shift by $a_0$ and

$$
h_\mu(T_a)=|a_0|\,h_\eta(\mathrm{shift}).
$$

[PaperEntropy.lean](BinaryShift/PaperEntropy.lean) identifies the entropy bound used in the statement with the supremum of finite-partition entropy rates. A choice of input gives zero entropy in every direction and pure point spectrum. Every orbit in the support of that lift is dense there, and the support carries a unique invariant probability.

On the full quotient there is a compactly supported ergodic probability with zero entropy in every direction. It gives zero mass to all two-sided translates of proper rational algebraic subgroups projected to $X$. It is neither homogeneous nor almost homogeneous. The latter class includes averages of translates of a homogeneous probability over a homogeneous probability space, as specified by [IsAverage](BinaryShift/Homogeneous.lean). The example is mutually singular to every probability in that class.

## The factor obstruction

Let $A$ be a finite-index subgroup of the acting lattice and $L$ a closed subgroup of the ambient group containing its image. Every positive-mass orbit $Lg\Gamma$ contains $C$. For a continuous homomorphism $\varphi:L\to P$ to a first-countable Hausdorff topological group, lower rank means that the image of $A$ contains no discrete copy of $\mathbb Z^R$. If a closed subgroup $B\le P$ contains the image of the orbit stabilizer, then the map

$$
\ell g\Gamma\longmapsto\varphi(\ell)B
$$

is constant on $C$. The [factor argument](BinaryShift/Factor.lean) passes from the finite place to the real coordinate using density of the diagonal arithmetic parameters. The obstruction persists for measures absolutely continuous with respect to the lift. The restriction to $A$ splits into at most its index many equal-mass ergodic components, each with the same obstructions.

`BinaryShift.Counterexample.edge_generation` is [Lemma 3](BinaryShift/Generation.lean). The transvections along the edges of a strongly connected directed graph generate the entire special linear group over any field. Commutators extend the available transvections along directed paths.

## Scope of the comparison

[Paper.lean](BinaryShift/Paper.lean) gives the construction with its specific witnesses. [Counterexample.lean](BinaryShift/Counterexample.lean) puts the probability on the full quotient. The comparison states the existence of the lift and of the ambient example separately. The general Lemma 1, the finite-cover and mixing arguments and Sections 3–8 lie outside the comparison.

Run `lake env lean scripts/Verify.lean` after the build to check the rank-two example, the fair Bernoulli input and the axiom dependencies of the imported BinaryShift declarations.

## Verification

[Challenge.lean](Challenge.lean) imports only Mathlib. Each proof placeholder corresponds to a theorem in [Solution.lean](Solution.lean), which imports the proof library independently. [comparator.json](comparator.json) lists the targets and permitted axioms. [formalization.yaml](formalization.yaml) records the correspondence with the paper.

The project uses Lean 4.37.1 and Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. With Git, elan and Python 3.11 or later installed, run the following from the repository root.

```sh
python3 scripts/check.py
lake exe cache get
lake build Challenge Solution
python3 scripts/audit.py
```

The audit checks the transitive axiom dependencies of the comparison targets against `propext`, `Classical.choice` and `Quot.sound`. On Linux with Bubblewrap installed, `scripts/verify-comparator.sh` also runs Lean’s Comparator. The [preflight workflow](.github/workflows/preflight.yml) runs Palomar’s full mechanical checks.

[Sources and attribution](NOTICE.md) · [CC BY 4.0](LICENSE)
