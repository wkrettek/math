# Identifying a Single Fault in a Square Resistor Grid

[Read the proof (PDF)](Identifying%20a%20Single%20Fault%20in%20a%20Square%20Resistor%20Grid.pdf) · [Physical model](GridFault/Problem.lean) · [Main theorems and open cases](GridFault.lean)

**The all-sizes question remains open.** Lean proves that the three readings determine the faulty wire and its new conductance for every side from 2 through 150 and for four infinite families. A separate exact computation reaches side 1,500. Page 10 of the PDF lists the pairs still to exclude. Page 16 gives the exact proof obligations.

## The fixed experiment

An $n\times n$ square has $n$ vertices per side. Exactly one nearest-neighbor edge changes from unit conductance to a finite real $g\ge 0$, $g\ne 1$. This includes a break at $g=0$. Label the corners clockwise from the top left as $A,B,D,C$. Let $E$ be one step right of $A$.

| Side | Effective resistances measured |
| --- | --- |
| Even | $R_{AB}, R_{AC}, R_{BD}$ |
| Odd | $R_{AB}, R_{AC}, R_{ED}$ |

The probes are chosen before the fault is known. The model assumes exact readings. Two fixed pairs never suffice, even if $g$ is known. With any number of pair measurements, the minimum number of terminal locations is four on even squares and five on odd squares.

## What is proved

In Lean, `m = n - 2`. [`Claim m`](GridFault/Problem.lean) says any two admissible explanations of the same three readings agree in both edge and conductance. The existence of readings is proved separately.

[`Covered.recovers`](GridFault.lean) proves the claim for $2\le n\le150$ and the following sizes, with arbitrary independent nonnegative exponents.

$$
\begin{aligned}
n &= 32\cdot19^a\cdot47^b\cdot71^c \\
  &\text{or }64\cdot19^a\cdot23^b\cdot43^c\cdot17^d \\
  &\text{or }128\cdot3^a\cdot29^b\cdot229^c\cdot281^d \\
  &\text{or }128\cdot3^a\cdot5^b\cdot17^c\cdot19^d.
\end{aligned}
$$

The last two families extend further. For example, in the last line the product $3^a19^d$ can be any positive integer whose prime factors belong to $\{3,7,19,23,47,79,167,197,199\}$. Both powers of $5$ and $17$ remain free. The proofs in [Joint](GridFault/Families/Joint.lean) and [Cubes](GridFault/Families/Cubes.lean) also exhibit infinite sequences of additional allowed primes. The four lines above define the smaller set `Covered` used in the main reduction.

## Where to resume

A fault changes each resistance by a common scalar times the square of the corresponding healthy current. Two distinct edges can explain the same record exactly when their triples of absolute healthy currents are positively proportional. Pages 2–6 of the PDF derive the test.

1. **Exact target.** [`all_sizes_iff`](GridFault.lean) reduces the universal claim to two remaining exclusions outside `Covered`. For even sides rule out `Match3` on `EvenCandidate`. For odd sides rule out `MatchShift` on `OddCandidate`. Page 10 lists the pairs in physical coordinates. Lean stores cut $i$ as $i-1$.
2. **Shorter sufficient target.** [`of_distinct_ratios`](GridFault.lean) needs only injectivity of $J=u^2v^2/(u^2+v^2)^2$ on the horizontal slots off the middle row of each remaining square. Here $u,v$ are the healthy currents driven by $AB,AC$. A repeated $J$ would still require checking the exact triple.
3. **Integer alternatives.** [`even_peak`](GridFault/Primitive.lean) compares a maximum with a sum. [`odd_ed` and `odd_total`](GridFault/Odd/Scalars.lean) compare one entry or the total of a primitive triple. Page 9 works through a small example.

[Vertical wires](GridFault/Odd/Reduction.lean) are distinguishable from each other at every size when the new conductance is given. With unknown conductance, at most one vertical pair per size can compete. Such a pair requires odd $n$ and two different conductances.

### How many wires can have a rival?

Count a wire if **any** allowed change on it could have a second explanation. These fractions are bounds on physical locations. They assume no probability distribution on faults.

| Side length | Fraction of wires that can have a rival |
| --- | --- |
| Every $n$ | [Less than $9/10$](GridFault/Counting.lean) |
| Even $n$ | [At most $1/2$](GridFault/Counting.lean) |
| Multiples of $32$ | [Less than $1/64$](GridFault/Local/Count.lean) |
| $n=128w$ with $\gcd(w,2\cdot43\cdot257)=1$ | [Less than $1/215$](GridFault/Local/Count.lean), [only horizontal wires](GridFault/Local/Positions.lean) |

For example, let $n=32q$. The marks on page 10 give one eligible row per block $b=\lfloor(n/2-1-j)/8\rfloor$ from $0$ to $2q-1$. There are $4q-2b-1$ eligible folded cuts in that row, with one fewer when $b$ is $2$ or $3$ modulo $4$. This gives $4q^2-2\lfloor q/2\rfloor$ folded positions. Each accounts for at most eight wires by cut reflection, row reflection and the choice of wire or partner. For $q\ge2$ the resulting bound is below $2n(n-1)/64$. For $q=1$ the finite proof gives zero.

## Verify the Lean proofs

Run these commands in this directory with [elan](https://github.com/leanprover/elan) installed. The toolchain and dependency revisions are pinned. The first build downloads dependencies and recomputes the finite certificates. It can take hours. On a memory-constrained machine, set `LEAN_NUM_THREADS=1` for the build.

```sh
LEAN_NUM_THREADS=2 lake build
lake env lean Audit.lean
```

[`Audit.lean`](Audit.lean) displays the statement types and axiom dependencies. The only foundations used are Lean's standard `propext`, `Classical.choice` and `Quot.sound`. The [column generator](GridFault/Column.lean) and [ordering code](GridFault/Finite/Build.lean) propose data. The kernel checks the recurrence, error bounds and strict ordering. No stored proof objects or external calculation are needed.

## Reproduce the separate check

[`ratios.cpp`](ratios.cpp) checks the scalar criterion in finite fields. It verifies a prime witness, the rank of the grid Laplacian, Kirchhoff's equations and strict separation on every required slot. Page 8 explains why a successful run proves distinctness over the rationals. This calculation is outside Lean.

```sh
g++ -std=c++17 -O3 ratios.cpp -o /tmp/grid-ratios
/tmp/grid-ratios 2 1500 > /tmp/grid-ratios.csv
sha256sum /tmp/grid-ratios.csv
```

The run covers 1,499 sizes and 1,124,437,750 slots. With LF line endings the CSV has SHA-256 `0f797847df1c989145fb784244a2e625164acaac8fa2f7f6107819054fdb522e`.

## Related work

Fiedorowicz and Basu, [*Identifying faulty edges in resistive electrical networks*](https://arxiv.org/abs/2512.23527), Definition 1.2 and Section 5, study single-edge deletion and suggest grids for further investigation. Here the three pairs are prescribed and the changed conductance is unknown.
