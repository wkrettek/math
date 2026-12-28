# Maximum Number of Real Solutions to the Lossless Four-Bus Power Flow Equations

[Read the proof (PDF)](Maximum%20Number%20of%20Real%20Solutions%20to%20the%20Lossless%20Four-Bus%20Power%20Flow%20Equations.pdf) · [Lean 4 proof](FourBus.lean) · [Rational check](verify.py)

**Twenty real solutions are attainable.** Fix the reference angle at bus 1 and take unit voltage magnitudes. In line order $12,13,14,23,24,34$, use weights $(930,930,930,902,900,898)$ and injections $(-3,1,1,1)$. Solve

$$
\sum_{j\ne i} b_{ij}\sin(\theta_i-\theta_j)=P_i,\qquad i=2,3,4.
$$

Angles count modulo $2\pi$. This network has exactly 20 states, each with an invertible angular Jacobian. The count includes unstable equilibria. See [Hauenstein, Problem 4(g)](https://academicweb.nd.edu/~jhauenst/Leipzig2018/ProblemSessionNAG.pdf#page=4) and [Bates et al., §6.1](https://arxiv.org/pdf/2302.08585#page=29).

Pages 1–3 prove the count for the example. Page 4 shows all the states. Pages 5–6 explain why the construction works. Pages 7–8 give the algebraic certificate, and pages 9–12 prove the upper bound for isolated real states including singular cases.

## Check the proof

Run `python3 verify.py` for the independent contraction and inertia calculations. Python's standard library suffices.

With [Lean](https://lean-lang.org/install/) installed, run these commands from this folder. The project pins Lean and Mathlib to v4.19.0.

```sh
lake update
lake exe cache get FourBus.lean
lake env lean -j1 -DElab.async=false FourBus.lean
```

- `FourBus.exactlyTwenty` gives an injective, exhaustive listing of all real unit-vector solutions of the stated network and proves their regularity.
- `FourBus.noTwentyOne` proves that 20 distinct regular solutions exclude any other solution for arbitrary real weights and injections.

The two statements use only `propext`, `Classical.choice` and `Quot.sound`. Lean checks the integer arithmetic by kernel reduction. The general upper bound covering arbitrary singular configurations is a hand proof in the PDF.

## Prior claim

[Jared Vogler’s October 2026 project summary](https://www.jaredvogler.com/side-quests/agentic-maths) reports an earlier candidate with 20 real states for positive couplings and nonzero frequencies. Entry PS-L071 gives no numerical parameters or proof for comparison. Whether it uses the same network or construction remains undetermined. No priority claim is made.
