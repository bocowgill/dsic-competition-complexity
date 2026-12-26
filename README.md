# Competition complexity against dominant-strategy revenue

**Working paper forthcoming.**

Consider $n$ additive bidders and $m$ items. Bidders independently draw from the same product distribution of nonnegative item values. Each marginal is regular in the sense that its upper-tail quantile revenue curve is concave. Marginals may differ by item.

Let $c(n,m)$ be the least number of extra bidders that makes separate, reserve-free second-price auctions with $n+c(n,m)$ bidders earn at least as much as the optimal dominant-strategy auction with $n$ bidders, for every such product prior. The benchmark is a supremum over measurable auctions with feasible marginal allocation probabilities, nonnegative expected payments, dominant-strategy incentive compatibility, and individual rationality at every supported report profile. Each report lies in the product of the marginal supports. Revenue is an extended nonnegative expectation. Added bidders draw independently from the same prior.

The theorem proves existence of $c(n,m)$ and that $c(n,m)=\Theta(\sqrt{nm})$ uniformly over $2\le m\le n$ as $n$ grows. The proof exhibits constants $10^{-12}$ and $8$, valid for every $n\ge 40{,}000{,}000{,}000$ in this range. The bounding constants are uniform. The prior witnessing the lower bound can depend on $n,m$ and has an atom at its upper endpoint.

## Statement and proof

The declaration `Arxiv.«2403.03937».dsic_competition_complexity` has the same type as the question in Formal Conjectures PR #10689. The market definitions are reproduced from the PR and its shared additive-auction module under Apache-2.0. The Challenge imports only Mathlib and contains the benchmark definitions and a single theorem placeholder. The Solution repeats the same definitions and proves the theorem independently. The benchmark permits lotteries. The witness for the lower bound is deterministic. [PR #10689](https://github.com/google-deepmind/formal-conjectures/pull/10689).

The lower-bound construction uses a sum of two capped equal-revenue quantile functions. It divides items into blocks and bidders into two groups. The first group receives pair offers, with rival bids determining the admissible menu. The reserve group can buy remaining items individually. Each reserve bidder's menu is computed with that bidder deleted from the pair calculation. Cap bidders buy any remaining item at the cap price. The proof compares both revenues with the same reference payment per item and bounds the gain from pair sales and the cost of unsold items.

The upper bound draws values by independent uniform quantiles. It applies the dominant-strategy envelope inequality at each bidder's smallest quantile, then bounds the nonfavorite contributions by independent row calculations at each score level. A separate term records the limiting revenue at quantile zero. The second-price order statistic covers both terms. This proof includes unbounded supports and uses separate nonnegative integrals.

The order of the upper bound follows from earlier work by Beyhaghi and Weinberg. Derakhshan, Ryu, Weinberg and Xue obtain a matching-order Bayesian lower bound and ask about the dominant-strategy benchmark in §7. The pair-offer construction gives the lower bound for that benchmark. The formalized result concerns the PR's regularity convention, which also appears in Huang's treatment. [Beyhaghi and Weinberg, Theorem 6](https://arxiv.org/pdf/1812.01794#page=11) · [Derakhshan, Ryu, Weinberg and Xue, §7](https://arxiv.org/html/2403.03937v1#S7) · [Huang, §2](https://arxiv.org/html/2610.24973v2#S2).

## Reproduce the checks

With Elan and Git available, fetch the pinned dependency cache and build each library.

```sh
lake exe cache get
lake --wfail build Challenge Solution
```

On Linux with Bubblewrap and Python 3, the following script runs the bundled Comparator, adding Lean's bundled con-ron and NanoDa checkers in a temporary configuration.

```sh
sh scripts/verify-comparator.sh
```

Comparator checks the declaration in independently built environments and permits only `propext`, `Classical.choice` and `Quot.sound`. The checked-in configuration uses standard Palomar keys. Codex was used to formalize the proof in Lean. `formalization.yaml` records the formalization process, citations, and scope. The repository uses the [Apache-2.0 license](LICENSE).
