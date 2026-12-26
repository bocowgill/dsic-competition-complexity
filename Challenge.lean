/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Competition complexity against dominant-strategy revenue

There are $n$ risk-neutral additive bidders and $m$ items with one unit of each item.
Bidder types are independent draws from a common product law. Each item's marginal
has nonnegative support and a concave upper-tail quantile revenue curve. Marginals
may differ across items, and may have atoms or unbounded support.

The benchmark is the supremum of expected revenue over measurable auctions with
nonnegative expected payments, feasible allocation probabilities, dominant-strategy
incentive compatibility and ex-post individual rationality. The comparison auction
sells each item by second price with no reserve to the enlarged set of bidders.
Additional bidders draw independently from the same law.

The theorem asserts that for all sufficiently large $n$ and every $2 \le m \le n$,
the least number of additional bidders that suffices for every such law exists
and is bounded above and below by positive universal constants times $\sqrt{nm}$.
The proof gives constants $10^{-12}$ and $8$ for $n \ge 40{,}000{,}000{,}000$.

The auction definitions and the theorem type come from Formal Conjectures PR #10689.
See the README for the question's source and the relationship to previous bounds.
-/

@[expose] public section

/- This Mathlib-only version includes the definitions from the Formal Conjectures Authors'
   FormalConjecturesForMathlib/Economics/AdditiveAuction.lean through IsFeasibleOn,
   and Arxiv/2403.03937/DSICCompetitionComplexity.lean through Suffices.
   Both excerpts are from PR 10689 at commit 8be4e28e0b207126e06330d1226484847d7f592e
   and are licensed as indicated above. -/
section

open MeasureTheory Set
open scoped BigOperators

namespace Economics.AdditiveAuction

/-- An additive bidder's expected utility from marginal allocation probabilities and a payment. -/
def additiveUtility {ι : Type*} [Fintype ι] (v q : ι → ℝ) (p : ℝ) : ℝ :=
  (∑ i, v i * q i) - p

/-- Receiving no items and paying nothing gives zero utility. -/
@[simp] theorem additiveUtility_zero {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    additiveUtility v 0 0 = 0 := by
  simp [additiveUtility]

/-- Vectors with every coordinate in $[0,1]$, used for valid allocation probabilities. -/
def unitCube (m : ℕ) : Set (Fin m → ℝ) :=
  Icc 0 1

/-- A direct mechanism specifies marginal allocation probabilities and an expected payment
for each report. -/
structure Mechanism (m : ℕ) where
  /-- The probability of receiving each item. -/
  allocation : (Fin m → ℝ) → Fin m → ℝ
  /-- The expected payment to the seller. -/
  payment : (Fin m → ℝ) → ℝ

/-- The expected utility of a buyer with values $x$ who reports $z$. -/
def Mechanism.utility {m : ℕ} (M : Mechanism m) (x z : Fin m → ℝ) : ℝ :=
  additiveUtility x (M.allocation z) (M.payment z)

/-- On the given report space, allocations are valid probabilities, truthful participation
gives nonnegative utility, and truthful reporting maximizes utility. -/
def Mechanism.IsFeasibleOn {m : ℕ} (M : Mechanism m) (reports : Set (Fin m → ℝ)) : Prop :=
  (∀ x ∈ reports, M.allocation x ∈ unitCube m ∧ 0 ≤ M.utility x x) ∧
    ∀ x ∈ reports, ∀ z ∈ reports, M.utility x z ≤ M.utility x x

end Economics.AdditiveAuction
end

/-!
# Competition complexity against the dominant-strategy optimum

Each additive bidder independently draws an item-value vector from the same product prior.
The benchmark allows lotteries. The simple auction sells each item by second price without
a reserve. Competition complexity is the least number of extra bidders that makes the simple
auction match the benchmark for every regular product prior.

## References

* M. Derakhshan, E. Ryu, S. M. Weinberg, and E. Xue,
  *Settling the competition complexity of additive buyers over independent items*,
  [Definition 2.3](https://arxiv.org/html/2403.03937v1#S2) and the
  [dominant-strategy question in §7](https://arxiv.org/html/2403.03937v1#S7).
* Y. Huang, [A Bulow–Klemperer theorem for bundling and improved approximation bounds for simple
  auctions](https://arxiv.org/html/2610.24973v2#S2), for the quantile definition of regularity.
-/

section

open Filter MeasureTheory Set
open Economics.AdditiveAuction (Mechanism)
open scoped BigOperators ENNReal

namespace Arxiv.«2403.03937»

/-- For $0<q<1$, the highest price whose sale probability is at least $q$. -/
noncomputable def upperTailQuantile (F : ProbabilityMeasure ℝ) (q : ℝ) : ℝ :=
  sSup {p : ℝ | 0 ≤ p ∧ ENNReal.ofReal q ≤ (F : Measure ℝ) (Ici p)}

/-- The law is supported on nonnegative values and its quantile revenue curve is concave. -/
def IsNonnegativeRegular (F : ProbabilityMeasure ℝ) : Prop :=
  (F : Measure ℝ) (Ici 0) = 1 ∧
    ConcaveOn ℝ (Ioo 0 1) (fun q ↦ q * upperTailQuantile F q)

/-- A profile of values indexed by bidder and then by item. -/
abbrev Profile (n m : ℕ) := Fin n → Fin m → ℝ

/-- The product of the marginal supports is the set of possible reports by one bidder. -/
def bidderTypes {m : ℕ} (F : Fin m → ProbabilityMeasure ℝ) : Set (Fin m → ℝ) :=
  {x | ∀ j, x j ∈ (F j : Measure ℝ).support}

/-- Report profiles in which each bidder reports a type from the same support. -/
def reportProfiles {m : ℕ} (n : ℕ) (F : Fin m → ProbabilityMeasure ℝ) : Set (Profile n m) :=
  {v | ∀ i, v i ∈ bidderTypes F}

/-- The joint law of $n$ independent draws from the same product prior. -/
noncomputable def profilePrior {m : ℕ} (n : ℕ) (F : Fin m → ProbabilityMeasure ℝ) :
    Measure (Profile n m) :=
  Measure.pi fun _ ↦ (ProbabilityMeasure.pi F : Measure (Fin m → ℝ))

/-- At each fixed profile of rival reports, an auction gives the bidder a direct mechanism. -/
abbrev Auction (n m : ℕ) :=
  (i : Fin n) → ({k : Fin n // k ≠ i} → Fin m → ℝ) → Mechanism m

/-- The direct mechanism faced by bidder $i$ when the other bidders report as in $v$. -/
def Auction.forBidder {n m : ℕ} (A : Auction n m) (v : Profile n m) (i : Fin n) : Mechanism m :=
  A i (fun k ↦ v k)

/-- The marginal allocation probabilities at the report profile. -/
def Auction.allocation {n m : ℕ} (A : Auction n m) (v : Profile n m) : Profile n m :=
  fun i ↦ (A.forBidder v i).allocation (v i)

/-- The expected payment from each bidder at the report profile. -/
def Auction.payment {n m : ℕ} (A : Auction n m) (v : Profile n m) : Fin n → ℝ :=
  fun i ↦ (A.forBidder v i).payment (v i)

/-- The mechanism is measurable and no item is assigned more than once. Against every fixed
profile of rival reports, truthful reporting maximizes utility and gives nonnegative utility.
The benchmark also requires every expected payment to be nonnegative. -/
def Auction.IsAdmissible {n m : ℕ} (A : Auction n m) (F : Fin m → ProbabilityMeasure ℝ) : Prop :=
  Measurable (fun v : reportProfiles n F ↦ A.allocation v) ∧
    Measurable (fun v : reportProfiles n F ↦ A.payment v) ∧
    ∀ v ∈ reportProfiles n F,
      (∀ i, (A.forBidder v i).IsFeasibleOn (bidderTypes F)) ∧
      (∀ j, (∑ i, A.allocation v i j) ≤ 1) ∧ ∀ i, 0 ≤ A.payment v i

/-- The supremum of expected revenues over admissible auctions with $n$ bidders. -/
noncomputable def optimalDSICRevenue {m : ℕ} (n : ℕ) (F : Fin m → ProbabilityMeasure ℝ) :
    ℝ≥0∞ :=
  ⨆ A : {A : Auction n m // A.IsAdmissible F},
    ∫⁻ v in reportProfiles n F, ∑ i, ENNReal.ofReal (A.1.payment v i) ∂profilePrior n F

/-- The second-highest nonnegative bid is the largest minimum of two distinct bidders' bids.
With fewer than two bidders the payment is zero. -/
def secondHighest {n : ℕ} (bid : Fin n → ℝ) : ℝ≥0∞ :=
  Finset.univ.sup fun i ↦ (Finset.univ.erase i).sup fun k ↦ ENNReal.ofReal (min (bid i) (bid k))

/-- The expected total of the second-highest bids when each item is sold without a reserve. -/
noncomputable def separateSecondPriceRevenue {m : ℕ} (n : ℕ)
    (F : Fin m → ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ∑ j, secondHighest (fun i ↦ v i j) ∂profilePrior n F

/-- With $c$ extra independent bidders, separate second-price auctions match the
dominant-strategy optimum for the original $n$ bidders under every regular product prior. -/
def Suffices (n m c : ℕ) : Prop :=
  ∀ F : Fin m → ProbabilityMeasure ℝ, (∀ j, IsNonnegativeRegular (F j)) →
    optimalDSICRevenue n F ≤ separateSecondPriceRevenue (n + c) F

end Arxiv.«2403.03937»
end

end

public section

open Filter Set Arxiv.«2403.03937»
namespace DSICCompetition

/-- The least sufficient number of additional bidders grows as $\Theta(\sqrt{nm})$,
with constants uniform for $2 \le m \le n$ as $n$ tends to infinity. -/
theorem dsic_competition_complexity :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      ∀ m : ℕ, 2 ≤ m → m ≤ n →
        ∃ c : ℕ, IsLeast {k | Suffices n m k} c ∧
          a * Real.sqrt ((n : ℝ) * m) ≤ c ∧ (c : ℝ) ≤ b * Real.sqrt ((n : ℝ) * m) := by
  sorry

end DSICCompetition
end
