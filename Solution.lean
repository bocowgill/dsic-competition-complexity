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
# Proof of the competition complexity theorem

The lower bound constructs a regular product prior with identical item marginals
and a deterministic auction. The upper bound uses independent quantiles and
compares the expected contribution of each item to a second-price order statistic.
The benchmark definitions are the same as in the Challenge.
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

section
open Finset MeasureTheory Arxiv.«2403.03937»
open Economics.AdditiveAuction
open scoped Classical

noncomputable section
namespace PricePair

variable {n m : ℕ}

/-- Prices and the first group of bidders. The remaining bidders are in the reserve group. -/
structure Rules (n : ℕ) where
  front : Finset (Fin n)
  B : ℝ
  L : ℝ
  d : ℝ
  base : 0 ≤ B
  tail : 0 < L
  spread : 0 < d

namespace Rules
variable (c : Rules n)

def cap := c.B + c.L

def singlePrice := c.B + c.d

def pairPrice := 2 * c.B + 3 * c.d

abbrev Items (m : ℕ) := Finset (Fin m)

def val (x : Fin m → ℝ) (s : Items m) := ∑ j ∈ s, x j

def Bounded (v : Profile n m) : Prop := ∀ i j, v i j ≤ c.cap

/-- A rival marks this item and a second distinct item. -/
def Conflict (v : Profile n m) (i : Fin n) (j : Fin m) : Prop :=
  c.B - c.L ≤ v i j ∧ ∃ k, k ≠ j ∧ c.B - c.L ≤ v i k

/-- The optional deleted bidder is ignored in the cap test only. Any deleted bidder used
by the rule is from the reserve group, so the conflict test is unchanged. -/
def Listed (v : Profile n m) (del : Option (Fin n)) (i : Fin n) (s : Items m) : Prop :=
  i ∈ c.front ∧ s.card = 2 ∧
    (∀ j, j ∈ s → ∀ r, r ≠ i → del ≠ some r → v r j ≠ c.cap) ∧
    ∀ j, j ∈ s → ∀ r, r ∈ c.front → r ≠ i → ¬c.Conflict v r j

def Live (v : Profile n m) (del : Option (Fin n)) (i : Fin n) (s : Items m) : Prop :=
  c.Listed v del i s ∧ c.pairPrice ≤ val (v i) s

def best (v : Profile n m) (i : Fin n) : Finset (Items m) :=
  univ.filter fun s ↦ c.Live v none i s ∧
    ∀ t, c.Live v none i t → val (v i) t ≤ val (v i) s

/-- Pick a maximizer by a fixed choice on the finite set of maximizers. -/
def pick (a : Finset (Items m)) : Items m :=
  if h : a.Nonempty then h.choose else ∅

def pair (v : Profile n m) (i : Fin n) := pick (c.best v i)

/-- The offer is based on the profile of other bidders alone. -/
def Offered (v : Profile n m) (i : Fin n) (j : Fin m) : Prop :=
  i ∉ c.front ∧ (∀ r, r ≠ i → v r j ≠ c.cap) ∧
    (∀ r, r ∉ c.front → r < i → v r j < c.singlePrice) ∧
    ∀ a s, c.Live v (some i) a s → j ∉ s

def singles (v : Profile n m) (i : Fin n) : Items m :=
  univ.filter fun j ↦ c.Offered v i j ∧ c.singlePrice ≤ v i j

def regular (v : Profile n m) (i : Fin n) := c.pair v i ∪ c.singles v i

def atCap (v : Profile n m) (i : Fin n) : Items m :=
  univ.filter fun j ↦ v i j = c.cap ∧ (∀ r, r < i → v r j ≠ c.cap) ∧
    ∀ a, j ∉ c.regular v a

def win (v : Profile n m) (i : Fin n) := c.regular v i ∪ c.atCap v i

def fee (s : Items m) : ℝ := if s = ∅ then 0 else c.pairPrice

def charge (v : Profile n m) (i : Fin n) : ℝ :=
  c.fee (c.pair v i) + (∑ _j ∈ c.singles v i, c.singlePrice) + ∑ _j ∈ c.atCap v i, c.cap

variable {c} {v w : Profile n m} {i r : Fin n} {j : Fin m} {s t : Items m}

@[simp] theorem mem_singles :
    j ∈ c.singles v i ↔ c.Offered v i j ∧ c.singlePrice ≤ v i j := by
  simp [singles]

@[simp] theorem mem_atCap :
    j ∈ c.atCap v i ↔ v i j = c.cap ∧ (∀ r, r < i → v r j ≠ c.cap) ∧
      ∀ a, j ∉ c.regular v a := by
  simp [atCap]

theorem choice_mem {a : Finset (Items m)} (h : a.Nonempty) : pick a ∈ a := by
  simpa only [pick, dite_eq_left h] using h.choose_spec

theorem best_mem :
    s ∈ c.best v i ↔ c.Live v none i s ∧
      ∀ t, c.Live v none i t → val (v i) t ≤ val (v i) s := by
  simp [best]

theorem pair_live (hne : c.pair v i ≠ ∅) : c.Live v none i (c.pair v i) :=
  (best_mem.mp (choice_mem (show (c.best v i).Nonempty from
    Classical.byContradiction fun h ↦ hne (by simp [pair, pick, h])))).1

theorem live_best (hs : c.Live v none i s) : (c.best v i).Nonempty := by
  let a := univ.filter (c.Live v none i)
  obtain ⟨t, ht, hmax⟩ := a.exists_max_image (val (v i)) ⟨s, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
  exact ⟨t, best_mem.mpr ⟨(mem_filter.mp ht).2, fun q hq ↦
    hmax q (mem_filter.mpr ⟨mem_univ _, hq⟩)⟩⟩

theorem live_pick (hs : c.Live v none i s) :
    c.Live v none i (c.pair v i) ∧ val (v i) s ≤ val (v i) (c.pair v i) :=
  let h := best_mem.mp (choice_mem (live_best hs))
  ⟨h.1, h.2 _ hs⟩

theorem live_ne {del : Option (Fin n)} (hs : c.Live v del i s) : s ≠ ∅ := by
  exact fun e ↦ absurd (e ▸ hs.1.2.1 : (∅ : Items m).card = 2) (by simp)

theorem live_delete (hs : c.Live v none i s) (r : Fin n) : c.Live v (some r) i s :=
  ⟨⟨hs.1.1, hs.1.2.1, fun j hj a ha _ ↦ hs.1.2.2.1 j hj a ha (by simp),
    hs.1.2.2.2⟩, hs.2⟩

theorem live_conflict {del : Option (Fin n)} (hv : c.Bounded v)
    (hs : c.Live v del i s) (hj : j ∈ s) : c.Conflict v i j := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hs.1.2.1
  have hsum : 2 * c.B + 3 * c.d ≤ v i a + v i b := by
    simpa [pairPrice, val, hab] using hs.2
  have ha : c.B - c.L ≤ v i a := by
    linarith only [hsum, c.spread, show v i b ≤ c.B + c.L from hv i b]
  have hb : c.B - c.L ≤ v i b := by
    linarith only [hsum, c.spread, show v i a ≤ c.B + c.L from hv i a]
  exact (mem_insert.mp hj).elim
    (fun e ↦ e.symm ▸ (show c.Conflict v i a from ⟨ha, b, hab.symm, hb⟩))
    (fun h ↦ (mem_singleton.mp h).symm ▸ (show c.Conflict v i b from ⟨hb, a, hab, ha⟩))

theorem pair_spec (hj : j ∈ c.pair v i) : c.Live v none i (c.pair v i) :=
  pair_live (ne_empty_of_mem hj)

theorem pair_unique (hv : c.Bounded v) (hi : j ∈ c.pair v i) (hr : j ∈ c.pair v r) :
    i = r :=
  Classical.byContradiction fun h ↦
    (pair_spec hr).1.2.2.2 j hr i (pair_spec hi).1.1 h (live_conflict hv (pair_spec hi) hi)

theorem pair_single (hi : j ∈ c.pair v i) (hr : j ∈ c.singles v r) : False :=
  (mem_singles.mp hr).1.2.2.2 i _ (live_delete (pair_spec hi) r) hi

theorem singles_prior (hi : j ∈ c.singles v i) (hr : j ∈ c.singles v r) : ¬i < r :=
  fun h ↦ not_lt.mpr (mem_singles.mp hi).2
    ((mem_singles.mp hr).1.2.2.1 i (mem_singles.mp hi).1.1 h)

theorem regular_unique (hv : c.Bounded v) (hi : j ∈ c.regular v i)
    (hr : j ∈ c.regular v r) : i = r :=
  (mem_union.mp hi).elim
    (fun x ↦ (mem_union.mp hr).elim (pair_unique hv x) (fun y ↦ (pair_single x y).elim))
    (fun x ↦ (mem_union.mp hr).elim (fun y ↦ (pair_single y x).elim)
      (fun y ↦ le_antisymm (not_lt.mp (singles_prior y x)) (not_lt.mp (singles_prior x y))))

theorem cap_prior (hi : j ∈ c.atCap v i) (hr : j ∈ c.atCap v r) : ¬i < r :=
  fun h ↦ (mem_atCap.mp hr).2.1 i h (mem_atCap.mp hi).1

theorem unique (hv : c.Bounded v) (hi : j ∈ c.win v i) (hr : j ∈ c.win v r) :
    i = r :=
  (mem_union.mp hi).elim
    (fun x ↦ (mem_union.mp hr).elim (regular_unique hv x)
      (fun y ↦ ((mem_atCap.mp y).2.2 i x).elim))
    (fun x ↦ (mem_union.mp hr).elim (fun y ↦ ((mem_atCap.mp x).2.2 r y).elim)
      (fun y ↦ le_antisymm (not_lt.mp (cap_prior y x)) (not_lt.mp (cap_prior x y))))

theorem feasible (hv : c.Bounded v) (j : Fin m) :
    (∑ i, if j ∈ c.win v i then (1 : ℝ) else 0) ≤ 1 := by
  by_cases h : ∃ i, j ∈ c.win v i
  · exact h.elim fun i hi ↦ calc
      _ = (if j ∈ c.win v i then (1 : ℝ) else 0) := sum_eq_single_of_mem i (mem_univ i)
        (fun r _ hri ↦ ite_eq_right fun hr ↦ hri (unique hv hr hi))
      _ ≤ 1 := by simp [hi]
  · simp [show ∀ i, j ∉ c.win v i from fun i hi ↦ h ⟨i, hi⟩]

/-- Two profiles that agree on every rival's report. -/
def Rivals (i : Fin n) (v w : Profile n m) : Prop := ∀ r, r ≠ i → v r = w r

theorem Rivals.symm (h : Rivals i v w) : Rivals i w v :=
  fun r hr ↦ (h r hr).symm

theorem listed_rivals (h : Rivals i v w) (hs : c.Listed v none i s) :
    c.Listed w none i s :=
  ⟨hs.1, hs.2.1, fun j hj r hr hd ↦ (h r hr) ▸ hs.2.2.1 j hj r hr hd,
    fun j hj r ha hr ↦ (show ¬c.Conflict w r j by
      simpa only [Conflict, h r hr] using hs.2.2.2 j hj r ha hr)⟩

theorem deleted_rivals (h : Rivals i v w) (hi : i ∉ c.front)
    (hs : c.Live v (some i) r s) : c.Live w (some i) r s :=
  have hr : r ≠ i := fun e ↦ hi (e ▸ hs.1.1)
  ⟨⟨hs.1.1, hs.1.2.1, fun j hj a ha hd ↦
    (h a (fun e ↦ hd (congrArg some e.symm))) ▸ hs.1.2.2.1 j hj a ha hd,
    fun j hj a ha har ↦ (show ¬c.Conflict w a j by
      simpa only [Conflict, h a (fun e ↦ hi (e ▸ ha))] using hs.1.2.2.2 j hj a ha har)⟩,
    (h r hr) ▸ hs.2⟩

theorem offered_rivals (h : Rivals i v w) (ho : c.Offered v i j) : c.Offered w i j :=
  ⟨ho.1, fun r hr ↦ (h r hr) ▸ ho.2.1 r hr,
    fun r ha hr ↦ (h r hr.ne) ▸ ho.2.2.1 r ha hr,
    fun _ _ hs ↦ ho.2.2.2 _ _ (deleted_rivals h.symm ho.1 hs)⟩

/-- Utility from just the pair at the report profile, evaluated at the vector x. -/
def pairUtility (c : Rules n) (v : Profile n m) (i : Fin n) (x : Fin m → ℝ) :=
  val x (c.pair v i) - c.fee (c.pair v i)

theorem pair_ir (c : Rules n) (v : Profile n m) (i : Fin n) :
    0 ≤ c.pairUtility v i (v i) := by
  by_cases h : c.pair v i = ∅
  · simp [pairUtility, h, val, fee]
  · simpa [pairUtility, fee, h] using (pair_live h).2

theorem pair_ic (hr : Rivals i v w) :
    c.pairUtility w i (v i) ≤ c.pairUtility v i (v i) := by
  by_cases h : c.pair w i = ∅
  · simpa [pairUtility, h, val, fee] using pair_ir c v i
  · by_cases hp : c.pairPrice ≤ val (v i) (c.pair w i)
    · have hmax := live_pick (s := c.pair w i) (v := v) (i := i)
        ⟨listed_rivals hr.symm (pair_live h).1, hp⟩
      simpa [pairUtility, fee, h, live_ne hmax.1] using hmax.2
    · exact le_trans (by simpa [pairUtility, fee, h] using (not_le.mp hp).le) (pair_ir c v i)

def singleUtility (c : Rules n) (v : Profile n m) (i : Fin n) (x : Fin m → ℝ) :=
  ∑ j ∈ c.singles v i, (x j - c.singlePrice)

theorem singles_ir (c : Rules n) (v : Profile n m) (i : Fin n) :
    0 ≤ c.singleUtility v i (v i) :=
  sum_nonneg fun _ hj ↦ sub_nonneg.mpr (mem_singles.mp hj).2

theorem singles_ic (hr : Rivals i v w) :
    c.singleUtility w i (v i) ≤ c.singleUtility v i (v i) := by
  simp only [singleUtility, singles, sum_filter]
  refine sum_le_sum fun j _ ↦ ?_
  split_ifs with hw hv hv
  · exact le_rfl
  · exact sub_nonpos.mpr (not_le.mp (fun p ↦ hv ⟨offered_rivals hr.symm hw.1, p⟩)).le
  · exact sub_nonneg.mpr hv.2
  · exact le_rfl

def capUtility (c : Rules n) (v : Profile n m) (i : Fin n) (x : Fin m → ℝ) :=
  ∑ j ∈ c.atCap v i, (x j - c.cap)

theorem cap_truth (c : Rules n) (v : Profile n m) (i : Fin n) :
    c.capUtility v i (v i) = 0 :=
  sum_eq_zero fun _ hj ↦ sub_eq_zero.mpr (mem_atCap.mp hj).1

theorem cap_ic (h : ∀ j, v i j ≤ c.cap) : c.capUtility w i (v i) ≤ 0 :=
  sum_nonpos fun j _ ↦ sub_nonpos.mpr (h j)

theorem pair_disjoint (c : Rules n) (v : Profile n m) (i : Fin n) :
    Disjoint (c.pair v i) (c.singles v i) :=
  disjoint_left.mpr fun _ hp hs ↦ pair_single hp hs

theorem cap_disjoint (c : Rules n) (v : Profile n m) (i : Fin n) :
    Disjoint (c.regular v i) (c.atCap v i) :=
  disjoint_left.mpr fun _ hr hc ↦ (mem_atCap.mp hc).2.2 i hr

def payout (c : Rules n) (v : Profile n m) (i : Fin n) (x : Fin m → ℝ) :=
  val x (c.win v i) - c.charge v i

theorem payout_split (c : Rules n) (v : Profile n m) (i : Fin n) (x : Fin m → ℝ) :
    c.payout v i x = c.pairUtility v i x + c.singleUtility v i x + c.capUtility v i x := by
  rw [payout, val, win, sum_union (cap_disjoint c v i), regular, sum_union (pair_disjoint c v i)]
  simp only [charge, pairUtility, val, singleUtility, capUtility, sum_sub_distrib]
  rw [add_sub_add_comm, add_sub_add_comm]

theorem participation (c : Rules n) (v : Profile n m) (i : Fin n) :
    0 ≤ c.payout v i (v i) := by
  simpa only [payout_split, cap_truth, add_zero] using
    add_nonneg (pair_ir c v i) (singles_ir c v i)

theorem dominant (h : ∀ j, v i j ≤ c.cap) (hr : Rivals i v w) :
    c.payout w i (v i) ≤ c.payout v i (v i) := by
  simpa only [payout_split, cap_truth] using
    add_le_add (add_le_add (pair_ic (c := c) hr) (singles_ic hr)) (cap_ic (w := w) h)

theorem charge_nonneg (c : Rules n) (v : Profile n m) (i : Fin n) : 0 ≤ c.charge v i := by
  have h : 0 ≤ c.pairPrice :=
    add_nonneg (mul_nonneg (by norm_num) c.base) (mul_nonneg (by norm_num) c.spread.le)
  exact add_nonneg
    (add_nonneg (ite_nonneg le_rfl h) (sum_nonneg fun _ _ ↦ add_nonneg c.base c.spread.le))
    (sum_nonneg fun _ _ ↦ add_nonneg c.base c.tail.le)

variable (c)
abbrev Others (i : Fin n) (m : ℕ) := {r : Fin n // r ≠ i} → Fin m → ℝ

/-- Reassemble reports from the rivals and the bidder. -/
def reported (i : Fin n) (y : Others i m) (x : Fin m → ℝ) : Profile n m :=
  fun r ↦ if h : r = i then x else y ⟨r, h⟩

@[simp] theorem reported_self (i : Fin n) (y : Others i m) (x : Fin m → ℝ) :
    reported i y x i = x := by simp [reported]

theorem reported_rivals (i : Fin n) (y : Others i m) (x z : Fin m → ℝ) :
    Rivals i (reported i y x) (reported i y z) :=
  fun _ h ↦ by simp [reported, h]

theorem reported_eq (v : Profile n m) (i : Fin n) :
    reported i (fun r ↦ v r) (v i) = v := by
  funext r
  by_cases h : r = i
  · simp [reported, h]
  · simp [reported, h]

def auction (m : ℕ) : Auction n m :=
  fun i y ↦ ⟨fun z j ↦ if j ∈ c.win (reported i y z) i then 1 else 0,
              fun z ↦ c.charge (reported i y z) i⟩

theorem allocation_eq (v : Profile n m) (i : Fin n) (j : Fin m) :
    (c.auction m).allocation v i j = if j ∈ c.win v i then 1 else 0 := by
  simp only [Auction.allocation, Auction.forBidder, auction, reported_eq]

theorem payment_eq (v : Profile n m) (i : Fin n) :
    (c.auction m).payment v i = c.charge v i := by
  simp only [Auction.payment, Auction.forBidder, auction, reported_eq]

theorem utility_eq (i : Fin n) (y : Others i m) (x z : Fin m → ℝ) :
    (c.auction m i y).utility x z = c.payout (reported i y z) i x := by
  simp only [auction, Mechanism.utility, additiveUtility, mul_ite, mul_zero, mul_one, payout, val]
  rw [sum_ite_mem, univ_inter]

def Supports (F : Fin m → ProbabilityMeasure ℝ) : Prop :=
  ∀ j, (F j : Measure ℝ).support ⊆ Set.Iic c.cap

variable {F : Fin m → ProbabilityMeasure ℝ}

theorem mechanism {c : Rules n} (hF : c.Supports F) (i : Fin n) (y : Others i m) :
    (c.auction m i y).IsFeasibleOn (bidderTypes F) := by
  refine ⟨fun x _ ↦ ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, ?_⟩, fun x hx z _ ↦ ?_⟩
  · exact ite_nonneg zero_le_one le_rfl
  · by_cases h : j ∈ c.win (reported i y x) i
    · simp [auction, h]
    · simp [auction, h]
  · simpa only [utility_eq, reported_self] using participation c (reported i y x) i
  · have h : ∀ j, reported i y x i j ≤ c.cap := fun j ↦
      by simpa only [reported_self] using (show x j ≤ c.cap from hF j (hx j))
    simpa only [utility_eq, reported_self] using dominant h (reported_rivals i y x z)

section Measurability

theorem measurable_bid (i : Fin n) (j : Fin m) : Measurable fun v : Profile n m ↦ v i j :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

theorem measurable_val (i : Fin n) (s : Items m) :
    Measurable fun v : Profile n m ↦ val (v i) s :=
  s.measurable_sum fun j _ ↦ measurable_bid i j

theorem measurable_conflict (i : Fin n) (j : Fin m) :
    Measurable fun v : Profile n m ↦ c.Conflict v i j :=
  (measurable_const.le' (measurable_bid i j)).and
    (Measurable.exists fun k ↦ measurable_const.and (measurable_const.le' (measurable_bid i k)))

theorem measurable_listed (del : Option (Fin n)) (i : Fin n) (s : Items m) :
    Measurable fun v : Profile n m ↦ c.Listed v del i s :=
  measurable_const.and (measurable_const.and <| Measurable.and
    (Measurable.forall fun j ↦ measurable_const.imp <| Measurable.forall fun r ↦
      measurable_const.imp <| measurable_const.imp ((measurable_bid r j).eq_const c.cap).not)
    (Measurable.forall fun j ↦ measurable_const.imp <| Measurable.forall fun r ↦
      measurable_const.imp <| measurable_const.imp (c.measurable_conflict r j).not))

theorem measurable_live (del : Option (Fin n)) (i : Fin n) (s : Items m) :
    Measurable fun v : Profile n m ↦ c.Live v del i s :=
  (c.measurable_listed del i s).and (measurable_const.le' (measurable_val i s))

theorem measurable_best (i : Fin n) :
    Measurable fun v : Profile n m ↦ c.best v i := by
  refine measurable_finset_iff.mpr fun s ↦ ?_
  simp_rw [best_mem]
  exact (c.measurable_live none i s).and (Measurable.forall fun t ↦
    (c.measurable_live none i t).imp ((measurable_val i t).le' (measurable_val i s)))

theorem measurable_pair (i : Fin n) :
    Measurable fun v : Profile n m ↦ c.pair v i :=
  (measurable_of_finite pick).comp (c.measurable_best i)

theorem measurable_offered (i : Fin n) (j : Fin m) :
    Measurable fun v : Profile n m ↦ c.Offered v i j :=
  measurable_const.and <| Measurable.and
    (Measurable.forall fun r ↦ measurable_const.imp ((measurable_bid r j).eq_const c.cap).not)
    (Measurable.and
      (Measurable.forall fun r ↦ measurable_const.imp <|
        measurable_const.imp ((measurable_bid r j).lt measurable_const))
      (Measurable.forall fun a ↦ Measurable.forall fun s ↦
        (c.measurable_live (some i) a s).imp measurable_const))

theorem measurable_singles (i : Fin n) :
    Measurable fun v : Profile n m ↦ c.singles v i := by
  refine measurable_finset_iff.mpr fun j ↦ ?_
  simp_rw [mem_singles]
  exact (c.measurable_offered i j).and (measurable_const.le' (measurable_bid i j))

theorem measurable_regular (i : Fin n) :
    Measurable fun v : Profile n m ↦ c.regular v i := by
  refine measurable_finset_iff.mpr fun j ↦ ?_
  simp_rw [regular, mem_union]
  exact (measurable_finset_iff.mp (c.measurable_pair i) j).or
    (measurable_finset_iff.mp (c.measurable_singles i) j)

theorem measurable_atCap (i : Fin n) :
    Measurable fun v : Profile n m ↦ c.atCap v i := by
  refine measurable_finset_iff.mpr fun j ↦ ?_
  simp_rw [mem_atCap]
  exact ((measurable_bid i j).eq_const c.cap).and <| Measurable.and
    (Measurable.forall fun r ↦ measurable_const.imp ((measurable_bid r j).eq_const c.cap).not)
    (Measurable.forall fun a ↦ (measurable_finset_iff.mp (c.measurable_regular a) j).not)

theorem measurable_win (i : Fin n) :
    Measurable fun v : Profile n m ↦ c.win v i := by
  refine measurable_finset_iff.mpr fun j ↦ ?_
  simp_rw [win, mem_union]
  exact (measurable_finset_iff.mp (c.measurable_regular i) j).or
    (measurable_finset_iff.mp (c.measurable_atCap i) j)

theorem measurable_charge (i : Fin n) :
    Measurable fun v : Profile n m ↦ c.charge v i :=
  ((measurable_of_finite c.fee |>.comp (c.measurable_pair i)).add
    ((measurable_of_finite fun s : Items m ↦ ∑ _j ∈ s, c.singlePrice).comp
      (c.measurable_singles i))).add
    ((measurable_of_finite fun s : Items m ↦ ∑ _j ∈ s, c.cap).comp (c.measurable_atCap i))

theorem measurable_allocation (m : ℕ) :
    Measurable (c.auction m).allocation := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp_rw [allocation_eq]
  exact Measurable.ite (measurableSet_setOfPred.mpr
    (measurable_finset_iff.mp (c.measurable_win i) j)) measurable_const measurable_const

theorem measurable_payment (m : ℕ) :
    Measurable (c.auction m).payment := by
  refine Measurable.of_eval fun i ↦ ?_
  simp_rw [payment_eq]
  exact c.measurable_charge i

end Measurability

/-- Full admissibility in the original DSIC benchmark, including measurability. -/
theorem admissible {c : Rules n} (hF : c.Supports F) : (c.auction m).IsAdmissible F := by
  refine ⟨(c.measurable_allocation m).comp measurable_subtype_coe,
    (c.measurable_payment m).comp measurable_subtype_coe,
    fun v hv ↦ ⟨fun i ↦ mechanism hF i _, fun j ↦ ?_, fun i ↦ ?_⟩⟩
  · simpa only [allocation_eq] using
      feasible (c := c) (v := v) (fun a k ↦ hF k (hv a k)) j
  · simpa only [payment_eq] using c.charge_nonneg v i

section Unsold

variable {c}

/-- No bidder wins j at any stage. -/
def Unsold (c : Rules n) (v : Profile n m) (j : Fin m) : Prop := ∀ i, j ∉ c.win v i

def First (c : Rules n) (v : Profile n m) (j : Fin m) (i : Fin n) : Prop :=
  i ∉ c.front ∧ c.singlePrice ≤ v i j ∧ ∀ r, r ∉ c.front → r < i → v r j < c.singlePrice

def Triple (c : Rules n) (v : Profile n m) (j : Fin m) (a : Fin n) : Prop :=
  c.B - c.L ≤ v a j ∧
    ∃ k l, k ≠ j ∧ l ≠ j ∧ k ≠ l ∧ c.B - c.L ≤ v a k ∧ c.B - c.L ≤ v a l

theorem Unsold.regular (hu : c.Unsold v j) (a : Fin n) : j ∉ c.regular v a :=
  fun h ↦ hu a (mem_union_left _ h)

theorem Unsold.no_cap (hu : c.Unsold v j) (a : Fin n) : v a j ≠ c.cap := by
  intro ha
  let caps := univ.filter fun i ↦ v i j = c.cap
  have h : caps.Nonempty := ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  refine hu (caps.min' h) (mem_union_right _ (mem_atCap.mpr
    ⟨(mem_filter.mp (caps.min'_mem h)).2, fun r hr he ↦ ?_, hu.regular⟩))
  exact hr.not_ge (caps.min'_le r (mem_filter.mpr ⟨mem_univ _, he⟩))

theorem first_exists (h : ∃ i, i ∉ c.front ∧ c.singlePrice ≤ v i j) :
    ∃ i, c.First v j i := by
  let a := univ.filter fun i ↦ i ∉ c.front ∧ c.singlePrice ≤ v i j
  have ha : a.Nonempty :=
    h.elim fun i hi ↦ ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hm := (mem_filter.mp (a.min'_mem ha)).2
  exact ⟨_, hm.1, hm.2, fun r hr hl ↦ lt_of_not_ge fun he ↦
    hl.not_ge (a.min'_le r (mem_filter.mpr ⟨mem_univ _, hr, he⟩))⟩

theorem Unsold.blocked (hu : c.Unsold v j) (hi : c.First v j i) :
    ∃ a s, c.Live v (some i) a s ∧ j ∈ s := by
  by_contra hn
  exact hu.regular i (mem_union_right _ (mem_singles.mpr
    ⟨⟨hi.1, fun r _ ↦ hu.no_cap r, hi.2.2,
       fun a s hs hj ↦ hn ⟨a, s, hs, hj⟩⟩, hi.2.1⟩))

theorem live_restore {a : Fin n} (hs : c.Live v (some i) a s) (hc : ∀ k ∈ s, v i k ≠ c.cap) :
    c.Live v none a s := by
  refine ⟨⟨hs.1.1, hs.1.2.1, fun k hk r hr _ ↦ ?_, hs.1.2.2.2⟩, hs.2⟩
  by_cases h : i = r
  · exact h ▸ hc k hk
  · exact hs.1.2.2.1 k hk r hr (fun e ↦ h (Option.some.inj e))

theorem Unsold.triple (hv : c.Bounded v) (hu : c.Unsold v j) {a : Fin n}
    (hs : c.Live v none a s) (hj : j ∈ s) : c.Triple v j a := by
  have ht := (live_pick hs).1
  have hnot : j ∉ c.pair v a := fun h ↦ hu.regular a (mem_union_left _ h)
  obtain ⟨k, l, hkl, he⟩ := card_eq_two.mp ht.1.2.1
  have hk : k ∈ c.pair v a := he.symm ▸ mem_insert_self k {l}
  have hl : l ∈ c.pair v a := he.symm ▸ mem_insert_of_mem (mem_singleton_self l)
  exact ⟨(live_conflict hv hs hj).1, k, l, fun e ↦ hnot (e ▸ hk), fun e ↦ hnot (e ▸ hl),
    hkl, (live_conflict hv ht hk).1, (live_conflict hv ht hl).1⟩

/-- For the first qualifying reserve bidder, an unsold item forces one of just two
obstructions. The identity of this bidder depends only on the reserve bids in column j. -/
theorem unsold_obstruction (hv : c.Bounded v) (hu : c.Unsold v j) (hi : c.First v j i) :
    (∃ a ∈ c.front, c.Triple v j a) ∨
      ∃ a ∈ c.front, ∃ k, k ≠ j ∧ c.B - c.L ≤ v a j ∧ c.B - c.L ≤ v a k ∧ v i k = c.cap := by
  obtain ⟨a, s, hs, hj⟩ := hu.blocked hi
  by_cases hc : ∃ k ∈ s, v i k = c.cap
  · obtain ⟨k, hk, hcap⟩ := hc
    exact Or.inr ⟨a, hs.1.1, k, fun e ↦ hu.no_cap i (e ▸ hcap), (live_conflict hv hs hj).1,
      (live_conflict hv hs hk).1, hcap⟩
  · exact Or.inl ⟨a, hs.1.1,
      hu.triple hv (live_restore hs (fun k hk he ↦ hc ⟨k, hk, he⟩)) hj⟩

theorem first_unique (hi : c.First v j i) (hr : c.First v j r) : i = r :=
  le_antisymm (le_of_not_gt fun h ↦ (hi.2.2 r hr.1 h).not_ge hr.2.1)
    (le_of_not_gt fun h ↦ (hr.2.2 i hi.1 h).not_ge hi.2.1)

theorem first_column (he : ∀ a, a ∉ c.front → v a j = w a j) (hi : c.First v j i) :
    c.First w j i :=
  ⟨hi.1, he i hi.1 ▸ hi.2.1, fun a ha h ↦ he a ha ▸ hi.2.2 a ha h⟩

end Unsold

section Pairs

variable {c} {k : Fin m}

/-- The three exclusions in the pair-sale estimate leave only one affordable pair. -/
theorem isolated_sale (hv : c.Bounded v) (hs : c.Live v none i s)
    (ho : ∀ j, j ∉ s → v i j < c.B - c.L) : c.pair v i = s := by
  have ht := (live_pick hs).1
  exact eq_of_subset_of_card_le
    (fun j hj ↦ by_contra fun h ↦ (ho j h).not_ge (live_conflict hv ht hj).1)
    (le_of_eq (hs.1.2.1.trans ht.1.2.1.symm))

theorem good_pair_sold (hv : c.Bounded v) (hi : i ∈ c.front) (hjk : j ≠ k)
    (hj : c.singlePrice ≤ v i j) (hk : c.singlePrice ≤ v i k)
    (hhigh : c.B + 2 * c.d ≤ v i j ∨ c.B + 2 * c.d ≤ v i k)
    (hother : ∀ t, t ∉ ({j, k} : Items m) → v i t < c.B - c.L)
    (hcap : ∀ t ∈ ({j, k} : Items m), ∀ r, r ≠ i → v r t ≠ c.cap)
    (hrival : ∀ t ∈ ({j, k} : Items m), ∀ r ∈ c.front, r ≠ i → ¬c.Conflict v r t) :
    c.pair v i = {j, k} := by
  refine isolated_sale hv ⟨⟨hi, card_pair hjk, fun t ht r hr _ ↦ hcap t ht r hr, hrival⟩, ?_⟩ hother
  simp only [val, sum_pair hjk, pairPrice]
  rcases hhigh with he | he
  · linarith only [he, show c.B + c.d ≤ v i k from hk]
  · linarith only [he, show c.B + c.d ≤ v i j from hj]

theorem sold_pair_marked (hv : c.Bounded v) (he : c.pair v i = {j, k}) :
    c.B - c.L ≤ v i j ∧ c.B - c.L ≤ v i k :=
  have h : c.Live v none i {j, k} := he ▸ pair_spec
    (show j ∈ c.pair v i by simp [he])
  ⟨(live_conflict hv h (mem_insert_self _ _)).1,
    (live_conflict hv h (mem_insert_of_mem (mem_singleton_self k))).1⟩

end Pairs

section Accounting

/-- Revenue reference for item j on profile v. -/
def refPay (v : Profile n m) (j : Fin m) : ℝ :=
  if ∃ a, v a j = c.cap then c.cap else c.B

def capLoss (v : Profile n m) (i : Fin n) (j : Fin m) : ℝ :=
  if v i j = c.cap then c.L else 0

def pairGain (v : Profile n m) (i : Fin n) : ℝ :=
  (if c.pair v i = ∅ then 0 else 3 * c.d) - ∑ j ∈ c.pair v i, c.capLoss v i j

def singleGain (v : Profile n m) (i : Fin n) : ℝ :=
  ∑ j ∈ c.singles v i, (c.d - c.capLoss v i j)

variable {c}

theorem regular_no_other_cap (hj : j ∈ c.regular v i) (hr : r ≠ i) : v r j ≠ c.cap :=
  (mem_union.mp hj).elim (fun h ↦ (pair_spec h).1.2.2.1 j h r hr (by simp))
    (fun h ↦ (mem_singles.mp h).1.2.1 r hr)

theorem ref_regular (hj : j ∈ c.regular v i) :
    c.refPay v j = c.B + c.capLoss v i j := by
  have he : (∃ a, v a j = c.cap) ↔ v i j = c.cap :=
    ⟨fun ⟨a, ha⟩ ↦ by_contra fun h ↦ regular_no_other_cap hj
      (fun e ↦ h (e ▸ ha)) ha, fun h ↦ ⟨i, h⟩⟩
  by_cases h : v i j = c.cap
  · rw [refPay, ite_eq_left (he.mpr h), capLoss, ite_eq_left h, cap]
  · simp [refPay, he, capLoss, h]

theorem ref_cap (hj : j ∈ c.atCap v i) : c.refPay v j = c.cap :=
  ite_eq_left ⟨i, (mem_atCap.mp hj).1⟩

theorem ref_unsold (hu : c.Unsold v j) : c.refPay v j = c.B :=
  ite_eq_right fun ⟨r, hr⟩ ↦ hu.no_cap r hr

variable (c)

theorem pair_account (v : Profile n m) (i : Fin n) :
    c.fee (c.pair v i) = (∑ j ∈ c.pair v i, c.refPay v j) + c.pairGain v i := by
  have hs : (∑ j ∈ c.pair v i, c.refPay v j) =
      ∑ j ∈ c.pair v i, (c.B + c.capLoss v i j) :=
    sum_congr rfl fun _ hj ↦ ref_regular (mem_union_left _ hj)
  by_cases h : c.pair v i = ∅
  · simp [fee, pairGain, h]
  · rw [hs, sum_add_distrib, sum_const, (pair_live h).1.2.1, pairGain, fee,
      ite_eq_right h, ite_eq_right h, pairPrice]
    rw [two_smul, two_mul, add_assoc (c.B + c.B), add_sub_cancel]

theorem singles_account (v : Profile n m) (i : Fin n) :
    (∑ _j ∈ c.singles v i, c.singlePrice) =
      (∑ j ∈ c.singles v i, c.refPay v j) + c.singleGain v i := by
  rw [singleGain, ← sum_add_distrib]
  exact sum_congr rfl fun j hj ↦ by
    rw [ref_regular (mem_union_right _ hj), singlePrice, add_assoc, add_sub_cancel]

theorem bidder_account (v : Profile n m) (i : Fin n) :
    c.charge v i = (∑ j ∈ c.win v i, c.refPay v j) + (c.pairGain v i + c.singleGain v i) := by
  have h : (∑ _j ∈ c.atCap v i, c.cap) = ∑ j ∈ c.atCap v i, c.refPay v j :=
    sum_congr rfl fun _ hj ↦ (ref_cap hj).symm
  rw [charge, pair_account, singles_account, h, win, sum_union (cap_disjoint c v i),
    regular, sum_union (pair_disjoint c v i)]
  ac_rfl

def missing (v : Profile n m) (j : Fin m) : ℝ := if c.Unsold v j then c.B else 0

theorem allocation_account {c : Rules n} (hv : c.Bounded v) (j : Fin m) :
    (∑ i, if j ∈ c.win v i then c.refPay v j else 0) = c.refPay v j - c.missing v j := by
  by_cases hs : ∃ i, j ∈ c.win v i
  · obtain ⟨i, hi⟩ := hs
    have h : ¬c.Unsold v j := fun hu ↦ hu i hi
    rw [sum_eq_single_of_mem i (mem_univ i)
      (fun r _ hri ↦ ite_eq_right fun hr ↦ hri (unique hv hr hi))]
    simp [missing, h, hi]
  · have hu : c.Unsold v j := fun i hi ↦ hs ⟨i, hi⟩
    simp [missing, ref_unsold hu, hu, show ∀ i, j ∉ c.win v i from hu]

/-- Exact identity for the auction's actual payments, including unsold and cap items. -/
theorem revenue_identity {c : Rules n} (hv : c.Bounded v) :
    (∑ i, (c.auction m).payment v i) =
      (∑ j, c.refPay v j) + (∑ i, (c.pairGain v i + c.singleGain v i)) -
      ∑ j, c.missing v j := by
  simp_rw [payment_eq, bidder_account]
  have h : (∑ i, ∑ j ∈ c.win v i, c.refPay v j) =
      (∑ j, c.refPay v j) - ∑ j, c.missing v j := calc
    _ = ∑ i, ∑ j, if j ∈ c.win v i then c.refPay v j else 0 := by
      simp only [sum_ite_mem, univ_inter]
    _ = ∑ j, (c.refPay v j - c.missing v j) := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ ↦ allocation_account hv j
    _ = _ := sum_sub_distrib _ _
  rw [sum_add_distrib, h, sub_add_eq_add_sub]

end Accounting

end Rules
end PricePair

end
end

/-
A regular two-component distribution

Quantile construction and the exact probabilities of the thresholds used by the auction.
-/

section
open MeasureTheory Set Filter Arxiv.«2403.03937»
open scoped ENNReal Classical Topology

noncomputable section
namespace PricePair

variable {n m : ℕ}

namespace Rules
variable (c : Rules n)

/-- Conditions on the prices used for the common marginal. -/
structure Prices : Prop where
  base_pos : 0 < c.B
  low : 1 < c.d
  high : 2 * c.d < c.L
  bottom : c.B / c.d + 1 < c.B - c.L

/-- The pointwise minimum form makes the revenue curve the minimum of three affine maps. -/
def value (q : ℝ) : ℝ :=
  min c.cap (min (c.B + 1 / q) ((c.B / c.d + 1) / q))

abbrev U : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

instance uniform_probability : IsProbabilityMeasure U := by
  constructor
  simp [U, Real.volume_Ioo]

theorem measurable_value : Measurable c.value := by
  unfold value
  fun_prop

def marginal : ProbabilityMeasure ℝ :=
  ⟨U.map c.value, (Measure.isProbabilityMeasure_map_iff c.measurable_value.aemeasurable).mpr inferInstance⟩

def tailProb (t : ℝ) := (c.marginal : Measure ℝ).real (Ici t)

theorem value_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ c.value q :=
  le_min (add_nonneg c.base c.tail.le) <| le_min
    (add_nonneg c.base (div_nonneg zero_le_one hq))
    (div_nonneg (add_nonneg (div_nonneg c.base c.spread.le) zero_le_one) hq)

theorem value_le (q : ℝ) : c.value q ≤ c.cap := min_le_left _ _

theorem marginal_bound : ∀ᵐ x ∂(c.marginal : Measure ℝ), x ∈ Icc 0 c.cap := by
  change ∀ᵐ x ∂U.map c.value, x ∈ Icc 0 c.cap
  exact (ae_map_iff c.measurable_value.aemeasurable measurableSet_Icc).mpr
    ((ae_restrict_mem measurableSet_Ioo).mono fun q h ↦ ⟨c.value_nonneg h.1.le, c.value_le q⟩)

theorem support_bound : (c.marginal : Measure ℝ).support ⊆ Iic c.cap :=
  Measure.support_subset_of_isClosed isClosed_Iic (c.marginal_bound.mono fun _ h ↦ h.2)

theorem tail_as_volume (t : ℝ) :
    c.tailProb t = volume.real (c.value ⁻¹' (Ici t) ∩ Ioo (0 : ℝ) 1) := by
  change (U.map c.value).real (Ici t) = _
  rw [measureReal_def, Measure.map_apply c.measurable_value measurableSet_Ici, U,
    Measure.restrict_apply (c.measurable_value measurableSet_Ici), measureReal_def]

theorem antitone_value : AntitoneOn c.value (Ioi 0) := by
  intro x hx y hy h
  exact min_le_min le_rfl (min_le_min (add_le_add_right
    (one_div_le_one_div_of_le hx h) _) (div_le_div_of_nonneg_left
      (add_nonneg (div_nonneg c.base c.spread.le) zero_le_one) hx h))

variable {c} {q t : ℝ}

theorem tail_lower (hq : q ∈ Ioo (0 : ℝ) 1) (ht : t ≤ c.value q) : q ≤ c.tailProb t := by
  rw [tail_as_volume]
  have sub : Ioo 0 q ⊆ c.value ⁻¹' Ici t ∩ Ioo 0 1 :=
    fun _ hr ↦ ⟨ht.trans (c.antitone_value hr.1 hq.1 hr.2.le), hr.1, hr.2.trans hq.2⟩
  simpa only [Real.volume_real_Ioo, sub_zero, max_eq_left hq.1.le] using
    measureReal_mono (μ := volume) sub
      (measure_ne_top_of_subset inter_subset_right (by simp [Real.volume_Ioo]))

theorem tail_upper (hq : 0 ≤ q) (ht : ∀ x : ℝ, 0 < x → t ≤ c.value x → x ≤ q) :
    c.tailProb t ≤ q := by
  rw [tail_as_volume]
  have sub : c.value ⁻¹' Ici t ∩ Ioo (0 : ℝ) 1 ⊆ Ioc 0 q :=
    fun x h ↦ ⟨h.2.1, ht x h.2.1 h.1⟩
  simpa only [Real.volume_real_Ioc, sub_zero, max_eq_left hq] using
    measureReal_mono (μ := volume) sub (by simp [Real.volume_Ioc])

theorem excess_le (h : c.B < t) : c.tailProb t ≤ 1 / (t - c.B) := by
  refine tail_upper (div_nonneg zero_le_one (sub_nonneg.mpr h.le)) fun x hx ht ↦ ?_
  have hd := (le_min_iff.mp (le_min_iff.mp ht).2).1
  exact (le_div_iff₀' (sub_pos.mpr h)).mpr
    ((le_div_iff₀ hx).mp (sub_le_iff_le_add'.mpr hd))

theorem total_le (c : Rules n) (h : 0 < t) :
    c.tailProb t ≤ (c.B / c.d + 1) / t := by
  refine tail_upper (div_nonneg (add_nonneg (div_nonneg c.base c.spread.le) zero_le_one) h.le)
    fun x hx ht ↦ ?_
  exact (le_div_iff₀' h).mpr ((le_div_iff₀ hx).mp (le_min_iff.mp (le_min_iff.mp ht).2).2)

theorem price_le (hq : 0 < q) (ht : q ≤ c.tailProb t) : t ≤ c.value q := by
  refine le_min ?_ (le_min ?_ ?_)
  · by_contra! h
    exact hq.not_ge (ht.trans (tail_upper le_rfl fun x _ hx ↦ (h.not_ge
      (hx.trans (c.value_le x))).elim))
  · rcases le_or_gt t c.B with h | h
    · exact h.trans (le_add_of_nonneg_right (one_div_pos.mpr hq).le)
    · exact sub_le_iff_le_add'.mp ((le_div_iff₀ hq).mpr
        ((le_div_iff₀' (sub_pos.mpr h)).mp (ht.trans (excess_le h))))
  · rcases le_or_gt t 0 with h | h
    · exact h.trans (div_nonneg (add_nonneg (div_nonneg c.base c.spread.le) zero_le_one) hq.le)
    · exact (le_div_iff₀ hq).mpr ((le_div_iff₀' h).mp (ht.trans (c.total_le h)))

theorem quantile (c : Rules n) (hq : q ∈ Ioo (0 : ℝ) 1) :
    upperTailQuantile c.marginal q = c.value q := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨c.value_nonneg hq.1.le, (ENNReal.ofReal_le_iff_le_toReal
    (measure_ne_top _ _)).mpr (tail_lower hq le_rfl)⟩,
    fun t ht ↦ price_le hq.1 ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp ht.2)⟩

theorem curve (c : Rules n) (hq : q ∈ Ioo (0 : ℝ) 1) :
    q * upperTailQuantile c.marginal q =
      min (c.cap * q) (min (c.B * q + 1) (c.B / c.d + 1)) := by
  rw [quantile c hq, value, mul_min_of_nonneg _ _ hq.1.le, mul_min_of_nonneg _ _ hq.1.le,
    mul_add, mul_div_cancel₀ _ hq.1.ne', mul_div_cancel₀ _ hq.1.ne', mul_comm q, mul_comm q]

theorem regular_marginal (c : Rules n) : IsNonnegativeRegular c.marginal := by
  have hs : Convex ℝ (Ioo (0 : ℝ) 1) := convex_Ioo _ _
  have h := concaveOn_id hs
  refine ⟨?_, ((h.smul (show 0 ≤ c.cap from add_nonneg c.base c.tail.le)).inf
    (((h.smul c.base).add (concaveOn_const (1 : ℝ) hs)).inf
      (concaveOn_const (c.B / c.d + 1) hs))).congr fun q hq ↦ (c.curve hq).symm⟩
  exact (measure_congr (show Ici (0 : ℝ) =ᵐ[(c.marginal : Measure ℝ)] univ from
    c.marginal_bound.mono fun _ hx ↦ ⟨fun _ ↦ trivial, fun _ ↦ hx.1⟩)).trans
      (measure_univ (μ := (c.marginal : Measure ℝ)))

/-- Prices between the two thresholds have the shifted equal-revenue tail. -/
theorem tail_shift (hp : c.Prices) {r : ℝ} (hl : c.d ≤ r) (hu : r ≤ c.L) :
    c.tailProb (c.B + r) = 1 / r := by
  have hr := lt_of_lt_of_le c.spread hl
  have hr' := lt_of_lt_of_le hp.low hl
  have hq : 1 / r ∈ Ioo (0 : ℝ) 1 := ⟨one_div_pos.mpr hr, (div_lt_iff₀ hr).mpr (by simpa using hr')⟩
  refine le_antisymm ?_ (tail_lower hq ?_)
  · simpa using excess_le (show c.B < c.B + r from lt_add_of_pos_right c.B hr)
  · refine le_min (add_le_add_right hu _) (le_min ?_ ?_)
    · simp
    · rw [le_div_iff₀ hq.1, mul_one_div, add_div, div_self hr.ne']
      exact add_le_add_left (div_le_div_of_nonneg_left c.base c.spread hl) _

theorem Prices.le_tail (hp : c.Prices) : c.d ≤ c.L := by
  linarith only [hp.high, c.spread]

theorem tail_single (hp : c.Prices) : c.tailProb c.singlePrice = 1 / c.d :=
  tail_shift hp le_rfl hp.le_tail

theorem tail_high (hp : c.Prices) : c.tailProb (c.B + 2 * c.d) = (1 / c.d) / 2 := by
  rw [tail_shift hp (by linarith only [c.spread] : c.d ≤ 2 * c.d) hp.high.le,
    mul_comm (2 : ℝ), div_mul_eq_div_div]

theorem tail_cap (hp : c.Prices) : c.tailProb c.cap = 1 / c.L :=
  tail_shift hp hp.le_tail le_rfl

theorem prob_cap (hp : c.Prices) : (c.marginal : Measure ℝ).real {c.cap} = 1 / c.L := by
  have he : {c.cap} =ᵐ[(c.marginal : Measure ℝ)] Ici c.cap :=
    c.marginal_bound.mono fun _ h ↦
      ⟨fun e ↦ (mem_singleton_iff.mp e).ge, fun hx ↦ le_antisymm h.2 hx⟩
  exact (measureReal_congr he).trans (tail_cap hp)

theorem tail_mark (hp : c.Prices) :
    c.tailProb (c.B - c.L) = (c.B / c.d + 1) / (c.B - c.L) := by
  have hleft := add_pos (div_pos hp.base_pos c.spread) zero_lt_one
  have ht := hleft.trans hp.bottom
  have hq := div_pos hleft ht
  have hr : (c.B / c.d + 1) / (c.B - c.L) < 1 :=
    (div_lt_iff₀ ht).mpr (by simpa using hp.bottom)
  refine le_antisymm (c.total_le ht) (tail_lower ⟨hq, hr⟩ ?_)
  have h := sub_le_self c.B c.tail.le
  exact le_min (h.trans (le_add_of_nonneg_right c.tail.le)) (le_min
    (h.trans (le_add_of_nonneg_right (one_div_pos.mpr hq).le))
    ((le_div_iff₀ hq).mpr (mul_div_cancel₀ _ ht.ne').le))

/-- The law of one bidder's report on m items. -/
abbrev row (c : Rules n) (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ ↦ (c.marginal : Measure ℝ)

/-- The law on N bidders and m items, allowing N to include additional bidders. -/
abbrev law (c : Rules n) (N m : ℕ) : Measure (Profile N m) :=
  Measure.pi fun _ ↦ c.row m

abbrev prior (c : Rules n) (m : ℕ) := fun _ : Fin m ↦ c.marginal

theorem prior_eq (c : Rules n) (N m : ℕ) : profilePrior N (c.prior m) = c.law N m := rfl

theorem supports_prior (c : Rules n) (m : ℕ) : c.Supports (c.prior m) :=
  fun _ ↦ c.support_bound

theorem admissible_prior (c : Rules n) (m : ℕ) :
    (c.auction m).IsAdmissible (c.prior m) :=
  admissible (c.supports_prior m)

theorem eval_law (c : Rules n) {N : ℕ} (i : Fin N) (j : Fin m) :
    MeasurePreserving (fun v : Profile N m ↦ v i j) (c.law N m) (c.marginal : Measure ℝ) :=
  (measurePreserving_eval (fun _ ↦ (c.marginal : Measure ℝ)) j).comp
    (measurePreserving_eval (fun _ ↦ c.row m) i)

theorem ae_report (c : Rules n) (N m : ℕ) :
    ∀ᵐ v ∂c.law N m, v ∈ reportProfiles N (c.prior m) :=
  ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ (c.eval_law i j).quasiMeasurePreserving.ae
    (show ∀ᵐ t ∂(c.marginal : Measure ℝ), t ∈ (c.marginal : Measure ℝ).support from
      Measure.support_mem_ae)

theorem ae_bounded (c : Rules n) (m : ℕ) :
    ∀ᵐ v ∂c.law n m, c.Bounded v :=
  (c.ae_report n m).mono fun _ hv _ j ↦ c.support_bound (hv _ j)

end Rules
end PricePair

end
end

/-
Expectation of finite-valued statistics in product markets
-/

section
open MeasureTheory Finset Filter Arxiv.«2403.03937»
open scoped ENNReal Classical Topology

noncomputable section
namespace PricePair

variable {n m : ℕ}

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β} [IsProbabilityMeasure ν]

abbrev RV (α : Type*) [MeasurableSpace α] := SimpleFunc α ℝ

def E (μ : Measure α) (f : RV α) : ℝ := ∫ x, f x ∂μ

theorem E_mono {f g : RV α} (h : ∀ᵐ x ∂μ, f x ≤ g x) : E μ f ≤ E μ g :=
  integral_mono_ae f.integrable_of_isFiniteMeasure g.integrable_of_isFiniteMeasure h

variable (μ)

@[simp] theorem E_const (r : ℝ) : E μ (SimpleFunc.const α r) = r := by
  simp [E]

@[simp] theorem E_one : E μ 1 = 1 := by simp [E]
omit [IsProbabilityMeasure μ] in
@[simp] theorem E_zero : E μ 0 = 0 := by simp [E]

@[simp] theorem E_add (f g : RV α) : E μ (f + g) = E μ f + E μ g :=
  integral_add f.integrable_of_isFiniteMeasure g.integrable_of_isFiniteMeasure

@[simp] theorem E_sub (f g : RV α) : E μ (f - g) = E μ f - E μ g :=
  integral_sub f.integrable_of_isFiniteMeasure g.integrable_of_isFiniteMeasure

omit [IsProbabilityMeasure μ] in
@[simp] theorem E_smul (r : ℝ) (f : RV α) : E μ (r • f) = r * E μ f :=
  integral_const_mul r f

variable {ι : Type*}

@[simp] theorem E_sum (s : Finset ι) (f : ι → RV α) :
    E μ (∑ i ∈ s, f i) = ∑ i ∈ s, E μ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

@[simp] theorem rv_sum_apply (s : Finset ι) (f : ι → RV α) (x : α) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

def flag (p : α → Prop) (hp : Measurable p) : RV α :=
  SimpleFunc.piecewise _ (measurableSet_setOfPred.mpr hp) 1 0

@[simp] theorem flag_apply (p : α → Prop) (hp : Measurable p) (x : α) :
    flag p hp x = if p x then 1 else 0 := by
  simp [flag, SimpleFunc.piecewise_apply]

omit [IsProbabilityMeasure μ] in
@[simp] theorem E_flag (p : α → Prop) (hp : Measurable p) :
    E μ (flag p hp) = μ.real {x | p x} := by
  rw [← integral_indicator_one (measurableSet_setOfPred.mpr hp), E]
  simp only [flag_apply, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem comp_mean {μ : Measure α} {ν : Measure β} {f : α → β} (h : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Measurable g) : (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hg.aestronglyMeasurable]

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem measurable_replace (i : ι) :
    Measurable fun a : (ι → α) × α ↦ Function.update a.1 i a.2 := by
  refine Measurable.of_eval fun j ↦ ?_
  by_cases h : j = i
  · simpa only [h, Function.update_self] using
      (show Measurable fun a : (ι → α) × α ↦ a.2 from measurable_snd)
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply j).comp measurable_fst

/-- Independently resampling a single coordinate preserves a product distribution. -/
theorem resample (i : ι) :
    MeasurePreserving (fun a : (ι → α) × α ↦ Function.update a.1 i a.2)
      ((Measure.pi (fun _ ↦ μ)).prod μ) (Measure.pi (fun _ ↦ μ)) := by
  refine ⟨measurable_replace i, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_replace i) (MeasurableSet.univ_pi hs)]
  have hset : (fun a : (ι → α) × α ↦ Function.update a.1 i a.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (Function.update s i Set.univ) ×ˢ s i := by
    ext a
    refine ⟨fun h ↦ ⟨fun j _ ↦ ?_, ?_⟩, fun h j _ ↦ ?_⟩
    · by_cases hj : j = i
      · simp [hj]
      · simpa only [Function.update_of_ne hj] using h j (Set.mem_univ j)
    · simpa only [Function.update_self] using h i (Set.mem_univ i)
    · by_cases hj : j = i
      · simpa only [hj, Function.update_self] using h.2
      · simpa only [Function.update_of_ne hj] using h.1 j (Set.mem_univ j)
  rw [hset, Measure.prod_prod, Measure.pi_pi, ← mul_prod_erase _ _ (mem_univ i),
    Function.update_self, measure_univ, one_mul, mul_comm]
  refine (congrArg (μ (s i) * ·) (prod_congr rfl fun j hj ↦ ?_)).trans
    (mul_prod_erase univ (fun x ↦ μ (s x)) (mem_univ i))
  rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem integrate_resample (i : ι) {f : (ι → α) → ℝ}
    (hf : Integrable f (Measure.pi fun _ ↦ μ)) (hm : Measurable f) :
    (∫ x, f x ∂Measure.pi (fun _ ↦ μ)) =
      ∫ x, ∫ y, f (Function.update x i y) ∂μ ∂Measure.pi (fun _ ↦ μ) := by
  rw [← comp_mean (resample μ i) hm]
  exact integral_prod _ (((resample μ i).integrable_comp hm.aestronglyMeasurable).mpr hf)

theorem E_resample (i : ι) (f : RV (ι → α)) :
    E (Measure.pi fun _ ↦ μ) f =
      ∫ x, ∫ y, f (Function.update x i y) ∂μ ∂Measure.pi (fun _ ↦ μ) :=
  integrate_resample μ i f.integrable_of_isFiniteMeasure f.measurable

/-- Independence of coordinate i and any statistic that ignores it. -/
theorem E_split (i : ι) (g : RV α) (f : RV (ι → α))
    (h : ∀ x y, f (Function.update x i y) = f x) :
    E (Measure.pi fun _ ↦ μ) ((g.comp (fun x ↦ x i) (measurable_pi_apply i)) * f) =
      E μ g * E (Measure.pi fun _ ↦ μ) f := by
  rw [E_resample μ i]
  simp only [mul_apply, SimpleFunc.coe_comp, Function.comp_apply,
    Function.update_self, h, integral_mul_const, integral_const_mul, E]

omit [Fintype ι] [DecidableEq ι] in
def atCoord (i : ι) (f : RV α) : RV (ι → α) := f.comp (fun x ↦ x i) (measurable_pi_apply i)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem coord_apply (i : ι) (f : RV α) (x : ι → α) : atCoord i f x = f (x i) := rfl

omit [DecidableEq ι] in
@[simp] theorem E_coord (i : ι) (f : RV α) :
    E (Measure.pi fun _ ↦ μ) (atCoord i f) = E μ f :=
  integral_comp_eval (μ := fun _ ↦ μ) (i := i) f.measurable.aestronglyMeasurable

theorem E_two {i j : ι} (h : i ≠ j) (f g : RV α) :
    E (Measure.pi fun _ ↦ μ) (atCoord i f * atCoord j g) = E μ f * E μ g :=
  (E_split μ i f (atCoord j g) (fun x y ↦ by simp [h.symm])).trans (by rw [E_coord])

theorem E_three {i j k : ι} (h : i ≠ j) (h' : i ≠ k) (h'' : j ≠ k) (f g w : RV α) :
    E (Measure.pi fun _ ↦ μ) (atCoord i f * (atCoord j g * atCoord k w)) =
      E μ f * (E μ g * E μ w) :=
  (E_split μ i f (atCoord j g * atCoord k w)
    (fun x y ↦ by simp [h.symm, h'.symm])).trans (by rw [E_two μ h''])

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem rv_prod_apply (s : Finset ι) (f : ι → RV α) (x : α) :
    (∏ i ∈ s, f i) x = ∏ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

theorem E_product (s : Finset ι) (f : RV α) :
    E (Measure.pi fun _ ↦ μ) (∏ i ∈ s, atCoord i f) = E μ f ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ', ← ih]
    exact E_split μ i f _ (fun x y ↦ by
      simp only [rv_prod_apply, coord_apply]
      exact prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)])

def hit (t : ℝ) : RV ℝ :=
  flag (fun x ↦ t ≤ x) (measurable_const.le' measurable_id)

def exactly (t : ℝ) : RV ℝ :=
  flag (fun x ↦ x = t) (measurable_id.eq_const t)

@[simp] theorem hit_apply (t x : ℝ) : hit t x = if t ≤ x then 1 else 0 :=
  flag_apply _ _ _

@[simp] theorem exactly_apply (t x : ℝ) : exactly t x = if x = t then 1 else 0 :=
  flag_apply _ _ _

theorem E_hit (p : Measure ℝ) (t : ℝ) : E p (hit t) = p.real (Set.Ici t) :=
  E_flag _ _ _

theorem E_exactly (p : Measure ℝ) (t : ℝ) : E p (exactly t) = p.real {t} :=
  E_flag _ _ _

end PricePair

end
end

/-
Reference payments and break-even individual offers
-/

section
open MeasureTheory Finset Filter Arxiv.«2403.03937»
open scoped ENNReal Classical Topology

noncomputable section
namespace PricePair

variable {n m : ℕ}

namespace Rules

variable (c : Rules n)

abbrev s := 1 / c.d
abbrev u := c.tailProb (c.B - c.L)

abbrev Row (m : ℕ) := Fin m → ℝ

def capBid (j : Fin m) : RV (Row m) := atCoord j (exactly c.cap)
def passes (j : Fin m) : RV (Row m) := atCoord j (hit c.singlePrice)
def highBid (j : Fin m) : RV (Row m) := atCoord j (hit (c.B + 2 * c.d))
def marked (j : Fin m) : RV (Row m) := atCoord j (hit (c.B - c.L))

variable {c} {i : Fin n} {j k : Fin m}

theorem mean_cap (hp : c.Prices) (j : Fin m) : E (c.row m) (c.capBid j) = 1 / c.L := by
  rw [capBid, row, E_coord, E_exactly, prob_cap hp]

theorem mean_pass (hp : c.Prices) (j : Fin m) : E (c.row m) (c.passes j) = c.s := by
  rw [passes, row, E_coord, E_hit]
  exact tail_single hp

theorem mean_high (hp : c.Prices) (j : Fin m) : E (c.row m) (c.highBid j) = c.s / 2 := by
  rw [highBid, row, E_coord, E_hit]
  exact tail_high hp

theorem mean_mark (c : Rules n) (j : Fin m) : E (c.row m) (c.marked j) = c.u := by
  rw [marked, row, E_coord, E_hit]
  rfl

theorem s_pos (c : Rules n) : 0 < c.s := one_div_pos.mpr c.spread

theorem u_nonneg (c : Rules n) : 0 ≤ c.u := measureReal_nonneg

variable (c)

def refRV (N : ℕ) (j : Fin m) : RV (Profile N m) :=
  SimpleFunc.const _ c.B + c.L •
    (1 - ∏ i : Fin N, atCoord i (1 - c.capBid j))

def W (N : ℕ) : ℝ := c.B + c.L * (1 - (1 - 1 / c.L) ^ N)

theorem refRV_eq (v : Profile n m) (j : Fin m) :
    c.refRV n j v = c.refPay v j := by
  by_cases h : ∃ i, v i j = c.cap
  · obtain ⟨i, hi⟩ := h
    have hz : (∏ r, (1 - c.capBid j (v r))) = 0 :=
      prod_eq_zero (mem_univ i) (by simp [capBid, hi])
    rw [refPay, ite_eq_left ⟨i, hi⟩]
    simpa [refRV, hz] using (show c.B + c.L = c.cap from rfl)
  · have hn : ∀ i, v i j ≠ c.cap := fun i he ↦ h ⟨i, he⟩
    simp [refRV, refPay, capBid, hn]

theorem mean_ref {c : Rules n} (hp : c.Prices) (N : ℕ) (j : Fin m) :
    E (c.law N m) (c.refRV N j) = c.W N := by
  rw [refRV, law, E_add, E_const, E_smul, E_sub, E_one, E_product, E_sub, E_one,
    mean_cap hp, card_univ, Fintype.card_fin]
  rfl

def offerRV (i : Fin n) (j : Fin m) : RV (Profile n m) :=
  flag (fun v ↦ c.Offered v i j) (c.measurable_offered i j)

def singleNet (j : Fin m) : RV (Row m) := c.d • c.passes j - c.L • c.capBid j

def singlesRV (i : Fin n) (m : ℕ) : RV (Profile n m) :=
  ∑ j : Fin m, atCoord i (c.singleNet j) * c.offerRV i j

theorem own_independent (i : Fin n) (j : Fin m) (v : Profile n m) (x : Row m) :
    c.offerRV i j (Function.update v i x) = c.offerRV i j v := by
  have hr : Rivals i v (Function.update v i x) :=
    fun a h ↦ (Function.update_of_ne h x v).symm
  have he : c.Offered (Function.update v i x) i j ↔ c.Offered v i j :=
    ⟨offered_rivals hr.symm, offered_rivals hr⟩
  simp [offerRV, he]

theorem single_break_even {c : Rules n} (hp : c.Prices) (j : Fin m) :
    E (c.row m) (c.singleNet j) = 0 := by
  rw [singleNet, E_sub, E_smul, E_smul, mean_pass hp, mean_cap hp, s,
    mul_div_cancel₀ _ c.spread.ne', mul_div_cancel₀ _ c.tail.ne', sub_self]

theorem mean_singles {c : Rules n} (hp : c.Prices) (i : Fin n) (m : ℕ) :
    E (c.law n m) (c.singlesRV i m) = 0 := by
  rw [singlesRV, E_sum]
  exact sum_eq_zero fun j _ ↦ (E_split _ i (c.singleNet j) _ (c.own_independent i j)).trans
    (by rw [single_break_even hp, zero_mul])

theorem singlesRV_eq {c : Rules n} (hp : c.Prices) (v : Profile n m) (i : Fin n) :
    c.singlesRV i m v = c.singleGain v i := by
  simp only [singlesRV, rv_sum_apply, mul_apply, coord_apply, singleGain, singles,
    sum_filter, offerRV, flag_apply]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases h : c.Offered v i j
  · by_cases hc : v i j = c.cap
    · have hcap : c.singlePrice ≤ c.cap := add_le_add_right hp.le_tail _
      simp [singleNet, passes, capBid, h, hc, hcap, capLoss]
    · by_cases hb : c.singlePrice ≤ v i j
      · simp [singleNet, passes, capBid, h, hc, hb, capLoss]
      · simp [singleNet, passes, capBid, h, hc, hb]
  · simp [h]

theorem pass_nonneg (x : Row m) (j : Fin m) : 0 ≤ c.passes j x := by
  simp [passes, ite_nonneg]

theorem mark_nonneg (x : Row m) (j : Fin m) : 0 ≤ c.marked j x := by
  simp [marked, ite_nonneg]

theorem capBid_nonneg (x : Row m) (j : Fin m) : 0 ≤ c.capBid j x := by
  simp [capBid, ite_nonneg]

end Rules
end PricePair

end
end

/-
The expected gain from a specified pair
-/

section
open MeasureTheory Finset Filter Arxiv.«2403.03937»
open scoped ENNReal Classical Topology

noncomputable section
namespace PricePair

variable {n m : ℕ}

namespace Rules

variable (c : Rules n)

def Good (x : Row m) (j k : Fin m) : Prop :=
  (c.singlePrice ≤ x j ∧ c.singlePrice ≤ x k) ∧
    (c.B + 2 * c.d ≤ x j ∨ c.B + 2 * c.d ≤ x k)

def goodRV (j k : Fin m) : RV (Row m) :=
  c.highBid j * c.passes k + c.passes j * c.highBid k - c.highBid j * c.highBid k

def extra (j k : Fin m) : RV (Row m) :=
  ∑ l ∈ (univ.erase j).erase k, c.marked l

def danger (j : Fin m) : RV (Row m) :=
  c.capBid j + ∑ l ∈ univ.erase j, c.marked j * c.marked l

def rivalsRisk (i : Fin n) (j k : Fin m) : RV (Profile n m) :=
  ∑ r ∈ univ.erase i, atCoord r (c.danger j + c.danger k)

def sell (i : Fin n) (j k : Fin m) : RV (Profile n m) :=
  flag (fun v ↦ c.pair v i = {j, k}) ((c.measurable_pair i).eq_const _)

def penalty (j k : Fin m) : RV (Row m) :=
  c.capBid j * c.marked k + c.marked j * c.capBid k

variable {c} {v : Profile n m} {x : Row m} {i r : Fin n} {j k l : Fin m}

theorem goodRV_eq (c : Rules n) (x : Row m) (j k : Fin m) :
    c.goodRV j k x = if c.Good x j k then 1 else 0 := by
  simp only [goodRV, Good, highBid, passes, sub_apply, add_apply,
    mul_apply, coord_apply, hit_apply]
  have h : c.singlePrice ≤ c.B + 2 * c.d := by
    unfold singlePrice
    linarith only [c.spread]
  by_cases h1 : c.B + 2 * c.d ≤ x j
  · by_cases h2 : c.B + 2 * c.d ≤ x k
    · simp [h1, h2, h.trans h1, h.trans h2]
    · simp [h1, h2, h.trans h1]
  · by_cases h2 : c.B + 2 * c.d ≤ x k
    · simp [h1, h2, h.trans h2]
    · simp [h1, h2]

theorem good_nonneg (c : Rules n) (x : Row m) (j k : Fin m) : 0 ≤ c.goodRV j k x := by
  rw [goodRV_eq]
  exact ite_nonneg zero_le_one le_rfl

theorem mean_good (hp : c.Prices) (h : j ≠ k) :
    E (c.row m) (c.goodRV j k) = 3 / 4 * c.s ^ 2 := by
  rw [goodRV, E_sub, E_add, highBid, highBid, passes, passes, row,
    E_two _ h, E_two _ h, E_two _ h]
  simp only [E_hit]
  rw [← tailProb, ← tailProb, tail_high hp, tail_single hp, s]
  ring

theorem mean_penalty (hp : c.Prices) (h : j ≠ k) :
    c.L * E (c.row m) (c.penalty j k) = 2 * c.u := by
  rw [penalty, E_add, capBid, capBid, marked, marked, row, E_two _ h, E_two _ h,
    E_hit, E_exactly, prob_cap hp]
  change c.L * (1 / c.L * c.u + c.u * (1 / c.L)) = _
  rw [mul_comm c.u, mul_add, ← mul_assoc, mul_div_cancel₀ _ c.tail.ne', one_mul, two_mul]

theorem sum_bound {N : ℕ} {S : Finset (Fin N)} {f : Fin N → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ a ∈ S, f a ≤ r) : ∑ a ∈ S, f a ≤ (N : ℝ) * r :=
  calc
    _ ≤ S.card • r := sum_le_card_nsmul _ _ _ h
    _ = S.card * r := nsmul_eq_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show S.card ≤ N by simpa using S.card_le_univ)) hr

theorem mean_danger (hp : c.Prices) (j : Fin m) :
    E (c.row m) (c.danger j) ≤ 1 / c.L + m * c.u ^ 2 := by
  rw [danger, E_add, mean_cap hp, E_sum]
  refine add_le_add le_rfl (sum_bound (sq_nonneg _) fun k hk ↦ ?_)
  rw [marked, marked, row, E_two _ (mem_erase.mp hk).1.symm, E_hit, sq]
  exact le_rfl

theorem mean_risk (hp : c.Prices) (i : Fin n) (j k : Fin m) :
    E (c.law n m) (c.rivalsRisk i j k) ≤ 2 * n * (1 / c.L + m * c.u ^ 2) := by
  rw [rivalsRisk, E_sum, mul_comm (2 : ℝ), mul_assoc, two_mul]
  have hn := add_nonneg (one_div_pos.mpr c.tail).le (mul_nonneg
    (Nat.cast_nonneg m) (sq_nonneg c.u))
  refine sum_bound (add_nonneg hn hn) fun r _ ↦ ?_
  rw [law, E_coord, E_add]
  exact add_le_add (mean_danger hp j) (mean_danger hp k)

theorem mean_extra (hp : c.Prices) (h : j ≠ k) :
    E (c.row m) (c.extra j k * c.goodRV j k) ≤ m * c.u * (3 / 4 * c.s ^ 2) := by
  rw [extra, sum_mul, E_sum, mul_assoc]
  have hg := mul_nonneg (show 0 ≤ (3 : ℝ) / 4 by norm_num) (sq_nonneg c.s)
  refine sum_bound (mul_nonneg c.u_nonneg hg) fun l hl ↦ ?_
  have hk := (mem_erase.mp hl).1.symm
  have hj := (mem_erase.mp (mem_erase.mp hl).2).1.symm
  have he : ∀ x : Row m, ∀ y, c.goodRV j k (Function.update x l y) = c.goodRV j k x :=
    fun x y ↦ by simp [goodRV, highBid, passes, hj, hk]
  exact le_of_eq ((E_split _ l (hit _) _ he).trans
    (by
      rw [E_hit, mean_good hp h]
      rfl))

theorem mean_cross (hp : c.Prices) (i : Fin n) (h : j ≠ k) :
    E (c.law n m) (atCoord i (c.goodRV j k) * c.rivalsRisk i j k) ≤
      3 / 4 * c.s ^ 2 * (2 * n * (1 / c.L + m * c.u ^ 2)) := by
  have he : ∀ v : Profile n m, ∀ y,
      c.rivalsRisk i j k (Function.update v i y) = c.rivalsRisk i j k v := by
    intro v y
    simp only [rivalsRisk, rv_sum_apply, coord_apply]
    exact sum_congr rfl fun r hr ↦ by rw [Function.update_of_ne (mem_erase.mp hr).1]
  exact (E_split _ i (c.goodRV j k) _ he).le.trans
    (by
      rw [mean_good hp h]
      exact mul_le_mul_of_nonneg_left (mean_risk hp i j k) (by positivity))

theorem danger_nonneg (c : Rules n) (x : Row m) (j : Fin m) :
    0 ≤ c.danger j x := by
  simp only [danger, add_apply, rv_sum_apply, mul_apply]
  exact add_nonneg (c.capBid_nonneg x j)
    (sum_nonneg fun l _ ↦ mul_nonneg (c.mark_nonneg x j) (c.mark_nonneg x l))

theorem risk_nonneg (c : Rules n) (v : Profile n m) (i : Fin n) (j k : Fin m) :
    0 ≤ c.rivalsRisk i j k v := by
  simp only [rivalsRisk, rv_sum_apply, coord_apply, add_apply]
  exact sum_nonneg fun r _ ↦
    add_nonneg (c.danger_nonneg (v r) j) (c.danger_nonneg (v r) k)

theorem extra_nonneg (c : Rules n) (x : Row m) (j k : Fin m) :
    0 ≤ c.extra j k x := by
  simp only [extra, rv_sum_apply]
  exact sum_nonneg fun l _ ↦ c.mark_nonneg _ l

theorem danger_cap (h : x j = c.cap) : 1 ≤ c.danger j x := by
  have hs : 0 ≤ ∑ l ∈ univ.erase j, c.marked j x * c.marked l x :=
    sum_nonneg fun l _ ↦ mul_nonneg (c.mark_nonneg x j) (c.mark_nonneg x l)
  simpa [danger, capBid, h] using hs

theorem danger_conflict (hc : c.Conflict v r j) : 1 ≤ c.danger j (v r) := by
  obtain ⟨hj, l, hlj, hl⟩ := hc
  simp only [danger, add_apply, rv_sum_apply, mul_apply]
  have h1 := single_le_sum (f := fun k ↦ c.marked j (v r) * c.marked k (v r))
    (fun k _ ↦ mul_nonneg (c.mark_nonneg _ j) (c.mark_nonneg _ k))
    (show l ∈ univ.erase j from mem_erase.mpr ⟨hlj, mem_univ _⟩)
  exact (show 1 = c.marked j (v r) * c.marked l (v r) by simp [marked, hj, hl]).le.trans
    (h1.trans (le_add_of_nonneg_left (c.capBid_nonneg _ j)))

theorem extra_low (he : c.extra j k x < 1) (hl : l ∉ ({j, k} : Items m)) :
    x l < c.B - c.L := by
  by_contra! hn
  have ht : l ∈ (univ.erase j).erase k := by simp_all
  rw [extra, rv_sum_apply] at he
  have h := single_le_sum (f := fun r ↦ c.marked r x) (fun r _ ↦ c.mark_nonneg x r) ht
  exact he.not_ge ((show 1 = c.marked l x by simp [marked, hn]).le.trans h)

theorem risk_low (hr : c.rivalsRisk i j k v < 1) (h : r ≠ i) (hl : l ∈ ({j, k} : Items m)) :
    c.danger l (v r) < 1 := by
  rw [rivalsRisk, rv_sum_apply] at hr
  have ht := single_le_sum (f := fun a ↦ atCoord a (c.danger j + c.danger k) v)
    (fun a _ ↦ add_nonneg (c.danger_nonneg (v a) j) (c.danger_nonneg (v a) k))
    (mem_erase.mpr ⟨h, mem_univ _⟩)
  have hb : c.danger j (v r) + c.danger k (v r) < 1 := ht.trans_lt hr
  rcases mem_insert.mp hl with e | e
  · exact e.symm ▸ (le_add_of_nonneg_right (c.danger_nonneg (v r) k)).trans_lt hb
  · exact (mem_singleton.mp e).symm ▸
      (le_add_of_nonneg_left (c.danger_nonneg (v r) j)).trans_lt hb

/-- The good event pays unless at least one excluded bid pattern occurs. -/
theorem sale_lower_pointwise (hv : c.Bounded v) (hi : i ∈ c.front) (h : j ≠ k) :
    (atCoord i (c.goodRV j k) - atCoord i (c.extra j k * c.goodRV j k) -
      atCoord i (c.goodRV j k) * c.rivalsRisk i j k) v ≤ c.sell i j k v := by
  have he := c.extra_nonneg (v i) j k
  have hr := c.risk_nonneg v i j k
  simp only [sub_apply, mul_apply, coord_apply, goodRV_eq, sell, flag_apply]
  by_cases hg : c.Good (v i) j k
  · rw [ite_eq_left hg, mul_one, one_mul]
    by_cases hs : c.pair v i = {j, k}
    · rw [ite_eq_left hs]
      linarith only [he, hr]
    · rw [ite_eq_right hs]
      by_contra! ht
      have he' : c.extra j k (v i) < 1 := by linarith only [ht, hr]
      have hr' : c.rivalsRisk i j k v < 1 := by linarith only [ht, he]
      exact hs (good_pair_sold hv hi h hg.1.1 hg.1.2 hg.2
        (fun _ ↦ extra_low he')
        (fun _ hl _ ha hc ↦ (risk_low hr' ha hl).not_ge (danger_cap hc))
        (fun _ hl _ _ ha hc ↦ (risk_low hr' ha hl).not_ge (danger_conflict hc)))
  · simp [hg, ite_nonneg]

theorem mean_sale_lower (hp : c.Prices) (hi : i ∈ c.front) (h : j ≠ k) :
    3 / 4 * c.s ^ 2 * (1 - m * c.u - 2 * n * (1 / c.L + m * c.u ^ 2)) ≤
    E (c.law n m) (c.sell i j k) := by
  have ht := E_mono ((c.ae_bounded m).mono fun _ hv ↦ sale_lower_pointwise hv hi h)
  rw [E_sub, E_sub] at ht
  have h1 : E (c.law n m) (atCoord i (c.goodRV j k)) = 3 / 4 * c.s ^ 2 :=
    (E_coord _ i _).trans (mean_good hp h)
  have h2 := (E_coord _ i _).le.trans (mean_extra hp h)
  rw [mul_sub, mul_sub, mul_one, mul_comm _ ((m : ℝ) * c.u)]
  exact (sub_le_sub (sub_le_sub h1.ge h2) (mean_cross hp i h)).trans ht

def pairNet (c : Rules n) (i : Fin n) (j k : Fin m) : RV (Profile n m) :=
  (3 * c.d) • c.sell i j k -
    c.L • (c.sell i j k * atCoord i (c.capBid j + c.capBid k))

theorem penalty_le (hv : c.Bounded v) (i : Fin n) (j k : Fin m) :
    (c.sell i j k * atCoord i (c.capBid j + c.capBid k)) v ≤ atCoord i (c.penalty j k) v := by
  simp only [sell, mul_apply, flag_apply, coord_apply, penalty, add_apply]
  by_cases h : c.pair v i = {j, k}
  · have hm := sold_pair_marked hv h
    simp [h, marked, hm.1, hm.2]
  · rw [ite_eq_right h, zero_mul]
    exact add_nonneg (mul_nonneg (c.capBid_nonneg _ j) (c.mark_nonneg _ k))
      (mul_nonneg (c.mark_nonneg _ j) (c.capBid_nonneg _ k))

theorem mean_pair_lower (hp : c.Prices) (hi : i ∈ c.front) (h : j ≠ k) :
    3 * c.d * (3 / 4 * c.s ^ 2 * (1 - m * c.u - 2 * n * (1 / c.L + m * c.u ^ 2))) -
      2 * c.u ≤ E (c.law n m) (c.pairNet i j k) := by
  have ht := E_mono ((c.ae_bounded m).mono fun _ hv ↦ penalty_le hv i j k)
  have he : c.L * E (c.law n m) (atCoord i (c.penalty j k)) = 2 * c.u := by
    rw [law, E_coord, mean_penalty hp h]
  rw [pairNet, E_sub, E_smul, E_smul]
  exact sub_le_sub
    (mul_le_mul_of_nonneg_left (mean_sale_lower hp hi h) (mul_nonneg (by norm_num) c.spread.le))
    ((mul_le_mul_of_nonneg_left ht c.tail.le).trans he.le)

variable (c)

/-- One ordered term for each orientation of the sold pair. -/
def pairRV (i : Fin n) (m : ℕ) : RV (Profile n m) :=
  (1 / 2 : ℝ) • ∑ j : Fin m, ∑ k ∈ univ.erase j, c.pairNet i j k

theorem pairNet_eq (i : Fin n) (v : Profile n m) (j k : Fin m) :
    c.pairNet i j k v =
      if c.pair v i = {j, k} then 3 * c.d - (c.capLoss v i j + c.capLoss v i k) else 0 := by
  by_cases h : c.pair v i = {j, k}
  · by_cases hj : v i j = c.cap
    · by_cases hk : v i k = c.cap
      · simp [pairNet, sell, capBid, capLoss, h, hj, hk, mul_add]
      · simp [pairNet, sell, capBid, capLoss, h, hj, hk]
    · by_cases hk : v i k = c.cap
      · simp [pairNet, sell, capBid, capLoss, h, hj, hk]
      · simp [pairNet, sell, capBid, capLoss, h, hj, hk]
  · simp [pairNet, sell, h]

theorem pairNet_zero {a : Fin m} (ha : a ∉ c.pair v i) (b : Fin m) :
    c.pairNet i a b v = 0 :=
  (c.pairNet_eq i v a b).trans (ite_eq_right fun e ↦ ha (by simp [e]))

theorem row_pair {a b : Fin m} (hab : a ≠ b) (he : c.pair v i = {a, b}) :
    (∑ k ∈ univ.erase a, c.pairNet i a k v) = c.pairGain v i := by
  rw [sum_eq_single_of_mem b (mem_erase.mpr ⟨hab.symm, mem_univ _⟩)]
  · simp [pairNet_eq, he, pairGain, sum_pair hab]
  · intro t ht htb
    have hn : t ∉ c.pair v i := by simp [he, htb, (mem_erase.mp ht).1]
    exact (c.pairNet_eq _ _ _ _).trans (ite_eq_right fun e ↦ hn (by simp [e]))

theorem pairRV_eq (v : Profile n m) (i : Fin n) : c.pairRV i m v = c.pairGain v i := by
  simp only [pairRV, smul_apply, smul_eq_mul, rv_sum_apply]
  rw [← sum_subset (subset_univ (c.pair v i)) (fun a _ ha ↦
    sum_eq_zero fun b _ ↦ c.pairNet_zero ha b)]
  by_cases h : c.pair v i = ∅
  · simp [h, pairGain]
  · obtain ⟨a, b, hab, he⟩ := card_eq_two.mp (pair_live h).1.2.1
    have he' : c.pair v i = {b, a} := he.trans (pair_comm _ _)
    rw [he, sum_pair hab, c.row_pair hab he, c.row_pair hab.symm he']
    ring

theorem pairRV_off {i : Fin n} (hi : i ∉ c.front) (m : ℕ) : c.pairRV i m = 0 := by
  ext v
  have he : c.pair v i = ∅ := by_contra fun hn ↦ hi (pair_live hn).1.1
  simp [pairRV_eq, he, pairGain]

theorem mean_pairs {c : Rules n} (hp : c.Prices) (m : ℕ) (hm : 2 ≤ m)
    (hg : m * c.u + 2 * n * (1 / c.L + m * c.u ^ 2) ≤ 1 / 20)
    (hu : c.u ≤ 103 / 100 * c.s) (hf : (n : ℝ) / 3 ≤ c.front.card) :
    n * (m : ℝ) ^ 2 * c.s / 160 ≤
      E (c.law n m) (∑ i : Fin n, c.pairRV i m) := by
  have hgain : 3 / 40 * c.s ≤ 3 * c.d *
      (3 / 4 * c.s ^ 2 * (1 - m * c.u - 2 * n * (1 / c.L + m * c.u ^ 2))) - 2 * c.u := by
    have hs : c.d * c.s = 1 := mul_div_cancel₀ _ c.spread.ne'
    have hx : 19 / 20 ≤ 1 - m * c.u - 2 * n * (1 / c.L + m * c.u ^ 2) := by linarith
    have he : 3 * c.d * (3 / 4 * c.s ^ 2 * (19 / 20)) = 171 / 80 * c.s := by
      linear_combination (171 / 80 * c.s) * hs
    have hl : 3 / 40 * c.s ≤ 3 * c.d * (3 / 4 * c.s ^ 2 * (19 / 20)) - 2 * c.u := by
      linarith only [he, hu, c.s_pos]
    exact hl.trans (sub_le_sub_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (by positivity))
        (mul_nonneg (by norm_num) c.spread.le)) _)
  rw [E_sum, ← sum_subset (subset_univ c.front) (fun a _ ha ↦ by rw [c.pairRV_off ha, E_zero])]
  have hall : (∑ _i ∈ c.front, (1 / 2 : ℝ) *
      ∑ j : Fin m, ∑ _k ∈ univ.erase j, 3 / 40 * c.s) ≤
      ∑ i ∈ c.front, E (c.law n m) (c.pairRV i m) := by
    refine sum_le_sum fun i hi ↦ ?_
    rw [pairRV, E_smul, E_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ ?_) (by norm_num)
    rw [E_sum]
    exact sum_le_sum fun k hk ↦ hgain.trans (mean_pair_lower hp hi (mem_erase.mp hk).1.symm)
  refine le_trans ?_ hall
  simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hhalf : (m : ℝ) / 2 ≤ m - 1 := by
    linarith only [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  have hs := c.s_pos
  calc
    _ = ((n : ℝ) / 3) * (1 / 2 * (m * (m / 2 * (3 / 40 * c.s)))) := by ring
    _ ≤ _ := by gcongr

end Rules
end PricePair

end
end

/-
Bounding the expected loss from unsold items
-/

section
open MeasureTheory Finset Filter Arxiv.«2403.03937»
open scoped ENNReal Classical Topology

noncomputable section
namespace PricePair

variable {n m : ℕ}

namespace Rules

variable (c : Rules n)

/-- A two-level product version of the resampling identity. -/
theorem E_entry (i : Fin n) (j : Fin m) (g : RV ℝ) (f : RV (Profile n m))
    (h : ∀ v t, f (Function.update v i (Function.update (v i) j t)) = f v) :
    E (c.law n m) (atCoord i (atCoord j g) * f) = E (c.marginal : Measure ℝ) g * E (c.law n m) f := by
  rw [law, E_resample _ i, E_resample _ i f, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  simp only [mul_apply, coord_apply, Function.update_self]
  have he := E_split (c.marginal : Measure ℝ) j g
    (f.comp (Function.update v i) (measurable_update _)) (fun x y ↦ by
      simpa only [SimpleFunc.coe_comp, Function.comp_apply, Function.update_self, Function.update_idem] using h (Function.update v i x) y)
  exact he

def firstRV (i : Fin n) (j : Fin m) : RV (Profile n m) :=
  flag (fun v ↦ c.First v j i) (measurable_const.and
    ((measurable_const.le' (measurable_bid i j)).and <| Measurable.forall fun r ↦
      measurable_const.imp <| measurable_const.imp ((measurable_bid r j).lt measurable_const)))

def unsoldRV (j : Fin m) : RV (Profile n m) :=
  flag (fun v ↦ c.Unsold v j)
    (Measurable.forall fun i ↦ (measurable_finset_iff.mp (c.measurable_win i) j).not)

def noPass (j : Fin m) : RV (Profile n m) :=
  ∏ i ∈ c.frontᶜ, atCoord i (1 - c.passes j)

def triples (j : Fin m) : RV (Row m) :=
  ∑ k ∈ univ.erase j, ∑ l ∈ (univ.erase j).erase k,
    c.marked j * (c.marked k * c.marked l)

def capBlock (j k : Fin m) : RV (Profile n m) :=
  ∑ i ∈ c.frontᶜ, atCoord i (c.capBid k) * c.firstRV i j

def blockers (j : Fin m) : RV (Profile n m) :=
  ∑ a ∈ c.front, ∑ k ∈ univ.erase j,
    atCoord a (c.marked j * c.marked k) * c.capBlock j k

variable {c} {v : Profile n m} {x : Row m} {i a : Fin n} {j k l : Fin m}

@[simp] theorem first_apply (c : Rules n) (i : Fin n) (j : Fin m) (v : Profile n m) :
    c.firstRV i j v = if c.First v j i then 1 else 0 := flag_apply _ _ _

@[simp] theorem unsold_apply (c : Rules n) (j : Fin m) (v : Profile n m) :
    c.unsoldRV j v = if c.Unsold v j then 1 else 0 := flag_apply _ _ _

theorem first_ignore (j : Fin m) (hau : a ∈ c.front) (i : Fin n) (v : Profile n m) (x : Row m) :
    c.firstRV i j (Function.update v a x) = c.firstRV i j v := by
  have he : ∀ r, r ∉ c.front → Function.update v a x r j = v r j :=
    fun r hr ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hau hr).symm]
  have ht : c.First (Function.update v a x) j i ↔ c.First v j i :=
    ⟨first_column he, first_column (fun r hr ↦ (he r hr).symm)⟩
  simp [ht]

theorem first_ignore_cell (i : Fin n) (h : j ≠ k) (c : Rules n)
    (v : Profile n m) (t : ℝ) :
    c.firstRV i j (Function.update v i (Function.update (v i) k t)) = c.firstRV i j v := by
  have he : ∀ r, r ∉ c.front → Function.update v i (Function.update (v i) k t) r j = v r j := by
    intro r _
    by_cases e : r = i
    · simp [e, h]
    · simp [e]
  have ht := first_column he (i := i)
  have hs := first_column (fun r hr ↦ (he r hr).symm) (i := i)
  simp [show c.First (Function.update v i (Function.update (v i) k t)) j i ↔
    c.First v j i from ⟨ht, hs⟩]

theorem first_total (c : Rules n) (v : Profile n m) (j : Fin m) :
    (∑ i ∈ c.frontᶜ, c.firstRV i j v) ≤ 1 := by
  by_cases he : ∃ i, c.First v j i
  · obtain ⟨i, hi⟩ := he
    rw [sum_eq_single_of_mem i (mem_compl.mpr hi.1)]
    · simp [hi]
    · exact fun r _ hr ↦ (flag_apply _ _ _).trans (ite_eq_right fun h ↦ hr (first_unique h hi))
  · have hn : ∀ i, ¬c.First v j i := fun i hi ↦ he ⟨i, hi⟩
    simp [hn]

theorem mean_capBlock (hp : c.Prices) (h : j ≠ k) :
    E (c.law n m) (c.capBlock j k) ≤ 1 / c.L := by
  have hs : E (c.law n m) (∑ i ∈ c.frontᶜ, c.firstRV i j) ≤ E (c.law n m) 1 :=
    E_mono (Eventually.of_forall fun v ↦ by
      rw [rv_sum_apply]
      exact c.first_total v j)
  rw [E_one] at hs
  rw [capBlock, E_sum]
  refine calc
    _ = 1 / c.L * E (c.law n m) (∑ i ∈ c.frontᶜ, c.firstRV i j) := ?_
    _ ≤ _ := mul_le_of_le_one_right (one_div_pos.mpr c.tail).le hs
  rw [E_sum, mul_sum]
  exact sum_congr rfl fun i _ ↦
    (c.E_entry i k (exactly c.cap) _ (first_ignore_cell i h c)).trans
      (by rw [E_exactly, prob_cap hp])

theorem capBlock_ignore (ha : a ∈ c.front) (j k : Fin m) (v : Profile n m) (x : Row m) :
    c.capBlock j k (Function.update v a x) = c.capBlock j k v := by
  simp only [capBlock, rv_sum_apply, mul_apply, coord_apply, first_ignore _ ha]
  exact sum_congr rfl fun i hi ↦ by
    rw [Function.update_of_ne (ne_of_mem_of_not_mem ha (mem_compl.mp hi)).symm]

theorem mean_blockers (hp : c.Prices) (j : Fin m) :
    E (c.law n m) (c.blockers j) ≤ n * (m * (c.u ^ 2 * (1 / c.L))) := by
  have hn := mul_nonneg (sq_nonneg c.u) (one_div_pos.mpr c.tail).le
  rw [blockers, E_sum]
  refine sum_bound (mul_nonneg (Nat.cast_nonneg _) hn) fun a ha ↦ ?_
  rw [E_sum]
  refine sum_bound hn fun k hk ↦ ?_
  have ht := (mem_erase.mp hk).1.symm
  have he : E (c.row m) (c.marked j * c.marked k) = c.u ^ 2 := by
    rw [row, marked, marked, E_two _ ht, E_hit, sq]
    rfl
  exact (E_split _ a _ _ (capBlock_ignore ha j k)).le.trans
    (by
      rw [he]
      exact mul_le_mul_of_nonneg_left (mean_capBlock hp ht) (sq_nonneg c.u))

theorem mean_triples (c : Rules n) (j : Fin m) :
    E (c.row m) (c.triples j) ≤ m * (m * c.u ^ 3) := by
  have hn := pow_nonneg c.u_nonneg 3
  rw [triples, E_sum]
  refine sum_bound (mul_nonneg (Nat.cast_nonneg _) hn) fun k hk ↦ ?_
  rw [E_sum]
  refine sum_bound hn fun l hl ↦ ?_
  have hjk := (mem_erase.mp hk).1.symm
  have hkl := (mem_erase.mp hl).1.symm
  have hjl := (mem_erase.mp (mem_erase.mp hl).2).1.symm
  rw [row, marked, marked, marked, E_three _ hjk hjl hkl, E_hit]
  change c.u * (c.u * c.u) ≤ c.u ^ 3
  exact le_of_eq (by ring)

theorem triple_nn (c : Rules n) (j : Fin m) (x : Row m) :
    0 ≤ c.triples j x := by
  simp only [triples, rv_sum_apply, mul_apply]
  exact sum_nonneg fun k _ ↦ sum_nonneg fun l _ ↦
    mul_nonneg (c.mark_nonneg x j) (mul_nonneg (c.mark_nonneg x k) (c.mark_nonneg x l))

theorem triple_two (ht : c.Triple v j a) : 2 ≤ c.triples j (v a) := by
  obtain ⟨hj, k, l, hkj, hlj, hkl, hk, hl⟩ := ht
  let f (r t : Fin m) := c.marked j (v a) * (c.marked r (v a) * c.marked t (v a))
  let g (r : Fin m) := ∑ t ∈ (univ.erase j).erase r, f r t
  have nn (r t : Fin m) : 0 ≤ f r t :=
    mul_nonneg (c.mark_nonneg _ _) (mul_nonneg (c.mark_nonneg _ _) (c.mark_nonneg _ _))
  have h1 : 1 ≤ g k :=
    (show 1 = f k l by simp only [f, marked, coord_apply, hit_apply, hj, hk, hl, ↓reduceIte, one_mul]).le.trans
      (single_le_sum (f := f k) (fun t _ ↦ nn _ _) (by simp [hlj, hkl.symm]))
  have h2 : 1 ≤ g l :=
    (show 1 = f l k by simp only [f, marked, coord_apply, hit_apply, hj, hk, hl, ↓reduceIte, one_mul]).le.trans
      (single_le_sum (f := f l) (fun t _ ↦ nn _ _) (by simp [hkj, hkl]))
  have hsub : ({k, l} : Items m) ⊆ univ.erase j := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp [hkj]
    · simp [hlj]
  have hh := sum_le_sum_of_subset_of_nonneg (f := g) hsub
    (fun r _ _ ↦ sum_nonneg fun t _ ↦ nn r t)
  rw [sum_pair hkl] at hh
  simp only [triples, rv_sum_apply, mul_apply]
  exact (show (2 : ℝ) ≤ g k + g l by linarith).trans hh

theorem mark_cap_nonneg (c : Rules n) (v : Profile n m) (i : Fin n) (j k : Fin m) :
    0 ≤ (atCoord i (c.capBid k) * c.firstRV i j) v :=
  mul_nonneg (c.capBid_nonneg _ _) (show 0 ≤ c.firstRV i j v by rw [first_apply]; split <;> norm_num)

theorem capBlock_nn (c : Rules n) (v : Profile n m) (j k : Fin m) :
    0 ≤ c.capBlock j k v := by
  rw [capBlock, rv_sum_apply]
  exact sum_nonneg fun i _ ↦ c.mark_cap_nonneg v i j k

theorem block_nn (c : Rules n) (v : Profile n m) (a : Fin n) (j k : Fin m) :
    0 ≤ (atCoord a (c.marked j * c.marked k) * c.capBlock j k) v :=
  mul_nonneg (mul_nonneg (c.mark_nonneg _ _) (c.mark_nonneg _ _)) (c.capBlock_nn v j k)

theorem blockers_nn (c : Rules n) (v : Profile n m) (j : Fin m) : 0 ≤ c.blockers j v := by
  simp only [blockers, rv_sum_apply]
  exact sum_nonneg fun a _ ↦ sum_nonneg fun k _ ↦ c.block_nn v a j k

theorem block_one (hi : c.First v j i) (ha : a ∈ c.front) (hk : k ≠ j)
    (haj : c.B - c.L ≤ v a j) (hak : c.B - c.L ≤ v a k) (hc : v i k = c.cap) :
    1 ≤ c.blockers j v := by
  have h1 : 1 ≤ c.capBlock j k v := by
    rw [capBlock, rv_sum_apply]
    refine le_trans ?_ (single_le_sum (fun r _ ↦ c.mark_cap_nonneg v r j k) (mem_compl.mpr hi.1))
    simp [capBid, hi, hc]
  simp only [blockers, rv_sum_apply]
  refine le_trans ?_ (single_le_sum
    (fun r _ ↦ sum_nonneg fun t _ ↦ c.block_nn v r j t) ha)
  refine le_trans ?_ (single_le_sum (fun t _ ↦ c.block_nn v a j t)
    (mem_erase.mpr ⟨hk, mem_univ k⟩))
  simpa only [mul_apply, coord_apply, marked, hit_apply, ite_eq_left haj,
    ite_eq_left hak, one_mul] using h1

theorem noPass_nn (c : Rules n) (v : Profile n m) (j : Fin m) :
    0 ≤ c.noPass j v := by
  rw [noPass, rv_prod_apply]
  refine prod_nonneg fun i _ ↦ ?_
  by_cases h : c.singlePrice ≤ v i j
  · simp [passes, h]
  · simp [passes, h]

theorem unsold_le (hv : c.Bounded v) (j : Fin m) :
    c.unsoldRV j v ≤ (c.noPass j + (1 / 2 : ℝ) •
      (∑ a ∈ c.front, atCoord a (c.triples j)) + c.blockers j) v := by
  have hn := c.noPass_nn v j
  have hb := c.blockers_nn v j
  have ht : 0 ≤ ∑ a ∈ c.front, c.triples j (v a) := sum_nonneg fun a _ ↦ c.triple_nn _ _
  simp only [unsold_apply, add_apply, smul_apply, rv_sum_apply,
    coord_apply, smul_eq_mul]
  by_cases hu : c.Unsold v j
  · rw [ite_eq_left hu]
    by_cases hex : ∃ a, a ∉ c.front ∧ c.singlePrice ≤ v a j
    · obtain ⟨i, hi⟩ := first_exists hex
      rcases unsold_obstruction hv hu hi with ⟨a, ha, ht'⟩ | ⟨a, ha, k, hk, hj, hl, hc⟩
      · have hx := (triple_two ht').trans (single_le_sum
          (f := fun r ↦ c.triples j (v r)) (fun r _ ↦ c.triple_nn _ _) ha)
        linarith only [hx, hn, hb]
      · linarith only [block_one hi ha hk hj hl hc, hn, ht]
    · have hx : c.noPass j v = 1 := by
        rw [noPass, rv_prod_apply]
        exact prod_eq_one fun a ha ↦ by
          have he : ¬c.singlePrice ≤ v a j := fun h ↦ hex ⟨a, mem_compl.mp ha, h⟩
          simp [passes, he]
      linarith only [hx, ht, hb]
  · rw [ite_eq_right hu]
    linarith only [hn, ht, hb]

theorem mean_unsold (hp : c.Prices) (j : Fin m) :
    E (c.law n m) (c.unsoldRV j) ≤ (1 - c.s) ^ c.frontᶜ.card +
      1 / 2 * (n * (m * (m * c.u ^ 3))) + n * (m * (c.u ^ 2 * (1 / c.L))) := by
  have he := E_mono ((c.ae_bounded m).mono fun _ hv ↦ unsold_le hv j)
  have hn : E (c.law n m) (c.noPass j) = (1 - c.s) ^ c.frontᶜ.card := by
    rw [noPass, law, E_product, E_sub, E_one, mean_pass hp]
  rw [E_add, E_add, hn, E_smul, E_sum] at he
  refine he.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))) (mean_blockers hp j))
  have hu := c.u_nonneg
  exact sum_bound (by positivity) fun a _ ↦
    (E_coord _ a _).le.trans (c.mean_triples j)

/-- A finite-valued expression for the block revenue on bounded profiles. -/
def receipts (c : Rules n) (m : ℕ) : RV (Profile n m) :=
  (∑ j : Fin m, c.refRV n j) + (∑ i, c.pairRV i m) + (∑ i, c.singlesRV i m) -
    c.B • ∑ j, c.unsoldRV j

theorem receipts_eq (hp : c.Prices) (hv : c.Bounded v) :
    c.receipts m v = ∑ i, (c.auction m).payment v i := by
  rw [revenue_identity hv, sum_add_distrib, ← add_assoc]
  simp only [receipts, sub_apply, add_apply, smul_apply,
    rv_sum_apply, refRV_eq, pairRV_eq, singlesRV_eq hp, smul_eq_mul, mul_sum, unsold_apply,
    mul_ite, mul_one, mul_zero, missing]

theorem mean_receipts (hp : c.Prices) (m : ℕ) (hm : 2 ≤ m)
    (hg : m * c.u + 2 * n * (1 / c.L + m * c.u ^ 2) ≤ 1 / 20)
    (hu : c.u ≤ 103 / 100 * c.s) (hf : (n : ℝ) / 3 ≤ c.front.card)
    (hloss : c.B * ((1 - c.s) ^ c.frontᶜ.card + 1 / 2 * (n * (m * (m * c.u ^ 3))) +
      n * (m * (c.u ^ 2 * (1 / c.L)))) ≤ 31 / 10000 * n * m * c.s) :
    m * (c.W n + (n : ℝ) * m * c.s / 400) ≤ E (c.law n m) (c.receipts m) := by
  have h1 : E (c.law n m) (∑ j : Fin m, c.refRV n j) = m * c.W n := by
    simp only [E_sum, mean_ref hp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : E (c.law n m) (∑ i, c.singlesRV i m) = 0 := by simp [mean_singles hp]
  have h3 : c.B * E (c.law n m) (∑ j : Fin m, c.unsoldRV j) ≤
      m * (31 / 10000 * n * m * c.s) := by
    rw [E_sum, mul_sum]
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      sum_le_sum (s := univ) fun j (_ : j ∈ (univ : Finset (Fin m))) ↦
        (mul_le_mul_of_nonneg_left (mean_unsold hp j) c.base).trans hloss
  rw [receipts, E_sub, E_add, E_add, h1, h2, E_smul, add_zero]
  have hs := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
    (sq_nonneg (m : ℝ))) c.s_pos.le
  linarith only [hs, mean_pairs hp m hm hg hu hf, h3]

end Rules
end PricePair

end
end

/-
An upper bound on second prices under the constructed marginal
-/

section
open MeasureTheory Finset Filter Arxiv.«2403.03937»
open scoped ENNReal Classical Topology

noncomputable section
namespace PricePair

variable {n m : ℕ}

namespace Rules

variable (c : Rules n)

variable {N : ℕ}

/-- Rival threshold in excess of B. The clipping keeps the function bounded on all reports. -/
def hurdle (i : Fin N) (j : Fin m) (v : Profile N m) : ℝ :=
  univ.sup' ⟨i, mem_univ i⟩ fun r ↦
    if r = i then 0 else min c.L (max 0 (v r j - c.B))

def Ahead (i : Fin N) (j : Fin m) (v : Profile N m) : Prop :=
  ∀ r, r < i → v r j ≠ c.cap

def bill (i : Fin N) (j : Fin m) (v : Profile N m) : ℝ :=
  if c.Ahead i j v ∧ c.B + c.hurdle i j v ≤ v i j then c.hurdle i j v else 0

def credit (i : Fin N) (j : Fin m) (v : Profile N m) : ℝ :=
  if c.Ahead i j v ∧ v i j = c.cap then c.L else 0

def invoice (j : Fin m) (v : Profile N m) : ℝ := c.B + ∑ i, c.bill i j v

variable {c} {v : Profile N m} {i r : Fin N} {j : Fin m}

theorem hurdle_nonneg (c : Rules n) (i : Fin N) (j : Fin m) (v : Profile N m) :
    0 ≤ c.hurdle i j v := by
  unfold hurdle
  exact le_trans (by simp) (le_sup' _ (mem_univ i))

theorem hurdle_le (c : Rules n) (i : Fin N) (j : Fin m) (v : Profile N m) :
    c.hurdle i j v ≤ c.L :=
  sup'_le _ _ (fun r _ ↦ by
    by_cases h : r = i
    · simpa [h] using c.tail.le
    · simp [h])

theorem rival_le_hurdle (h : r ≠ i) (hv : v r j ≤ c.cap) :
    v r j ≤ c.B + c.hurdle i j v := by
  apply sub_le_iff_le_add'.mp
  refine le_sup'_of_le _ (mem_univ r) ?_
  rw [ite_eq_right h]
  exact le_min (sub_le_iff_le_add'.mpr hv) (le_max_right _ _)

theorem hurdle_max (h : ∀ r, v r j ≤ v i j) (hx : c.B ≤ v i j) :
    c.B + c.hurdle i j v ≤ v i j := by
  refine le_sub_iff_add_le'.mp (sup'_le _ _ fun r _ ↦ ?_)
  by_cases e : r = i
  · rw [ite_eq_left e]
    exact sub_nonneg.mpr hx
  · rw [ite_eq_right e]
    exact le_trans (min_le_right _ _) (max_le (sub_nonneg.mpr hx) (sub_le_sub_right (h r) _))

theorem bill_nonneg (c : Rules n) (i : Fin N) (j : Fin m) (v : Profile N m) :
    0 ≤ c.bill i j v := ite_nonneg (c.hurdle_nonneg i j v) le_rfl

theorem bill_le (c : Rules n) (i : Fin N) (j : Fin m) (v : Profile N m) :
    c.bill i j v ≤ c.L := by
  unfold bill
  split
  · exact c.hurdle_le i j v
  · exact c.tail.le

theorem first_cap (ht : ∃ a, v a j = c.cap) :
    ∃ i, c.Ahead i j v ∧ v i j = c.cap := by
  let a := univ.filter fun r ↦ v r j = c.cap
  have h : a.Nonempty := ht.elim fun i hi ↦ ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  exact ⟨a.min' h, fun r hr he ↦ hr.not_ge (a.min'_le r (mem_filter.mpr ⟨mem_univ _, he⟩)),
    (mem_filter.mp (a.min'_mem h)).2⟩

theorem payer (ht : c.B ≤ v i j) :
    ∃ r, c.Ahead r j v ∧ c.B + c.hurdle r j v ≤ v r j := by
  by_cases he : ∃ a, v a j = c.cap
  · obtain ⟨r, hr, h⟩ := first_cap he
    exact ⟨r, hr, h.symm ▸ (show c.B + c.hurdle r j v ≤ c.cap from
      add_le_add_right (c.hurdle_le _ _ _) _)⟩
  · obtain ⟨r, _, h⟩ := univ.exists_max_image (fun a ↦ v a j) ⟨i, mem_univ i⟩
    exact ⟨r, fun a _ ha ↦ he ⟨a, ha⟩, hurdle_max (fun a ↦ h a (mem_univ _))
      (ht.trans (h i (mem_univ _)))⟩

theorem invoice_nonneg (c : Rules n) (j : Fin m) (v : Profile N m) :
    0 ≤ c.invoice j v := add_nonneg c.base (sum_nonneg fun _ _ ↦ c.bill_nonneg _ _ _)

theorem second_le (hv : ∀ r, v r j ≤ c.cap) :
    secondHighest (fun r ↦ v r j) ≤ ENNReal.ofReal (c.invoice j v) := by
  refine Finset.sup_le fun a _ ↦ Finset.sup_le fun b hb ↦ ENNReal.ofReal_le_ofReal ?_
  rcases le_total (v a j) c.B with h | h
  · exact (min_le_left _ _).trans (h.trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ c.bill_nonneg _ _ _)))
  · obtain ⟨r, hr⟩ := payer h
    have he : c.hurdle r j v ≤ ∑ i, c.bill i j v :=
      (show c.bill r j v = c.hurdle r j v from ite_eq_left hr).ge.trans
        (single_le_sum (fun i _ ↦ c.bill_nonneg i j v) (mem_univ r))
    refine le_trans ?_ (add_le_add_right he c.B)
    by_cases h' : a = r
    · exact (min_le_right _ _).trans (rival_le_hurdle
        (fun e ↦ (mem_erase.mp hb).1 (e.trans h'.symm)) (hv b))
    · exact (min_le_left _ _).trans (rival_le_hurdle h' (hv a))

variable (c)

theorem measurable_hurdle (i : Fin N) (j : Fin m) : Measurable (c.hurdle i j) := by
  let f := fun (r : Fin N) (v : Profile N m) ↦
    if r = i then (0 : ℝ) else min c.L (max 0 (v r j - c.B))
  have he : c.hurdle i j = univ.sup' ⟨i, mem_univ _⟩ f :=
    funext fun v ↦ (Finset.sup'_apply _ f v).symm
  rw [he]
  refine Finset.measurable_sup' _ fun r _ ↦ ?_
  by_cases h : r = i
  · simp [f, h]
  · simp only [f, ite_eq_right h]
    fun_prop

theorem measurable_ahead (i : Fin N) (j : Fin m) : Measurable (c.Ahead i j) :=
  Measurable.forall fun r ↦ measurable_const.imp ((measurable_bid r j).eq_const c.cap).not

theorem measurable_bill (i : Fin N) (j : Fin m) : Measurable (c.bill i j) :=
  Measurable.ite (measurableSet_setOfPred.mpr ((c.measurable_ahead i j).and
    ((measurable_const.add (c.measurable_hurdle i j)).le' (measurable_bid i j))))
    (c.measurable_hurdle i j) measurable_const

theorem measurable_credit (i : Fin N) (j : Fin m) : Measurable (c.credit i j) :=
  Measurable.ite (measurableSet_setOfPred.mpr ((c.measurable_ahead i j).and
    ((measurable_bid i j).eq_const c.cap))) measurable_const measurable_const

theorem integrable_bill (i : Fin N) (j : Fin m) :
    Integrable (c.bill i j) (c.law N m) :=
  (integrable_const c.L).mono' (c.measurable_bill i j).aestronglyMeasurable
    (Eventually.of_forall fun v ↦ by
      rw [Real.norm_of_nonneg (c.bill_nonneg i j v)]
      exact c.bill_le i j v)

theorem integrable_credit (i : Fin N) (j : Fin m) :
    Integrable (c.credit i j) (c.law N m) := by
  refine (integrable_const c.L).mono' (c.measurable_credit i j).aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  unfold credit
  split
  · exact (Real.norm_of_nonneg c.tail.le).le
  · simpa using c.tail.le

theorem hurdle_change (i : Fin N) (j : Fin m) (v : Profile N m) (x : Row m) :
    c.hurdle i j (Function.update v i x) = c.hurdle i j v := by
  refine Finset.sup'_congr _ rfl fun r _ ↦ ?_
  by_cases e : r = i
  · simp [e]
  · simp [e]

theorem ahead_change (i : Fin N) (j : Fin m) (v : Profile N m) (x : Row m) :
    c.Ahead i j (Function.update v i x) ↔ c.Ahead i j v :=
  ⟨fun h r hr ↦ by simpa only [Function.update_of_ne hr.ne] using h r hr,
    fun h r hr ↦ by simpa only [Function.update_of_ne hr.ne] using h r hr⟩

theorem conditional_bill {c : Rules n} (hp : c.Prices) (i : Fin N) (j : Fin m)
    (v : Profile N m) :
    (∫ x, c.bill i j (Function.update v i x) ∂c.row m) ≤
      ∫ x, c.credit i j (Function.update v i x) ∂c.row m := by
  by_cases h : c.Ahead i j v
  · have h1 : ∀ x, c.bill i j (Function.update v i x) =
        c.hurdle i j v * atCoord j (hit (c.B + c.hurdle i j v)) x := by
      intro x
      simp [bill, ahead_change, hurdle_change, h]
    have h2 : ∀ x, c.credit i j (Function.update v i x) = c.L * c.capBid j x := by
      intro x
      simp [credit, capBid, ahead_change, h]
    simp_rw [h1, h2, integral_const_mul]
    change _ * E (c.row m) (atCoord j (hit _)) ≤ c.L * E (c.row m) (c.capBid j)
    rw [mean_cap hp, mul_div_cancel₀ _ c.tail.ne', row, E_coord, E_hit]
    rcases (c.hurdle_nonneg i j v).eq_or_lt with e | he
    · simp [← e]
    · have hh := excess_le (lt_add_of_pos_right c.B he)
      rw [add_sub_cancel_left] at hh
      exact (le_div_iff₀' he).mp hh
  · simp [bill, credit, ahead_change, h]

theorem mean_bill {c : Rules n} (hp : c.Prices) (i : Fin N) (j : Fin m) :
    (∫ v, c.bill i j v ∂c.law N m) ≤ ∫ v, c.credit i j v ∂c.law N m := by
  have b := c.measurable_bill i j
  have d := c.measurable_credit i j
  have hb := c.integrable_bill i j
  have hd := c.integrable_credit i j
  rw [integrate_resample _ i hb b, integrate_resample _ i hd d]
  have h := resample (c.row m) i
  exact integral_mono
    ((h.integrable_comp b.aestronglyMeasurable).mpr hb).integral_prod_left
    ((h.integrable_comp d.aestronglyMeasurable).mpr hd).integral_prod_left
    (conditional_bill hp i j)

theorem credits_eq (j : Fin m) (v : Profile N m) :
    c.B + ∑ i, c.credit i j v = c.refRV N j v := by
  by_cases h : ∃ r, v r j = c.cap
  · obtain ⟨i, hi, hc⟩ := first_cap h
    have hz : (∏ r, (1 - c.capBid j (v r))) = 0 :=
      prod_eq_zero (mem_univ i) (by simp [capBid, hc])
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp [credit, hi, hc, refRV, hz]
    · intro r _ hr
      exact ite_eq_right fun ⟨ha, he⟩ ↦ (lt_or_gt_of_ne hr).elim
        (fun hri ↦ hi r hri he) (fun hir ↦ ha i hir hc)
  · have hn : ∀ i, v i j ≠ c.cap := fun i he ↦ h ⟨i, he⟩
    simp [refRV, credit, capBid, hn]

theorem invoice_integrable (N : ℕ) (j : Fin m) :
    Integrable (c.invoice j) (c.law N m) :=
  (integrable_const c.B).add (integrable_finsetSum univ fun i _ ↦ c.integrable_bill i j)

theorem mean_invoice {c : Rules n} (hp : c.Prices) (N : ℕ) (j : Fin m) :
    (∫ v, c.invoice j v ∂c.law N m) ≤ c.W N := by
  rw [← mean_ref hp N j, E]
  simp_rw [← credits_eq, invoice]
  rw [integral_add (integrable_const _)
      (integrable_finsetSum _ (fun i _ ↦ c.integrable_bill i j)),
    integral_add (integrable_const _)
      (integrable_finsetSum _ (fun i _ ↦ c.integrable_credit i j)),
    integral_finsetSum _ (fun i _ ↦ c.integrable_bill i j),
    integral_finsetSum _ (fun i _ ↦ c.integrable_credit i j)]
  exact add_le_add le_rfl (sum_le_sum fun i _ ↦ mean_bill hp i j)

theorem second_upper {c : Rules n} (hp : c.Prices) (N m : ℕ) :
    separateSecondPriceRevenue N (c.prior m) ≤ ENNReal.ofReal (m * c.W N) := by
  rw [separateSecondPriceRevenue, prior_eq]
  have hI := integrable_finsetSum univ (fun j (_ : j ∈ (univ : Finset (Fin m))) ↦
    c.invoice_integrable N j)
  have ha : ∀ v : Profile N m, 0 ≤ ∑ j, c.invoice j v :=
    fun v ↦ sum_nonneg fun j _ ↦ c.invoice_nonneg j v
  calc
    _ ≤ ∫⁻ v, ENNReal.ofReal (∑ j, c.invoice j v) ∂c.law N m :=
      lintegral_mono_ae ((c.ae_report N m).mono fun v hv ↦ by
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ c.invoice_nonneg j v)]
        exact sum_le_sum fun j _ ↦ second_le (fun r ↦ c.support_bound (hv r j)))
    _ = ENNReal.ofReal (∫ v, ∑ j, c.invoice j v ∂c.law N m) :=
      (ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall ha)).symm
    _ ≤ _ := by
      rw [integral_finsetSum _ (fun j _ ↦ c.invoice_integrable N j)]
      exact ENNReal.ofReal_le_ofReal (by
        simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
          sum_le_sum (s := univ) fun j (_ : j ∈ (univ : Finset (Fin m))) ↦ mean_invoice hp N j)

theorem W_pos {c : Rules n} (hp : c.Prices) (N : ℕ) : 0 < c.W N :=
  add_pos_of_pos_of_nonneg hp.base_pos (mul_nonneg c.tail.le (sub_nonneg.mpr
    (pow_le_one₀ (sub_nonneg.mpr ((div_le_iff₀ c.tail).mpr (by
      simpa using hp.low.le.trans hp.le_tail))) (sub_le_self _ (one_div_pos.mpr c.tail).le))))

theorem W_step {c : Rules n} (hp : c.Prices) (N : ℕ) : c.W (N+1) ≤ c.W N + 1 := by
  have he : c.W (N+1) = c.W N + (1 - 1 / c.L) ^ N := by
    rw [W, W, pow_succ]
    linear_combination (1 - 1 / c.L) ^ N * (mul_div_cancel₀ (1 : ℝ) c.tail.ne')
  rw [he]
  exact add_le_add le_rfl
    (pow_le_one₀ (sub_nonneg.mpr ((div_le_iff₀ c.tail).mpr (by
      simpa using hp.low.le.trans hp.le_tail))) (sub_le_self _ (one_div_pos.mpr c.tail).le))

theorem W_extra {c : Rules n} (hp : c.Prices) (N K : ℕ) : c.W (N+K) ≤ c.W N + K := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc (c.W N)]
    exact (W_step hp _).trans (add_le_add ih le_rfl)

theorem extra_bidders {c : Rules n} (hp : c.Prices) (k m : ℕ) :
    separateSecondPriceRevenue (n+k) (c.prior m) ≤ ENNReal.ofReal (m * (c.W n + k)) :=
  (second_upper hp _ _).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (W_extra hp _ _) (Nat.cast_nonneg _)))

end Rules
end PricePair

end
end

/-
Running the auction on a partition of the item set
-/

section
open MeasureTheory Finset Filter Arxiv.«2403.03937»
open scoped ENNReal Classical Topology

noncomputable section
namespace PricePair

variable {n m : ℕ}

namespace Rules

variable (c : Rules n)

variable {q : ℕ} {w : Fin q → ℕ}

abbrev Packing (w : Fin q → ℕ) (m : ℕ) := (Σ r, Fin (w r)) ≃ Fin m

def part (e : Packing w m) (r : Fin q) (x : Row m) : Row (w r) :=
  fun a ↦ x (e ⟨r, a⟩)

def cut (e : Packing w m) (r : Fin q) (v : Profile n m) : Profile n (w r) :=
  fun i ↦ part e r (v i)

theorem cut_measurable (e : Packing w m) (r : Fin q) :
    Measurable (cut (n := n) e r) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun a ↦ measurable_bid i (e ⟨r, a⟩)

def localRule (e : Packing w m) (r : Fin q) (i : Fin n) (y : Others i m) :=
  c.auction (w r) i (fun b ↦ part e r (y b))

def joined (e : Packing w m) : Auction n m := fun i y ↦
  ⟨fun x j ↦ (c.localRule e (e.symm j).1 i y).allocation
      (part e (e.symm j).1 x) (e.symm j).2,
    fun x ↦ ∑ r, (c.localRule e r i y).payment (part e r x)⟩

theorem joined_money (e : Packing w m) (v : Profile n m) (i : Fin n) :
    (c.joined e).payment v i = ∑ r, (c.auction (w r)).payment (cut e r v) i := rfl

theorem joined_alloc (e : Packing w m) (v : Profile n m) (i : Fin n) (j : Fin m) :
    (c.joined e).allocation v i j = (c.auction (w (e.symm j).1)).allocation
      (cut e (e.symm j).1 v) i (e.symm j).2 := rfl

theorem utility_sum (e : Packing w m) (x : Row m)
    (a : (r : Fin q) → Row (w r)) (p : Fin q → ℝ) :
    (∑ j, x j * a (e.symm j).1 (e.symm j).2) - ∑ r, p r =
      ∑ r, ((∑ b, part e r x b * a r b) - p r) := by
  let f := fun t : Σ r, Fin (w r) ↦ a t.1 t.2
  rw [← e.sum_comp (fun j ↦ x j * f (e.symm j)), Fintype.sum_sigma, sum_sub_distrib]
  simp only [Equiv.symm_apply_apply, f, part]

theorem joined_utility (e : Packing w m) (i : Fin n) (y : Others i m) (x z : Row m) :
    (c.joined e i y).utility x z =
      ∑ r, (c.localRule e r i y).utility (part e r x) (part e r z) :=
  utility_sum e x (fun r ↦ (c.localRule e r i y).allocation (part e r z))
    (fun r ↦ (c.localRule e r i y).payment (part e r z))

variable {c}

theorem part_types (e : Packing w m) {x : Row m} (hx : x ∈ bidderTypes (c.prior m))
    (r : Fin q) : part e r x ∈ bidderTypes (c.prior (w r)) := fun a ↦ hx (e ⟨r, a⟩)

theorem cut_types (e : Packing w m) {v : Profile n m} (hv : v ∈ reportProfiles n (c.prior m))
    (r : Fin q) : cut e r v ∈ reportProfiles n (c.prior (w r)) := fun i ↦ part_types e (hv i) r

theorem joined_feasible (c : Rules n) (e : Packing w m) (i : Fin n) (y : Others i m) :
    (c.joined e i y).IsFeasibleOn (bidderTypes (c.prior m)) := by
  have h (r : Fin q) : (c.localRule e r i y).IsFeasibleOn (bidderTypes (c.prior (w r))) :=
    mechanism (c.supports_prior (w r)) i _
  refine ⟨fun x hx ↦ ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, ?_⟩, fun x hx z hz ↦ ?_⟩
  · exact ((h _).1 _ (part_types e hx (e.symm j).1)).1.1 (e.symm j).2
  · exact ((h _).1 _ (part_types e hx (e.symm j).1)).1.2 (e.symm j).2
  · rw [joined_utility]
    exact sum_nonneg fun r _ ↦ ((h r).1 _ (part_types e hx r)).2
  · rw [joined_utility, joined_utility]
    exact sum_le_sum fun r _ ↦ (h r).2 _ (part_types e hx r) _ (part_types e hz r)

theorem joined_admissible (c : Rules n) (e : Packing w m) :
    (c.joined e).IsAdmissible (c.prior m) := by
  refine ⟨?_, ?_, fun v hv ↦ ⟨fun i ↦ c.joined_feasible e i _, fun j ↦ ?_, fun i ↦ ?_⟩⟩
  · refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    have h := (c.measurable_allocation _).comp ((cut_measurable e (e.symm j).1).comp
      (show Measurable (fun v : reportProfiles n (c.prior m) ↦ v.val) from measurable_subtype_coe))
    exact (h.eval (a := i)).eval (a := (e.symm j).2)
  · refine Measurable.of_eval fun i ↦ ?_
    simp_rw [joined_money]
    exact univ.measurable_sum fun r _ ↦ ((c.measurable_payment (w r)).comp
      ((cut_measurable e r).comp measurable_subtype_coe)).eval
  · simp_rw [joined_alloc]
    exact ((c.admissible_prior _).2.2 _ (cut_types e hv (e.symm j).1)).2.1 (e.symm j).2
  · rw [joined_money]
    exact sum_nonneg fun r _ ↦ ((c.admissible_prior _).2.2 _ (cut_types e hv r)).2.2 i

theorem selected (μ : Measure ℝ) [IsProbabilityMeasure μ] {h : ℕ}
    (f : Fin h → Fin m) (hf : Function.Injective f) :
    MeasurePreserving (fun x : Row m ↦ fun j ↦ x (f j))
      (Measure.pi (fun _ ↦ μ)) (Measure.pi (fun _ ↦ μ)) := by
  have hm : Measurable fun x : Row m ↦ fun j ↦ x (f j) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (f j)
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let t := Function.extend f s (fun _ ↦ Set.univ)
  have he : (fun x : Row m ↦ fun j ↦ x (f j)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext x
    refine ⟨fun hx j _ ↦ ?_, fun hx j _ ↦ ?_⟩
    · by_cases h : ∃ a, f a = j
      · obtain ⟨a, rfl⟩ := h
        simpa only [t, hf.extend_apply] using hx a (Set.mem_univ _)
      · simp [t, Function.extend_apply' _ _ _ h]
    · simpa only [t, hf.extend_apply] using hx (f j) (Set.mem_univ _)
  rw [he, Measure.pi_pi, ← prod_subset (subset_univ (univ.image f))
    (fun j _ hj ↦ ?_), prod_image hf.injOn]
  · simp only [t, hf.extend_apply]
  · have hn : ¬∃ a, f a = j := fun ⟨a, e⟩ ↦ hj (mem_image.mpr ⟨a, mem_univ _, e⟩)
    simp [t, Function.extend_apply' _ _ _ hn]

theorem cut_law (c : Rules n) (e : Packing w m) (r : Fin q) :
    MeasurePreserving (cut (n := n) e r) (c.law n m) (c.law n (w r)) :=
  measurePreserving_pi _ _ (f := fun _ ↦ part e r)
    (fun _ ↦ selected _ (fun a ↦ e ⟨r, a⟩) (fun _ _ h ↦
      eq_of_heq (Sigma.mk.inj (e.injective h)).2))

def total (c : Rules n) (e : Packing w m) : RV (Profile n m) :=
  ∑ r, (c.receipts (w r)).comp (cut e r) (cut_measurable _ _)

theorem total_eq (hp : c.Prices) (e : Packing w m) {v : Profile n m}
    (hv : v ∈ reportProfiles n (c.prior m)) :
    c.total e v = ∑ i, (c.joined e).payment v i := by
  simp only [total, rv_sum_apply, SimpleFunc.coe_comp, Function.comp_apply, joined_money]
  rw [sum_comm (f := fun i r ↦ (c.auction (w r)).payment (cut e r v) i)]
  exact sum_congr rfl fun r _ ↦ receipts_eq hp
    (fun i j ↦ c.support_bound (cut_types e hv r i j))

theorem joined_nonneg (c : Rules n) (e : Packing w m) (v : Profile n m) (i : Fin n) :
    0 ≤ (c.joined e).payment v i := by
  rw [joined_money]
  exact sum_nonneg fun r _ ↦ by
    rw [payment_eq]
    exact c.charge_nonneg _ _

theorem achieved (hp : c.Prices) (e : Packing w m) :
    ENNReal.ofReal (E (c.law n m) (c.total e)) ≤ optimalDSICRevenue n (c.prior m) := by
  have h : 0 ≤ᵐ[c.law n m] (c.total e : Profile n m → ℝ) :=
    (c.ae_report n m).mono fun v hv ↦ (total_eq hp e hv).symm ▸
      (sum_nonneg fun i _ ↦ c.joined_nonneg e v i)
  rw [E, ofReal_integral_eq_lintegral_ofReal (c.total e).integrable_of_isFiniteMeasure h]
  refine le_trans ?_ (le_iSup
    (fun A : {A : Auction n m // A.IsAdmissible (c.prior m)} ↦
      ∫⁻ v in reportProfiles n (c.prior m), ∑ i, ENNReal.ofReal (A.val.payment v i)
        ∂profilePrior n (c.prior m)) ⟨c.joined e, c.joined_admissible e⟩)
  rw [prior_eq, Measure.restrict_eq_self_of_ae_mem (c.ae_report n m)]
  exact lintegral_mono_ae ((c.ae_report n m).mono fun v hv ↦ by
    rw [total_eq hp e hv, ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ c.joined_nonneg e v i)])

theorem comp_expectation {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β}
    (h : MeasurePreserving f μ ν) (g : RV β) (hf : Measurable f) :
    E μ (g.comp f hf) = E ν g := by
  simp only [E, SimpleFunc.coe_comp, Function.comp_apply]
  exact comp_mean h g.measurable

theorem packed_mean (c : Rules n) (e : Packing w m) :
    E (c.law n m) (c.total e) = ∑ r, E (c.law n (w r)) (c.receipts (w r)) := by
  rw [total, E_sum]
  exact sum_congr rfl fun r _ ↦
    comp_expectation (c.cut_law e r) (c.receipts (w r)) (cut_measurable e r)

theorem packed_lower (hp : c.Prices) (e : Packing w m) {R : ℝ}
    (hb : ∀ r, (w r : ℝ) * R ≤ E (c.law n (w r)) (c.receipts (w r))) :
    ENNReal.ofReal (m * R) ≤ optimalDSICRevenue n (c.prior m) := by
  have hc : ∑ r, w r = m := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr e
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (achieved hp e)
  rw [packed_mean, ← show (∑ r, (w r : ℝ)) = m by rw [← Nat.cast_sum, hc], sum_mul]
  exact sum_le_sum fun r _ ↦ hb r

/-- Lower bound in the precise model of the PR, conditional only on a real-valued estimate
for each block. -/
theorem insufficient (hp : c.Prices) (e : Packing w m) (hm : 0 < m) {a : ℝ}
    (hb : ∀ r, (w r : ℝ) * (c.W n + a) ≤ E (c.law n (w r)) (c.receipts (w r)))
    {k : ℕ} (hk : (k : ℝ) < a) : ¬Suffices n m k := by
  have ha := lt_of_le_of_lt (Nat.cast_nonneg k) hk
  have hw := W_pos hp n
  have hlt : ENNReal.ofReal (m * (c.W n + k)) < ENNReal.ofReal (m * (c.W n + a)) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (mul_lt_mul_of_pos_left (add_lt_add_right hk _) (by positivity))
  exact fun h ↦ ((extra_bidders hp k m).trans_lt (hlt.trans_le (packed_lower hp e hb))).not_ge
    (h (c.prior m) (fun _ ↦ c.regular_marginal))

end Rules
end PricePair

end
end

/-
Uniform numerical estimates for the lower bound
-/

section
open MeasureTheory Finset Filter Arxiv.«2403.03937»
open scoped ENNReal Classical Topology

noncomputable section
namespace PricePair

variable {n m : ℕ}

namespace Rules

variable (c : Rules n)

variable {b h : ℕ}

/-- The block sizes and the order of prices in the lower-bound construction. -/
structure Scale (c : Rules n) (b : ℕ) : Prop where
  n_large : 40000000000 ≤ n
  b_low : 2 ≤ b
  b_high : b * 10000000000 ≤ n
  base_eq : c.B = 2500 * n
  cap_eq : c.L = 50 * n
  diff_eq : c.d = 1000 * Real.sqrt (n * (b : ℝ))
  front_eq : c.front.card = n / 2

structure Size (b h : ℕ) : Prop where
  two : 2 ≤ h
  lower : b ≤ 3 * h
  upper : h ≤ b

theorem choose_rules (hn : 40000000000 ≤ n) (hb : 2 ≤ b) (hbn : b * 10000000000 ≤ n) :
    ∃ c : Rules n, c.Scale b := by
  have h0 : 0 < n := by omega
  have h1 : 0 < b := by omega
  obtain ⟨a, _, ha⟩ := exists_subset_card_eq (show n / 2 ≤ (univ : Finset (Fin n)).card by
      rw [card_univ, Fintype.card_fin]
      omega)
  exact ⟨⟨a, 2500 * n, 50 * n, 1000 * Real.sqrt (n * (b : ℝ)),
    by positivity, by positivity, by positivity⟩, hn, hb, hbn, rfl, rfl, rfl, ha⟩

namespace Scale
variable {c}

theorem n_real (H : c.Scale b) : 40000000000 ≤ (n : ℝ) := by exact_mod_cast H.n_large

theorem b_real (H : c.Scale b) : 2 ≤ (b : ℝ) := by exact_mod_cast H.b_low

theorem b_upper (H : c.Scale b) : (b : ℝ) * 10000000000 ≤ n := by
  exact_mod_cast H.b_high

theorem n_pos (H : c.Scale b) : 0 < (n : ℝ) := by linarith only [H.n_real]

theorem square (H : c.Scale b) : c.d ^ 2 = 1000000 * n * (b : ℝ) := by
  rw [H.diff_eq, mul_pow, Real.sq_sqrt (by positivity)]
  ring

theorem d_low (H : c.Scale b) : 100000000 ≤ c.d := by
  have h : (n : ℝ) * 2 ≤ n * (b : ℝ) := mul_le_mul_of_nonneg_left H.b_real H.n_pos.le
  nlinarith only [H.n_real, H.square, h, c.spread]

theorem d_high (H : c.Scale b) : c.d ≤ (n : ℝ) / 100 := by
  have h := mul_le_mul_of_nonneg_left H.b_upper H.n_pos.le
  nlinarith only [H.n_pos, H.square, h, c.spread]

theorem ns (H : c.Scale b) : 100 ≤ n * c.s := by
  rw [s, mul_one_div, le_div_iff₀ c.spread]
  linarith only [H.d_high]

theorem s_high (H : c.Scale b) : c.s ≤ 1 / 100000000 :=
  one_div_le_one_div_of_le (by norm_num) H.d_low

theorem std (H : c.Scale b) : n * (b : ℝ) * c.s ^ 2 = 1 / 1000000 := by
  have h : c.d * c.s = 1 := mul_div_cancel₀ _ c.spread.ne'
  have he := congrArg (· ^ 2) h
  rw [mul_pow, H.square, one_pow] at he
  linarith only [he]

theorem h_low (H : c.Scale b) (hh : Size b h) :
    1 / 3000000 ≤ n * (h : ℝ) * c.s ^ 2 := by
  have h0 : (b : ℝ) ≤ 3 * h := by exact_mod_cast hh.lower
  have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h0 H.n_pos.le)
    (sq_nonneg c.s)
  linarith only [H.std, hx]

theorem h_high (H : c.Scale b) (hh : Size b h) :
    n * (h : ℝ) * c.s ^ 2 ≤ 1 / 1000000 := by
  rw [← H.std]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh.upper) H.n_pos.le) (sq_nonneg c.s)

theorem prices (H : c.Scale b) : c.Prices := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [H.base_eq, H.n_pos]
  · linarith only [H.d_low]
  · linarith only [H.d_high, H.cap_eq, H.n_pos]
  · have hh : c.B / c.d ≤ c.B / 100000000 :=
      div_le_div_of_nonneg_left c.base (by norm_num) H.d_low
    linarith only [hh, H.base_eq, H.n_real, H.cap_eq]

theorem mark (H : c.Scale b) : c.u ≤ 103 / 100 * c.s := by
  have ht : 0 < c.B - c.L := by linarith only [H.n_pos, H.base_eq, H.cap_eq]
  rw [u, tail_mark H.prices, div_le_iff₀ ht, s]
  have hd := c.spread
  field_simp
  linarith only [H.n_pos, H.base_eq, H.d_high, H.cap_eq]

theorem front_low (H : c.Scale b) : (n : ℝ) / 3 ≤ c.front.card := by
  have hn := H.n_large
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3), H.front_eq]
  exact_mod_cast (show n ≤ n / 2 * 3 by omega)

theorem reserve_low (H : c.Scale b) : (n : ℝ) / 2 ≤ c.frontᶜ.card := by
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), card_compl, Fintype.card_fin, H.front_eq]
  exact_mod_cast (show n ≤ (n - n / 2) * 2 by omega)

theorem h_s (H : c.Scale b) (hh : Size b h) : (h : ℝ) * c.s ≤ 1 / 100000000 := by
  have he := mul_le_mul_of_nonneg_right H.ns (mul_nonneg (Nat.cast_nonneg h) c.s_pos.le)
  linarith only [H.h_high hh, he]

theorem h_u (H : c.Scale b) (hh : Size b h) : (h : ℝ) * c.u ≤ 103 / 10000000000 := by
  have he := mul_le_mul_of_nonneg_left H.mark (Nat.cast_nonneg h)
  linarith only [H.h_s hh, he]

theorem risk (H : c.Scale b) (hh : Size b h) :
    h * c.u + 2 * n * (1 / c.L + h * c.u ^ 2) ≤ 1 / 20 := by
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c.u_nonneg H.mark 2)
    (mul_nonneg H.n_pos.le (Nat.cast_nonneg h))
  have ht : (n : ℝ) * (1 / c.L) = 1 / 50 := by
    rw [H.cap_eq]
    have hn := H.n_pos
    field_simp
  linarith only [he, ht, H.h_high hh, H.h_u hh]

theorem exp_decay {x : ℝ} (hx : 100 ≤ x) :
    x * Real.exp (-(x / 2)) ≤ 100 / (2 : ℝ) ^ 50 := by
  have h1 : (2 : ℝ) ^ 50 ≤ Real.exp 50 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (show 2 ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 50
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    norm_num
    exact h
  have h2 : x ≤ 100 * Real.exp (x / 2 - 50) := by
    linarith only [hx, Real.add_one_le_exp (x / 2 - 50)]
  have h3 := mul_le_mul h2 h1 (by positivity)
    (mul_nonneg (by norm_num) (Real.exp_pos _).le)
  rw [mul_assoc, ← Real.exp_add, sub_add_cancel] at h3
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  exact h3

theorem zero_pass (H : c.Scale b) :
    (1 - c.s) ^ c.frontᶜ.card ≤ Real.exp (-(n * c.s / 2)) := by
  have hle : 1 - c.s ≤ Real.exp (-c.s) := by linarith only [Real.add_one_le_exp (-c.s)]
  have hz : 0 ≤ 1 - c.s := by linarith only [H.s_high]
  refine (pow_le_pow_left₀ hz hle c.frontᶜ.card).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right H.reserve_low c.s_pos.le]

theorem loss_zero (H : c.Scale b) (hh : Size b h) :
    c.B * (1 - c.s) ^ c.frontᶜ.card ≤ 1 / 1000 * n * h * c.s := by
  refine le_trans (mul_le_mul_of_nonneg_left H.zero_pass c.base) ?_
  rw [H.base_eq]
  apply le_of_mul_le_mul_right _ c.s_pos
  linarith only [exp_decay H.ns, H.h_low hh]

theorem loss_three (H : c.Scale b) (hh : Size b h) :
    c.B * (1 / 2 * (n * (h * (h * c.u ^ 3)))) ≤ 2 / 1000 * n * h * c.s := by
  rw [H.base_eq]
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c.u_nonneg H.mark 3)
    (show 0 ≤ (n : ℝ) ^ 2 * (h : ℝ) ^ 2 by positivity)
  have ht := mul_nonneg (mul_nonneg H.n_pos.le (Nat.cast_nonneg h)) c.s_pos.le
  have h2 := mul_le_mul_of_nonneg_right (H.h_high hh) ht
  linarith only [h1, h2, ht]

theorem loss_cap (H : c.Scale b) (h : ℕ) :
    c.B * (n * (h * (c.u ^ 2 * (1 / c.L)))) ≤ 1 / 10000 * n * h * c.s := by
  have he : c.B * (1 / c.L) = 50 := by
    rw [H.base_eq, H.cap_eq]
    have hn := H.n_pos
    field_simp
    ring
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c.u_nonneg H.mark 2)
    (mul_nonneg H.n_pos.le (Nat.cast_nonneg h))
  have ht := mul_nonneg (mul_nonneg H.n_pos.le (Nat.cast_nonneg h)) c.s_pos.le
  have h2 := mul_le_mul_of_nonneg_right H.s_high ht
  have h3 := congrArg (fun z : ℝ ↦ z * n * h * c.u ^ 2) he
  linarith only [h1, h2, ht, h3]

theorem loss_bound (H : c.Scale b) (hh : Size b h) :
    c.B * ((1 - c.s) ^ c.frontᶜ.card + 1 / 2 * (n * (h * (h * c.u ^ 3))) +
      n * (h * (c.u ^ 2 * (1 / c.L)))) ≤ 31 / 10000 * n * h * c.s := by
  linarith only [H.loss_zero hh, H.loss_three hh, H.loss_cap h]

theorem revenue (H : c.Scale b) (hh : Size b h) :
    h * (c.W n + (n : ℝ) * h * c.s / 400) ≤ E (c.law n h) (c.receipts h) :=
  mean_receipts H.prices h hh.two (H.risk hh) H.mark H.front_low (H.loss_bound hh)

theorem rate (H : c.Scale b) (hh : Size b h) (hm : m ≤ 20000000000 * b) :
    1 / 1000000000000 * Real.sqrt (n * (m : ℝ)) ≤ (n : ℝ) * h * c.s / 400 := by
  have hm' : (m : ℝ) ≤ 20000000000 * b := by exact_mod_cast hm
  have hb : (n : ℝ) * m ≤ (200 * c.d) ^ 2 := by
    linarith only [H.square, mul_le_mul_of_nonneg_left hm' H.n_pos.le, sq_nonneg c.d]
  have hx := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_sq (mul_nonneg (by norm_num) c.spread.le)] at hx
  have hd : c.d * c.s = 1 := mul_div_cancel₀ _ c.spread.ne'
  have hh' : (b : ℝ) ≤ 3 * h := by exact_mod_cast hh.lower
  apply le_of_mul_le_mul_right _ c.spread
  linarith only [mul_le_mul_of_nonneg_right hx c.spread.le, H.square,
    mul_le_mul_of_nonneg_left hh' H.n_pos.le, sq_nonneg c.d,
    congrArg (fun x : ℝ ↦ x * n * h) hd]

theorem block_lower (H : c.Scale b) (hh : Size b h) (hm : m ≤ 20000000000 * b) :
    h * (c.W n + 1 / 1000000000000 * Real.sqrt (n * (m : ℝ))) ≤
      E (c.law n h) (c.receipts h) :=
  (mul_le_mul_of_nonneg_left (add_le_add le_rfl (H.rate hh hm))
    (Nat.cast_nonneg h)).trans (H.revenue hh)

end Scale

theorem split_sum (hb : 2 ≤ b) (hm : b ≤ m) (hsmall : m = b ∨ 4 ≤ b) :
    ∃ q : ℕ, ∃ w : Fin q → ℕ, (∑ r, w r) = m ∧ ∀ r, Size b (w r) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases he : m = b
    · exact ⟨1, fun _ ↦ b, by simp [he], fun _ ↦ (show Size b b from ⟨hb, by omega, le_rfl⟩)⟩
    have hb' := hsmall.resolve_left he
    by_cases ht : 2 * b ≤ m
    · obtain ⟨q, w, hs, hw⟩ := ih (m - b) (by omega) (by omega) (Or.inr hb')
      refine ⟨q + 1, Fin.cons b w, ?_, ?_⟩
      · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hs]
        omega
      · rw [Fin.forall_fin_succ]
        simpa only [Fin.cons_zero, Fin.cons_succ] using
          And.intro (show Size b b from ⟨hb, by omega, le_rfl⟩) hw
    · refine ⟨2, ![m / 2, m - m / 2], ?_, ?_⟩
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      · rw [Fin.forall_fin_two]
        exact ⟨show Size b (m / 2) from ⟨by omega, by omega, by omega⟩,
          show Size b (m - m / 2) from ⟨by omega, by omega, by omega⟩⟩

theorem packing_exists (hb : 2 ≤ b) (hm : b ≤ m) (hsmall : m = b ∨ 4 ≤ b) :
    ∃ q : ℕ, ∃ w : Fin q → ℕ, Nonempty (Packing w m) ∧ ∀ r, Size b (w r) := by
  obtain ⟨q, w, hs, hw⟩ := split_sum hb hm hsmall
  exact ⟨q, w, ⟨Fintype.equivOfCardEq (by
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin] using hs)⟩, hw⟩

end Rules

/-- Any smaller number of extra bidders fails in one regular product market. -/
theorem lower_bound {k : ℕ} (hn : 40000000000 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n)
    (hk : (k : ℝ) < 1 / 1000000000000 * Real.sqrt (n * (m : ℝ))) :
    ¬Suffices n m k := by
  let b := min m (n / 10000000000)
  have hb : 2 ≤ b := by
    unfold b
    omega
  have hbm : b ≤ m := min_le_left _ _
  have hbs : m = b ∨ 4 ≤ b := by
    unfold b
    omega
  have hbn : b * 10000000000 ≤ n := by
    unfold b
    omega
  have hmb : m ≤ 20000000000 * b := by
    unfold b
    omega
  obtain ⟨c, H⟩ := Rules.choose_rules hn hb hbn
  obtain ⟨q, w, ⟨e⟩, hw⟩ := Rules.packing_exists hb hbm hbs
  exact Rules.insufficient H.prices e (by omega) (fun r ↦ H.block_lower (hw r) hmb) hk

theorem lower_for_sufficient {k : ℕ} (hn : 40000000000 ≤ n) (hm : 2 ≤ m)
    (hmn : m ≤ n) (hk : Suffices n m k) :
    1 / 1000000000000 * Real.sqrt (n * (m : ℝ)) ≤ k :=
  le_of_not_gt fun h ↦ lower_bound hn hm hmn h hk

end PricePair

end
end

/-
Quantile sampling for independent, possibly atomic values
-/

section
open MeasureTheory Set Filter Arxiv.«2403.03937»
open scoped ENNReal Classical Topology

noncomputable section
namespace PricePair.Upper

variable {n m : ℕ}

abbrev I := Ioo (0 : ℝ) 1

abbrev U := PricePair.Rules.U

abbrev Marg := ProbabilityMeasure ℝ

abbrev reg := IsNonnegativeRegular

abbrev V := upperTailQuantile

variable {F : Marg} {x y q : ℝ}

theorem atomlessU (t : ℝ) : U {t} = 0 := measure_singleton t

theorem ae_open : ∀ᵐ q ∂U, q ∈ I := ae_restrict_mem measurableSet_Ioo

theorem Iprob (h : x ∈ Icc (0 : ℝ) 1) : U (Ioo 0 x) = ENNReal.ofReal x := by
  rw [U, Rules.U, Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo_right h.2), Real.volume_Ioo, sub_zero]

theorem Iprob' (h : x ∈ Icc (0 : ℝ) 1) : U (Iic x) = ENNReal.ofReal x := by
  have he : Iic x =ᵐ[U] Ioo 0 x := (Iio_ae_eq_Iic (μ := U) (a := x)).symm.trans
    (ae_open.mono fun _ ha ↦ ⟨fun h ↦ ⟨ha.1, h⟩, fun h ↦ h.2⟩)
  exact (measure_congr he).trans (Iprob h)

def prices (F : Marg) (q : ℝ) :=
  {p : ℝ | 0 ≤ p ∧ ENNReal.ofReal q ≤ (F : Measure ℝ) (Ici p)}

theorem zero_mem (hF : reg F) (hq : q ∈ I) : 0 ∈ prices F q :=
  ⟨le_rfl, hF.1.symm ▸ (show ENNReal.ofReal q ≤ 1 by
    simpa using ENNReal.ofReal_le_ofReal hq.2.le)⟩

theorem price_bdd (F : Marg) (hq : 0 < q) : BddAbove (prices F q) := by
  have hm : Antitone (Ici : ℝ → Set ℝ) := fun _ _ h ↦ Ici_subset_Ici.mpr h
  have he := tendsto_measure_iInter_atTop (μ := (F : Measure ℝ))
    (fun _ ↦ measurableSet_Ici.nullMeasurableSet) hm ⟨0, measure_ne_top _ _⟩
  have he' : (⋂ x : ℝ, Ici x) = ∅ :=
    eq_empty_of_forall_notMem fun a ha ↦
      (show ¬a + 1 ≤ a by linarith) (mem_iInter.mp ha (a+1))
  rw [he', measure_empty] at he
  obtain ⟨t, ht⟩ := (he.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hq))).exists
  exact ⟨t, fun p hp ↦ le_of_not_gt fun h ↦
    ht.not_ge (hp.2.trans (measure_mono (Ici_subset_Ici.mpr h.le)))⟩

theorem V_nonneg (hF : reg F) (hq : q ∈ I) : 0 ≤ V F q :=
  le_csSup (price_bdd F hq.1) (zero_mem hF hq)

theorem V_mem (hF : reg F) (hq : q ∈ I) : V F q ∈ prices F q := by
  obtain ⟨u, hu, hu', ht⟩ := exists_seq_strictMono_tendsto (V F q)
  have hh : (⋂ i, Ici (u i)) = Ici (V F q) := by
    ext x
    exact ⟨fun h ↦ le_of_tendsto ht (Eventually.of_forall fun i ↦ mem_iInter.mp h i),
      fun h ↦ mem_iInter.mpr fun i ↦ (hu' i).le.trans h⟩
  have he := tendsto_measure_iInter_atTop (μ := (F : Measure ℝ))
    (fun i ↦ (measurableSet_Ici (a := u i)).nullMeasurableSet)
    (fun _ _ h ↦ Ici_subset_Ici.mpr (hu.monotone h)) ⟨0, measure_ne_top _ _⟩
  rw [hh] at he
  refine ⟨V_nonneg hF hq, ge_of_tendsto he (Eventually.of_forall fun i ↦ ?_)⟩
  obtain ⟨t, ht', hlt⟩ := exists_lt_of_lt_csSup (s := prices F q) ⟨0, zero_mem hF hq⟩ (hu' i)
  exact ht'.2.trans (measure_mono (Ici_subset_Ici.mpr hlt.le))

theorem quantile_ge (hF : reg F) (hq : q ∈ I) (t : ℝ) :
    t ≤ V F q ↔ ENNReal.ofReal q ≤ (F : Measure ℝ) (Ici t) :=
  ⟨fun h ↦ (V_mem hF hq).2.trans (measure_mono (Ici_subset_Ici.mpr h)),
    fun h ↦ (le_total t 0).elim (fun h ↦ h.trans (V_nonneg hF hq))
      (fun ht ↦ le_csSup (price_bdd F hq.1) ⟨ht, h⟩)⟩

theorem V_anti (hF : reg F) : AntitoneOn (V F) I :=
  fun _ hx _ hy h ↦ (quantile_ge hF hx _).mpr
    ((ENNReal.ofReal_le_ofReal h).trans (V_mem hF hy).2)

theorem V_support (hF : reg F) (hq : q ∈ I) : V F q ∈ (F : Measure ℝ).support := by
  rw [Measure.mem_support_iff_forall]
  intro s hs
  obtain ⟨ε, hε, hi⟩ := Metric.mem_nhds_iff.mp hs
  by_contra! hz
  have sub : Ici (V F q) ⊆ s ∪ Ici (V F q + ε) := by
    intro t ht
    rcases lt_or_ge t (V F q + ε) with he | he
    · exact Or.inl (hi (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht)]
        linarith only [he]))
    · exact Or.inr he
  have he := ((V_mem hF hq).2.trans (measure_mono sub)).trans (measure_union_le _ _)
  rw [nonpos_iff_eq_zero.mp hz, zero_add] at he
  exact (lt_add_of_pos_right (V F q) hε).not_ge ((quantile_ge hF hq _).mpr he)

def clip (t : ℝ) := if t ∈ I then t else 1 / 2

theorem clip_in (t : ℝ) : clip t ∈ I := by
  unfold clip
  split
  · assumption
  · norm_num [I]

theorem clip_eq (h : q ∈ I) : clip q = q := ite_eq_left h

theorem measurable_clip : Measurable clip :=
  Measurable.ite measurableSet_Ioo measurable_id measurable_const

def draw (F : Marg) (t : ℝ) : ℝ := V F (clip t)

theorem measurable_clipped {f : ℝ → ℝ} (h : AntitoneOn f I) :
    Measurable (fun q ↦ f (clip q)) := by
  have hm : Antitone (fun q : I ↦ f q) := fun x y hxy ↦ h x.2 y.2 hxy
  exact hm.measurable.comp (measurable_clip.subtype_mk (h := clip_in))

theorem measurable_draw (hF : reg F) : Measurable (draw F) := by
  exact measurable_clipped (V_anti hF)

theorem draw_ge (hF : reg F) (hq : q ∈ I) (t : ℝ) :
    t ≤ draw F q ↔ q ≤ (F : Measure ℝ).real (Ici t) := by
  rw [draw, clip_eq hq, quantile_ge hF hq, measureReal_def,
    ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]

theorem draw_law (hF : reg F) : MeasurePreserving (draw F) U (F : Measure ℝ) := by
  refine ⟨measurable_draw hF, Measure.ext_of_Ici _ _ fun t ↦ ?_⟩
  rw [Measure.map_apply (measurable_draw hF) measurableSet_Ici, measure_congr
    (show draw F ⁻¹' Ici t =ᵐ[U] Iic ((F : Measure ℝ).real (Ici t)) from
      ae_open.mono (fun q hq ↦ (draw_ge hF hq t))),
    Iprob' ⟨measureReal_nonneg, measureReal_le_one⟩, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem draw_nonneg (hF : reg F) (q : ℝ) : 0 ≤ draw F q := V_nonneg hF (clip_in q)
theorem draw_support (hF : reg F) (q : ℝ) :
    draw F q ∈ (F : Measure ℝ).support := V_support hF (clip_in q)

abbrev D (m : ℕ) : Measure (Fin m → ℝ) := Measure.pi fun _ ↦ U
abbrev Q (n m : ℕ) : Measure (Profile n m) := Measure.pi fun _ ↦ D m

def inBox (v : Profile n m) := ∀ i j, v i j ∈ I

theorem ae_box (n m : ℕ) : ∀ᵐ v ∂Q n m, inBox v :=
  ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    ((measurePreserving_eval (fun _ ↦ U) j).comp
      (measurePreserving_eval (fun _ ↦ D m) i)).quasiMeasurePreserving.ae ae_open

def outcomes (F : Fin m → Marg) (v : Profile n m) : Profile n m :=
  fun i j ↦ draw (F j) (v i j)

variable {G : Fin m → Marg}

theorem outcomes_law (hG : ∀ j, reg (G j)) (n : ℕ) :
    MeasurePreserving (outcomes G) (Q n m) (profilePrior n G) :=
  measurePreserving_pi _ _ (f := fun _ (x : Fin m → ℝ) j ↦ draw (G j) (x j))
    (fun _ ↦ measurePreserving_pi _ _ (f := fun j ↦ draw (G j)) (fun j ↦ draw_law (hG j)))

theorem outcomes_in (hG : ∀ j, reg (G j)) (v : Profile n m) :
    outcomes G v ∈ reportProfiles n G :=
  fun i j ↦ draw_support (hG j) (v i j)

def report (hG : ∀ j, reg (G j)) (v : Profile n m) : reportProfiles n G :=
  ⟨outcomes G v, outcomes_in hG v⟩

theorem measurable_report (hG : ∀ j, reg (G j)) (n : ℕ) :
    Measurable (report (n := n) hG) := (outcomes_law hG n).measurable.subtype_mk

def second (F : Marg) (v : Fin n → ℝ) : ℝ≥0∞ :=
  secondHighest (fun i ↦ draw F (v i))

def spa (n : ℕ) (F : Marg) : ℝ≥0∞ := ∫⁻ v, second F v ∂D n

theorem measurable_secondHighest (n : ℕ) : Measurable (secondHighest (n := n)) := by
  unfold secondHighest
  simp_rw [Finset.sup_eq_iSup]
  fun_prop

theorem measurable_second (hF : reg F) (n : ℕ) : Measurable (second (n := n) F) :=
  (measurable_secondHighest _).comp
    (Measurable.of_eval fun i ↦ (measurable_draw hF).comp (measurable_pi_apply i))

def col (j : Fin m) (v : Profile n m) := fun i ↦ v i j

theorem col_law (n : ℕ) (j : Fin m) : MeasurePreserving (col j) (Q n m) (D n) :=
  measurePreserving_pi _ _ (f := fun _ (x : Fin m → ℝ) ↦ x j) fun _ ↦
    measurePreserving_eval (fun _ ↦ U) j

theorem separate_eq (hG : ∀ j, reg (G j)) (n : ℕ) :
    separateSecondPriceRevenue n G = ∑ j, spa n (G j) := by
  have hm (j : Fin m) : Measurable fun v : Profile n m ↦ secondHighest (col j v) :=
    (measurable_secondHighest n).comp (col_law n j).measurable
  have h : Measurable fun v : Profile n m ↦ ∑ j, secondHighest (col j v) :=
    Finset.univ.measurable_sum fun j _ ↦ hm j
  refine ((outcomes_law hG n).lintegral_comp h).symm.trans ?_
  change (∫⁻ v, ∑ j, second (G j) (col j v) ∂Q n m) = _
  rw [lintegral_finsetSum _ (f := fun j v ↦ second (G j) (col j v))
    (fun j _ ↦ (measurable_second (hG j) n).comp (col_law n j).measurable)]
  exact Finset.sum_congr rfl fun j _ ↦
    (col_law n j).lintegral_comp (measurable_second (hG j) n)

abbrev alloc (G : Fin m → Marg) (A : Auction n m) (i : Fin n) (j : Fin m)
    (v : Profile n m) := A.allocation (outcomes G v) i j

abbrev pay (G : Fin m → Marg) (A : Auction n m) (i : Fin n) (v : Profile n m) :=
  A.payment (outcomes G v) i

variable {A : Auction n m}

theorem measurable_alloc (hG : ∀ j, reg (G j)) (hA : A.IsAdmissible G)
    (i : Fin n) (j : Fin m) : Measurable (alloc G A i j) :=
  ((hA.1.comp (measurable_report hG n)).eval (a := i)).eval (a := j)

theorem measurable_pay (hG : ∀ j, reg (G j)) (hA : A.IsAdmissible G)
    (i : Fin n) : Measurable (pay G A i) :=
  (hA.2.1.comp (measurable_report hG n)).eval (a := i)

theorem pay_nonneg (hG : ∀ j, reg (G j)) (hA : A.IsAdmissible G)
    (i : Fin n) (v : Profile n m) : 0 ≤ pay G A i v :=
  (hA.2.2 _ (outcomes_in hG v)).2.2 i

theorem cap_alloc (hG : ∀ j, reg (G j)) (hA : A.IsAdmissible G)
    (j : Fin m) (v : Profile n m) : ∑ i, alloc G A i j v ≤ 1 :=
  (hA.2.2 _ (outcomes_in hG v)).2.1 j

theorem alloc_unit (hG : ∀ j, reg (G j)) (hA : A.IsAdmissible G)
    (i : Fin n) (j : Fin m) (v : Profile n m) : alloc G A i j v ∈ Icc (0 : ℝ) 1 :=
  have h := (((hA.2.2 _ (outcomes_in hG v)).1 i).1 _ (outcomes_in hG v i)).1
  ⟨h.1 j, h.2 j⟩

theorem reduction (hG : ∀ j, reg (G j)) (n N : ℕ)
    (hb : ∀ A : Auction n m, A.IsAdmissible G →
      (∑ i, ∫⁻ v, ENNReal.ofReal (pay G A i v) ∂Q n m) ≤ ∑ j, spa N (G j)) :
    optimalDSICRevenue n G ≤ separateSecondPriceRevenue N G := by
  rw [separate_eq hG, optimalDSICRevenue]
  refine iSup_le fun A ↦ ?_
  refine le_trans (lintegral_mono' Measure.restrict_le_self le_rfl) ?_
  rw [← (outcomes_law hG n).map_eq]
  refine (lintegral_map_le _ (outcomes_law hG n).measurable.aemeasurable).trans ?_
  change (∫⁻ v, ∑ i, ENNReal.ofReal (pay G A.val i v) ∂Q n m) ≤ _
  rw [lintegral_finsetSum _ (fun i _ ↦ (measurable_pay hG A.property i).ennreal_ofReal)]
  exact hb A.val A.property

end PricePair.Upper

end
end

/-
Revenue curves and the endpoint term for unbounded regular distributions
-/

section
open MeasureTheory Set Filter Arxiv.«2403.03937»
open scoped ENNReal Classical Topology

noncomputable section
namespace PricePair.Upper

variable {n m : ℕ}

def R (F : Marg) (q : ℝ) : ℝ := q * V F q
def base (F : Marg) : ℝ := sInf ((fun q ↦ R F q / (1-q)) '' I)
def score (F : Marg) (q : ℝ) : ℝ :=
  max 0 (-derivWithin (-(R F)) (Ioi (clip q)) (clip q))

variable {F : Marg} {x y q r : ℝ}

theorem concave (hF : reg F) : ConcaveOn ℝ I (R F) := hF.2

theorem R_nonneg (hF : reg F) (hq : q ∈ I) : 0 ≤ R F q :=
  mul_nonneg hq.1.le (V_nonneg hF hq)

theorem score_nonneg (F : Marg) (q : ℝ) : 0 ≤ score F q := le_max_left _ _

theorem right_anti (hF : reg F) :
    AntitoneOn (fun q ↦ max 0 (-derivWithin (-(R F)) (Ioi q) q)) I := by
  have hm := (concave hF).neg.monotoneOn_rightDeriv
  rw [show interior I = I from isOpen_Ioo.interior_eq] at hm
  exact fun x hx y hy hxy ↦ max_le_max le_rfl (neg_le_neg (hm hx hy hxy))

theorem measurable_score (hF : reg F) : Measurable (score F) :=
  measurable_clipped (right_anti hF)

theorem score_anti (hF : reg F) : AntitoneOn (score F) I := by
  intro x hx y hy hxy
  simpa only [score, clip_eq hx, clip_eq hy] using right_anti hF hx hy hxy

theorem score_eq (hq : q ∈ I) (h : DifferentiableAt ℝ (R F) q) :
    score F q = max 0 (deriv (R F) q) := by
  rw [score, clip_eq hq]
  rw [h.neg.derivWithin (uniqueDiffWithinAt_Ioi q), h.hasDerivAt.neg.deriv, neg_neg]

theorem chord_end (hF : reg F) (hx : x ∈ I) (hy : y ∈ I) (h : x < y) :
    R F x * (1 - y) ≤ R F y * (1 - x) := by
  have ht : Tendsto (fun z : ℝ ↦ z) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (ht.sub tendsto_const_nhds))
    (tendsto_const_nhds.mul (ht.sub tendsto_const_nhds)) ?_
  filter_upwards [self_mem_nhdsWithin, ht.eventually (lt_mem_nhds hy.2)] with z hz hyz
  have hzi : z ∈ I := ⟨hy.1.trans hyz, hz⟩
  have he := (div_le_div_iff₀ (sub_pos.mpr hyz) (sub_pos.mpr h)).mp
    ((concave hF).slope_anti_adjacent hx hzi h hyz)
  linarith only [he, mul_nonneg (R_nonneg hF hzi) (sub_nonneg.mpr h.le)]

theorem ratio_mono (hF : reg F) : MonotoneOn (fun q ↦ R F q / (1-q)) I := by
  intro x hx y hy h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (div_le_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)).mpr
      (chord_end hF hx hy h)

theorem ratio_nn (hF : reg F) : ∀ t ∈ (fun q ↦ R F q / (1-q)) '' I, 0 ≤ t :=
  fun _ ⟨_, hq, he⟩ ↦ he ▸ div_nonneg (R_nonneg hF hq) (sub_nonneg.mpr hq.2.le)

theorem base_nonneg (hF : reg F) : 0 ≤ base F :=
  le_csInf ((nonempty_Ioo.mpr zero_lt_one).image _) (ratio_nn hF)

theorem base_limit (hF : reg F) : Tendsto (R F) (𝓝[>] 0) (𝓝 (base F)) := by
  have ht : Tendsto (fun q : ℝ ↦ q) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hb : Tendsto (fun q ↦ R F q / (1-q)) (𝓝[>] 0) (𝓝 (base F)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨t, ⟨u, hu, rfl⟩, h⟩ := exists_lt_of_csInf_lt
      ((nonempty_Ioo.mpr zero_lt_one).image (fun q ↦ R F q / (1-q)))
      (lt_add_of_pos_right (base F) hε)
    filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hu.1)] with q hq hqu
    have hqi : q ∈ I := ⟨hq, hqu.trans hu.2⟩
    have hl : base F ≤ R F q / (1-q) := csInf_le ⟨0, ratio_nn hF⟩ ⟨q, hqi, rfl⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hl), sub_lt_iff_lt_add']
    exact (ratio_mono hF hqi hu hqu.le).trans_lt h
  have hu := hb.mul (tendsto_const_nhds (x := (1 : ℝ)) |>.sub ht)
  rw [sub_zero, mul_one] at hu
  refine hu.congr' ?_
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with q hq
  exact div_mul_cancel₀ _ (sub_pos.mpr hq).ne'

theorem inside (hx : 0 < x) (hy : y < 1) : Icc x y ⊆ I :=
  fun _ h ↦ ⟨hx.trans_le h.1, h.2.trans_lt hy⟩

theorem R_lip (hF : reg F) (hx : 0 < x) (hy : y < 1) :
    ∃ K, LipschitzOnWith K (R F) (Icc x y) :=
  LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
    (((concave hF).locallyLipschitzOn isOpen_Ioo).mono (inside hx hy))

theorem R_ac (hF : reg F) (hx : 0 < x) (hy : y < 1) (hxy : x ≤ y) :
    AbsolutelyContinuousOnInterval (R F) x y := by
  obtain ⟨K, hK⟩ := R_lip hF hx hy
  rw [← uIcc_of_le hxy] at hK
  exact hK.absolutelyContinuousOnInterval

theorem V_lip (hF : reg F) (hx : 0 < x) (hy : y < 1) (hxy : x ≤ y) :
    ∃ K, LipschitzOnWith K (V F) (Icc x y) := by
  obtain ⟨K, hK⟩ := R_lip hF hx hy
  have hxi : x ∈ I := ⟨hx, hxy.trans_lt hy⟩
  have hn := V_nonneg hF hxi
  refine ⟨⟨(K + V F x) / x, by positivity⟩, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  have h := hK.dist_le_mul a ha b hb
  have he : a * (V F a - V F b) = (R F a - R F b) + V F b * (b-a) := by
    unfold R
    ring
  rw [Real.dist_eq, Real.dist_eq] at h ⊢
  change _ ≤ ((K : ℝ) + V F x) / x * |a-b|
  rw [div_mul_eq_mul_div, le_div_iff₀' hx, add_mul]
  have hbi := inside hx hy hb
  calc
    _ ≤ a * |V F a - V F b| := mul_le_mul_of_nonneg_right ha.1 (abs_nonneg _)
    _ = |(R F a - R F b) + V F b * (b-a)| := by
      rw [← he, abs_mul, abs_of_pos (hx.trans_le ha.1)]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h (by
      rw [abs_mul, abs_of_nonneg (V_nonneg hF hbi), abs_sub_comm b a]
      exact mul_le_mul_of_nonneg_right (V_anti hF hxi hbi hb.1) (abs_nonneg _)))

theorem tangent (hF : reg F) (hq : q ∈ I) (hd : DifferentiableAt ℝ (R F) q) :
    score F q ≤ R F q + (1-q) * deriv (R F) q := by
  rw [score_eq hq hd]
  refine max_le ?_ ?_
  · have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    refine ge_of_tendsto (tendsto_const_nhds.add ((ht.sub tendsto_const_nhds).mul
      tendsto_const_nhds)) ?_
    filter_upwards [self_mem_nhdsWithin, ht.eventually (lt_mem_nhds hq.2)] with t ht hqt
    have hti : t ∈ I := ⟨hq.1.trans hqt, ht⟩
    have he := (concave hF).slope_le_of_hasDerivAt hq hti hqt hd.hasDerivAt
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hqt)] at he
    linarith only [he, R_nonneg hF hti]
  · have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    suffices h : q * deriv (R F) q ≤ R F q by linarith only [h]
    have hl : Tendsto (fun t ↦ (q - t) * deriv (R F) q) (𝓝[>] 0) (𝓝 (q * deriv (R F) q)) :=
      by simpa using (tendsto_const_nhds (x := q) |>.sub ht).mul_const (deriv (R F) q)
    refine le_of_tendsto hl ?_
    filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hq.1)] with t ht htq
    have hti : t ∈ I := ⟨ht, htq.trans hq.2⟩
    have he := (concave hF).le_slope_of_hasDerivAt hti hq htq hd.hasDerivAt
    rw [slope_def_field, le_div_iff₀' (sub_pos.mpr htq)] at he
    exact he.trans (sub_le_self _ (R_nonneg hF hti))

/-- Integrate a derivative inequality without imposing integrability on the upper bound. -/
theorem compact_budget {k g w : ℝ → ℝ} (hxy : x ≤ y)
    (hac : AbsolutelyContinuousOnInterval w x y) (hw : 0 ≤ w y)
    (hk : IntegrableOn k (Ioo x y)) (hkn : ∀ t ∈ Ioo x y, 0 ≤ k t)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo x y), k t + deriv w t ≤ g t) :
    (∫⁻ t in Ioo x y, ENNReal.ofReal (k t)) + ENNReal.ofReal (w y) ≤
      (∫⁻ t in Ioo x y, ENNReal.ofReal (g t)) + ENNReal.ofReal (w x) := by
  have hi : IntegrableOn (deriv w) (Ioo x y) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mp hac.intervalIntegrable_deriv
  have he : (∫ t in Ioo x y, deriv w t) = w y - w x := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hxy]
    exact hac.integral_deriv_eq_sub
  have hn : 0 ≤ᵐ[volume.restrict (Ioo x y)] k :=
    (ae_restrict_mem measurableSet_Ioo).mono hkn
  have hl : ENNReal.ofReal (∫ t in Ioo x y, k t + deriv w t) ≤
      ∫⁻ t in Ioo x y, ENNReal.ofReal (g t) := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (show Integrable (fun t ↦ k t + deriv w t) (volume.restrict (Ioo x y)) from hk.add hi)]
    exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
      (ENNReal.ofReal_toReal_le.trans (lintegral_mono_ae (hd.mono fun _ h ↦
        ENNReal.ofReal_le_ofReal h)))
  rw [← ofReal_integral_eq_lintegral_ofReal hk hn,
    ← ENNReal.ofReal_add (integral_nonneg_of_ae hn) hw]
  have ht : (∫ t in Ioo x y, k t) + w y = (∫ t in Ioo x y, k t + deriv w t) + w x := by
    rw [integral_add hk hi, he]
    ring
  rw [ht]
  exact ENNReal.ofReal_add_le.trans (add_le_add hl le_rfl)

/-- Exhaust an open interval from within as the left endpoint decreases. -/
theorem lin_start {f : ℝ → ℝ≥0∞} (hf : Measurable f) (r : ℝ) :
    Tendsto (fun x ↦ ∫⁻ t in Ioo x r, f t) (𝓝[>] 0) (𝓝 (∫⁻ t in Ioo 0 r, f t)) := by
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc : AECover (volume.restrict (Ioo 0 r)) (𝓝[>] 0) (fun x ↦ Ioo x r) :=
    ⟨(ae_restrict_mem measurableSet_Ioo).mono (fun t ht' ↦
      (ht.eventually (gt_mem_nhds ht'.1)).mono fun _ h ↦ ⟨h, ht'.2⟩),
      fun _ ↦ measurableSet_Ioo⟩
  refine (hc.lintegral_tendsto_of_countably_generated hf.aemeasurable).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr
    (Ioo_subset_Ioo_left (show 0 < x from hx).le)]

theorem lin_end {f : ℝ → ℝ≥0∞} (hf : Measurable f) (r : ℝ) :
    Tendsto (fun x ↦ ∫⁻ t in Ioo 0 x, f t) (𝓝[<] r) (𝓝 (∫⁻ t in Ioo 0 r, f t)) := by
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[<] r) (𝓝 r) := nhdsWithin_le_nhds
  have hc : AECover (volume.restrict (Ioo 0 r)) (𝓝[<] r) (fun x ↦ Ioo 0 x) :=
    ⟨(ae_restrict_mem measurableSet_Ioo).mono (fun t ht' ↦
      (ht.eventually (lt_mem_nhds ht'.2)).mono fun _ h ↦ ⟨ht'.1, h⟩),
      fun _ ↦ measurableSet_Ioo⟩
  refine (hc.lintegral_tendsto_of_countably_generated hf.aemeasurable).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr
    (Ioo_subset_Ioo_right (show x < r from hx).le)]

theorem left_budget {k g w L : ℝ → ℝ} {a : ℝ} (hy : 0 < y)
    (hm : Measurable k) (ha : Tendsto L (𝓝[>] 0) (𝓝 a))
    (hb : ∀ x, 0 < x → x < y → w x ≤ L x)
    (hxy : ∀ x, 0 < x → x < y →
      (∫⁻ t in Ioo x y, ENNReal.ofReal (k t)) + ENNReal.ofReal (w y) ≤
        (∫⁻ t in Ioo x y, ENNReal.ofReal (g t)) + ENNReal.ofReal (w x)) :
    (∫⁻ t in Ioo 0 y, ENNReal.ofReal (k t)) + ENNReal.ofReal (w y) ≤
      (∫⁻ t in Ioo 0 y, ENNReal.ofReal (g t)) + ENNReal.ofReal a := by
  have ht : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto ((lin_start hm.ennreal_ofReal y).add tendsto_const_nhds)
    (tendsto_const_nhds.add (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ha)) ?_
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hy)] with x hx h
  exact (hxy x hx h).trans (add_le_add
    (lintegral_mono_set (Ioo_subset_Ioo_left (show 0 < x from hx).le))
    (ENNReal.ofReal_le_ofReal (hb x hx h)))

theorem right_budget {k g : ℝ → ℝ} {a : ℝ} (hr : 0 < r) (hm : Measurable k)
    (h : ∀ y, 0 < y → y < r →
      (∫⁻ t in Ioo 0 y, ENNReal.ofReal (k t)) ≤
        (∫⁻ t in Ioo 0 y, ENNReal.ofReal (g t)) + ENNReal.ofReal a) :
    (∫⁻ t in Ioo 0 r, ENNReal.ofReal (k t)) ≤
      (∫⁻ t in Ioo 0 r, ENNReal.ofReal (g t)) + ENNReal.ofReal a := by
  have ht : Tendsto (fun y : ℝ ↦ y) (𝓝[<] r) (𝓝 r) := nhdsWithin_le_nhds
  refine le_of_tendsto (lin_end hm.ennreal_ofReal r) ?_
  filter_upwards [self_mem_nhdsWithin, ht.eventually (lt_mem_nhds hr)] with y hy h0
  exact (h y h0 hy).trans (add_le_add (lintegral_mono_set
    (Ioo_subset_Ioo_right (show y < r from hy).le)) le_rfl)

theorem ae_diff {w : ℝ → ℝ} (hxy : x ≤ y) (hw : AbsolutelyContinuousOnInterval w x y) :
    ∀ᵐ t ∂volume.restrict (Ioo x y), DifferentiableAt ℝ w t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hw.ae_differentiableAt]
    with t ht hd
  exact hd (by
    rw [uIcc_of_le hxy]
    exact Ioo_subset_Icc_self ht)

theorem R_upper (hF : reg F) (hq : q ∈ I) :
    ENNReal.ofReal (R F q) ≤
      (∫⁻ t in Ioo 0 q, ENNReal.ofReal (score F t)) + ENNReal.ofReal (base F) := by
  have he := left_budget (k := fun _ ↦ 0) (g := score F) (w := R F) hq.1
    measurable_const (base_limit hF) (fun _ _ _ ↦ le_rfl)
  refine le_trans (le_add_self) (he fun x hx hxq ↦ ?_)
  have hw := R_ac hF hx hq.2 hxq.le
  refine compact_budget hxq.le hw (R_nonneg hF hq) (integrableOn_zero) (fun _ _ ↦ le_rfl) ?_
  filter_upwards [ae_diff hxq.le hw, ae_restrict_mem measurableSet_Ioo] with t hdt ht
  rw [zero_add, score_eq (inside hx hq.2 (Ioo_subset_Icc_self ht)) hdt]
  exact le_max_right _ _

theorem V_upper (hF : reg F) (hq : q ∈ I) :
    ENNReal.ofReal (V F q) ≤
      ENNReal.ofReal (1 / q) * (∫⁻ t in Ioo 0 q, ENNReal.ofReal (score F t)) +
      ENNReal.ofReal (1 / q) * ENNReal.ofReal (base F) := by
  have he : 1 / q * R F q = V F q := by
    rw [R, ← mul_assoc, div_mul_cancel₀ _ hq.1.ne', one_mul]
  rw [← he, ENNReal.ofReal_mul (one_div_pos.mpr hq.1).le, ← mul_add]
  exact mul_le_mul_right (R_upper hF hq) _

end PricePair.Upper

end
end

/-
A derivative bound for the revenue covered by the second price
-/

section
open MeasureTheory Set Filter Arxiv.«2403.03937»
open scoped ENNReal Classical Topology

noncomputable section
namespace PricePair.Upper

variable {n m : ℕ}

def beta (N : ℕ) (q : ℝ) := (N : ℝ) * (1-q) ^ (N-1)
def gamma (N : ℕ) (q : ℝ) := ((N : ℝ)+1) * beta N q * q
def boundary (F : Marg) (N : ℕ) (q : ℝ) := (N : ℝ) * (1-q) ^ N * R F q

variable {N : ℕ} {F : Marg} {q x y : ℝ}

theorem beta_nn (N : ℕ) (hq : q ∈ I) : 0 ≤ beta N q :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hq.2.le) _)

theorem beta_le (N : ℕ) (hq : q ∈ I) : beta N q ≤ N :=
  mul_le_of_le_one_right (Nat.cast_nonneg _)
    (pow_le_one₀ (sub_nonneg.mpr hq.2.le) (sub_le_self _ hq.1.le))

theorem gamma_nn (N : ℕ) (hq : q ∈ I) : 0 ≤ gamma N q :=
  mul_nonneg (mul_nonneg (by positivity) (beta_nn _ hq)) hq.1.le

theorem beta_cont (N : ℕ) : Continuous (beta N) := by
  unfold beta
  fun_prop
theorem gamma_cont (N : ℕ) : Continuous (gamma N) :=
  ((continuous_const.mul (beta_cont _)).mul continuous_id)

theorem boundary_nonneg (hF : reg F) (N : ℕ) (hq : q ∈ I) : 0 ≤ boundary F N q :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hq.2.le) N))
    (R_nonneg hF hq)

theorem boundary_left (hF : reg F) (N : ℕ) :
    Tendsto (boundary F N) (𝓝[>] 0) (𝓝 (N * base F)) := by
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [sub_zero, one_pow, mul_one] using!
    (((tendsto_const_nhds (x := (1 : ℝ)) |>.sub ht).pow N).const_mul (N : ℝ)).mul
      (base_limit hF)

theorem boundary_right (hF : reg F) (hN : 0 < N) :
    Tendsto (boundary F N) (𝓝[<] 1) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hb : Tendsto (fun q ↦ (N : ℝ) * (1-q) ^ N * V F (1/2)) (𝓝[<] 1) (𝓝 0) := by
    simpa only [sub_self, zero_pow hN.ne', mul_zero, zero_mul] using
      (((tendsto_const_nhds (x := (1 : ℝ)) |>.sub ht).pow N).const_mul (N : ℝ)).mul_const
        (V F (1/2))
  have hq : (1/2 : ℝ) ∈ I := by norm_num [I]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, ht.eventually (lt_mem_nhds zero_lt_one)] with q hr hl
    exact boundary_nonneg hF N ⟨hl, hr⟩
  · filter_upwards [self_mem_nhdsWithin, ht.eventually (lt_mem_nhds hq.2)] with q hr hl
    have hqi : q ∈ I := ⟨hq.1.trans hl, hr⟩
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (V_nonneg hF hqi) hqi.2.le).trans (V_anti hF hq hqi hl.le))
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hqi.2.le) N))

theorem boundary_AC (hF : reg F) (N : ℕ) (hx : 0 < x) (hy : y < 1) (hxy : x ≤ y) :
    AbsolutelyContinuousOnInterval (boundary F N) x y := by
  have hc : ContDiff ℝ 1 (fun q : ℝ ↦ (N : ℝ) * (1 - q) ^ N) := by fun_prop
  exact (hc.contDiffOn.absolutelyContinuousOnInterval).mul (R_ac hF hx hy hxy)

theorem diff_power (N : ℕ) (q : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) ^ N) (-beta N q) q := by
  simpa [beta] using! ((hasDerivAt_id' q).const_sub (1 : ℝ)).pow N

theorem dboundary (hN : 0 < N) (hd : DifferentiableAt ℝ (R F) q) :
    deriv (boundary F N) q =
      beta N q * ((1-q) * deriv (R F) q - N * R F q) := by
  have hh := (((diff_power N q).const_mul (N : ℝ)).mul hd.hasDerivAt).deriv
  have he : (N : ℝ) * (1-q) ^ N = beta N q * (1-q) := by
    rw [beta, mul_assoc, ← pow_succ, Nat.sub_add_cancel hN]
  change deriv (boundary F N) q = _ at hh
  rw [hh, he]
  ring

theorem diff_inequality (hF : reg F) (hN : 0 < N) (hq : q ∈ I)
    (hd : DifferentiableAt ℝ (R F) q) :
    beta N q * score F q - deriv (boundary F N) q ≤ gamma N q * draw F q := by
  rw [draw, clip_eq hq, dboundary hN hd, gamma, mul_assoc _ q, ← R]
  linarith only [mul_le_mul_of_nonneg_left (tangent hF hq hd) (beta_nn N hq)]

theorem beta_integrable (hF : reg F) (N : ℕ) (hx : 0 < x) (hy : y < 1) (hxy : x ≤ y) :
    IntegrableOn (fun q ↦ beta N q * score F q) (Ioo x y) := by
  have hxi : x ∈ I := ⟨hx, hxy.trans_lt hy⟩
  refine (integrable_const (μ := volume.restrict (Ioo x y)) ((N : ℝ) * score F x)).mono'
    (((beta_cont N).measurable.mul (measurable_score hF)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
  have hqi := inside hx hy (Ioo_subset_Icc_self hq)
  rw [Real.norm_of_nonneg (mul_nonneg (beta_nn N hqi) (score_nonneg F q))]
  exact mul_le_mul (beta_le N hqi) (score_anti hF hxi hqi hq.1.le)
    (score_nonneg F q) (Nat.cast_nonneg N)

theorem reverse_budget {k g w : ℝ → ℝ} (hxy : x ≤ y)
    (hac : AbsolutelyContinuousOnInterval w x y) (hw : 0 ≤ w x)
    (hk : IntegrableOn k (Ioo x y)) (hkn : ∀ t ∈ Ioo x y, 0 ≤ k t)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo x y), k t - deriv w t ≤ g t) :
    (∫⁻ t in Ioo x y, ENNReal.ofReal (k t)) + ENNReal.ofReal (w x) ≤
      (∫⁻ t in Ioo x y, ENNReal.ofReal (g t)) + ENNReal.ofReal (w y) := by
  have hi : IntegrableOn (deriv w) (Ioo x y) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mp hac.intervalIntegrable_deriv
  have he : (∫ t in Ioo x y, deriv w t) = w y - w x := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hxy]
    exact hac.integral_deriv_eq_sub
  have hn : 0 ≤ᵐ[volume.restrict (Ioo x y)] k :=
    (ae_restrict_mem measurableSet_Ioo).mono hkn
  have hl : ENNReal.ofReal (∫ t in Ioo x y, k t - deriv w t) ≤
      ∫⁻ t in Ioo x y, ENNReal.ofReal (g t) := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (show Integrable (fun t ↦ k t - deriv w t) (volume.restrict (Ioo x y)) from hk.sub hi)]
    exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
      (ENNReal.ofReal_toReal_le.trans (lintegral_mono_ae (hd.mono fun _ h ↦
        ENNReal.ofReal_le_ofReal h)))
  rw [← ofReal_integral_eq_lintegral_ofReal hk hn,
    ← ENNReal.ofReal_add (integral_nonneg_of_ae hn) hw]
  have ht : (∫ t in Ioo x y, k t) + w x = (∫ t in Ioo x y, k t - deriv w t) + w y := by
    rw [integral_sub hk hi, he]
    ring
  rw [ht]
  exact ENNReal.ofReal_add_le.trans (add_le_add hl le_rfl)

def scoreCost (N : ℕ) (F : Marg) := ∫⁻ t, ENNReal.ofReal (beta N t * score F t) ∂U
def secondCost (N : ℕ) (F : Marg) := ∫⁻ t, ENNReal.ofReal (gamma N t * draw F t) ∂U

theorem score_cover_left (hF : reg F) (hN : 0 < N) (hy : y ∈ I) :
    (∫⁻ t in Ioo 0 y, ENNReal.ofReal (beta N t * score F t)) +
      ENNReal.ofReal (N * base F) ≤ secondCost N F + ENNReal.ofReal (boundary F N y) := by
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := lin_start ((beta_cont N).measurable.mul (measurable_score hF)).ennreal_ofReal y
  refine le_of_tendsto (hl.add
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (boundary_left hF N))) ?_
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hy.1)] with x hx hxy
  have hxi : x ∈ I := ⟨hx, hxy.trans hy.2⟩
  have hi : Ioo x y ⊆ I := Ioo_subset_Ioo hxi.1.le hy.2.le
  refine le_trans ?_ (add_le_add (lintegral_mono_set (f := fun t ↦
    ENNReal.ofReal (gamma N t * draw F t)) hi) le_rfl)
  refine reverse_budget hxy.le (boundary_AC hF N hx hy.2 hxy.le)
    (boundary_nonneg hF N hxi) (beta_integrable hF N hx hy.2 hxy.le)
    (fun t h ↦ mul_nonneg (beta_nn _ (hi h)) (score_nonneg F t)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_diff hxy.le (R_ac hF hx hy.2 hxy.le)] with t ht hd
  exact diff_inequality hF hN (hi ht) hd

theorem score_cover (hF : reg F) (hN : 0 < N) :
    scoreCost N F + ENNReal.ofReal (N * base F) ≤ secondCost N F := by
  have hr := lin_end ((beta_cont N).measurable.mul (measurable_score hF)).ennreal_ofReal 1
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (boundary_right hF hN)
  have h : secondCost N F + ENNReal.ofReal 0 = secondCost N F := by simp
  refine le_trans ?_ h.le
  refine le_of_tendsto_of_tendsto (hr.add tendsto_const_nhds) (tendsto_const_nhds.add hh) ?_
  filter_upwards [self_mem_nhdsWithin, ht.eventually (lt_mem_nhds zero_lt_one)] with y hy h0
  exact score_cover_left hF hN ⟨h0, hy⟩

end PricePair.Upper

end
end

/-
Weighted level sets and the two order-statistic densities
-/

section
open MeasureTheory Set Filter Arxiv.«2403.03937»
open scoped ENNReal Classical Topology

noncomputable section
namespace PricePair.Upper

variable {n m : ℕ}

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

def level (μ : Measure α) (w f : α → ℝ) (z : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, if z ≤ f x then ENNReal.ofReal (w x) else 0 ∂μ

theorem layer {w f : α → ℝ} (hw : Measurable w) (hn : 0 ≤ᵐ[μ] w) (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal (w x * f x) ∂μ) =
      ∫⁻ z in Ioi (0 : ℝ), level μ w f z := by
  have hm : Measurable (Function.uncurry
      fun z : ℝ ↦ fun x ↦ if z ≤ f x then ENNReal.ofReal (w x) else 0) :=
    Measurable.ite (measurableSet_le measurable_fst (hf.comp measurable_snd))
      (hw.ennreal_ofReal.comp measurable_snd) measurable_const
  unfold level
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr_ae (hn.mono fun x hx ↦ ?_)
  have he : (fun z : ℝ ↦ if z ≤ f x then ENNReal.ofReal (w x) else 0) =
      (Iic (f x)).indicator (fun _ ↦ ENNReal.ofReal (w x)) := by
    ext z
    simp [Set.indicator]
  dsimp only
  rw [he, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    inter_comm, Ioi_inter_Iic, Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul hx]

structure Cut (f : ℝ → ℝ) (z p : ℝ) : Prop where
  bound : p ∈ Icc (0 : ℝ) 1
  below : ∀ q ∈ I, q < p → z ≤ f q
  above : ∀ q ∈ I, z ≤ f q → q ≤ p

variable {f : ℝ → ℝ} {z p : ℝ}

theorem has_cut (h : AntitoneOn f I) (z : ℝ) : ∃ p, Cut f z p := by
  let s := insert (0 : ℝ) {q ∈ I | z ≤ f q}
  have hs : (0 : ℝ) ∈ s := mem_insert _ _
  have hb : ∀ q ∈ s, q ≤ 1 := fun _ hq ↦
    (mem_insert_iff.mp hq).elim (fun e ↦ e.le.trans zero_le_one) (fun ht ↦ ht.1.2.le)
  have hd : BddAbove s := ⟨1, hb⟩
  refine ⟨sSup s, ⟨le_csSup hd hs, csSup_le ⟨0, hs⟩ hb⟩, fun q hq hlt ↦ ?_,
    fun q hq he ↦ le_csSup hd (mem_insert_of_mem _ ⟨hq, he⟩)⟩
  obtain ⟨t, ht, hx⟩ := exists_lt_of_lt_csSup ⟨0, hs⟩ hlt
  rcases mem_insert_iff.mp ht with he | he
  · exact (hq.1.not_ge (hx.le.trans he.le)).elim
  · exact he.2.trans (h hq he.1 hx.le)

theorem cut_integral (h : Cut f z p) (w : ℝ → ℝ) :
    level U w f z = ∫⁻ t in Ioo 0 p, ENNReal.ofReal (w t) := by
  have he : (fun x ↦ if z ≤ f x then ENNReal.ofReal (w x) else 0) =ᵐ[U]
      (Ioo 0 p).indicator (fun x ↦ ENNReal.ofReal (w x)) := by
    filter_upwards [ae_open, (show ∀ᵐ t ∂U, t ≠ p by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      exact atomlessU p)] with q hq hp
    have hf : z ≤ f q ↔ q ∈ Ioo 0 p :=
      ⟨fun h' ↦ ⟨hq.1, (h.above q hq h').lt_of_ne hp⟩, fun h' ↦ h.below q hq h'.2⟩
    by_cases hz : z ≤ f q
    · simp [hz, Set.indicator_of_mem (hf.mp hz)]
    · simp [hz, Set.indicator_of_notMem (mt hf.mpr hz)]
  rw [level, lintegral_congr_ae he, lintegral_indicator measurableSet_Ioo, U, Rules.U,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr
      (Ioo_subset_Ioo_right h.bound.2)]

/-- Integrate a nonnegative density on a superlevel set of a decreasing function. -/
theorem cut_formula (h : Cut f z p) {w P : ℝ → ℝ} (hw : Continuous w)
    (hn : ∀ q ∈ I, 0 ≤ w q) (hd : ∀ t, HasDerivAt P (w t) t) :
    level U w f z = ENNReal.ofReal (P p - P 0) := by
  have hint := hw.intervalIntegrable (μ := volume) 0 p
  have hi : IntegrableOn w (Ioo 0 p) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h.bound.1).mp hint
  have hp : 0 ≤ᵐ[volume.restrict (Ioo 0 p)] w :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hn t (Ioo_subset_Ioo_right h.bound.2 ht)
  rw [cut_integral h, ← ofReal_integral_eq_lintegral_ofReal hi hp,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le h.bound.1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hint]

def minProb (N : ℕ) (p : ℝ) := 1 - (1 - p) ^ N
def twoProb (N : ℕ) (p : ℝ) := 1 - (1 - p) ^ (N+1) - ((N : ℝ)+1) * p * (1-p) ^ N

theorem beta_formula (N : ℕ) (h : Cut f z p) :
    level U (beta N) f z = ENNReal.ofReal (minProb N p) := by
  have hd (t : ℝ) : HasDerivAt (minProb N) (beta N t) t := by
    simpa only [neg_neg] using! (diff_power N t).const_sub 1
  rw [cut_formula h (beta_cont N) (fun _ ↦ beta_nn N) hd]
  simp [minProb]

theorem twoProb_diff (N : ℕ) (t : ℝ) :
    HasDerivAt (twoProb N) (gamma N t) t := by
  have hh := ((diff_power (N + 1) t).const_sub 1).sub
    (((hasDerivAt_id' t).const_mul ((N : ℝ)+1)).mul (diff_power N t))
  convert! hh using 1
  simp only [gamma, beta, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

theorem gamma_formula (N : ℕ) (h : Cut f z p) :
    level U (gamma N) f z = ENNReal.ofReal (twoProb N p) := by
  rw [cut_formula h (gamma_cont N) (fun _ ↦ gamma_nn N) (twoProb_diff N)]
  simp [twoProb]

/-- Equality of the charge and its integral over superlevel sets. -/
theorem score_layers {F : Marg} (hF : reg F) (N : ℕ) :
    scoreCost N F = ∫⁻ z in Ioi (0 : ℝ), level U (beta N) (score F) z :=
  layer (beta_cont N).measurable (ae_open.mono fun _ h ↦ beta_nn N h) (measurable_score hF)

theorem draw_anti {F : Marg} (hF : reg F) : AntitoneOn (draw F) I :=
  fun _ hx _ hy h ↦ by simpa only [draw, clip_eq hx, clip_eq hy] using V_anti hF hx hy h

theorem second_layers {F : Marg} (hF : reg F) (N : ℕ) :
    secondCost N F = ∫⁻ z in Ioi (0 : ℝ), level U (gamma N) (draw F) z :=
  layer (gamma_cont N).measurable (ae_open.mono fun _ h ↦ gamma_nn N h) (measurable_draw hF)


def initial (p : ℝ) : RV ℝ :=
  flag (fun x ↦ x ∈ Ioo 0 p) (measurableSet_setOfPred.mp measurableSet_Ioo)

@[simp] theorem init_apply (p x : ℝ) :
    initial p x = if x ∈ Ioo 0 p then 1 else 0 := by
  by_cases h : x ∈ Ioo 0 p
  · simp only [initial, flag_apply, ite_eq_left h]
  · simp only [initial, flag_apply, ite_eq_right h]

theorem init_mean (hp : p ∈ Icc (0 : ℝ) 1) : E U (initial p) = p := by
  rw [initial, E_flag]
  change U.real (Ioo 0 p) = p
  rw [measureReal_def, Iprob hp, ENNReal.toReal_ofReal hp.1]

theorem initial_unit (p x : ℝ) : 0 ≤ initial p x ∧ 0 ≤ 1 - initial p x := by
  by_cases hx : x ∈ Ioo 0 p
  · simp [hx]
  · simp [hx]

def noneLow (n : ℕ) (p : ℝ) : RV (Fin n → ℝ) := ∏ i, atCoord i (1 - initial p)

def uniqueLow (i : Fin n) (p : ℝ) : RV (Fin n → ℝ) :=
  atCoord i (initial p) * ∏ r ∈ Finset.univ.erase i, atCoord r (1 - initial p)

theorem none_mean (n : ℕ) (hp : p ∈ Icc (0 : ℝ) 1) :
    E (D n) (noneLow n p) = (1-p)^n := by
  rw [noneLow, D, E_product, E_sub, E_one, init_mean hp, Finset.card_univ, Fintype.card_fin]

theorem unique_mean (i : Fin (n+1)) (hp : p ∈ Icc (0 : ℝ) 1) :
    E (D (n+1)) (uniqueLow i p) = p * (1-p)^n := by
  have ho : ∀ (v : Fin (n+1) → ℝ) (x : ℝ),
      (∏ r ∈ Finset.univ.erase i, atCoord r (1 - initial p)) (Function.update v i x) =
        (∏ r ∈ Finset.univ.erase i, atCoord r (1 - initial p)) v := by
    intro v x
    simp only [rv_prod_apply, coord_apply]
    exact Finset.prod_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]
  exact (E_split U i (initial p) _ ho).trans (by
    rw [init_mean hp, E_product, E_sub, E_one, init_mean hp,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel])

def twoLow (n : ℕ) (p : ℝ) : RV (Fin n → ℝ) :=
  1 - noneLow n p - ∑ i, uniqueLow i p

theorem two_mean (n : ℕ) (hp : p ∈ Icc (0 : ℝ) 1) :
    E (D (n+1)) (twoLow (n+1) p) = twoProb n p := by
  simp only [twoLow, E_sub, E_one, none_mean _ hp, E_sum, unique_mean _ hp,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, twoProb, mul_assoc]

theorem second_finite (F : Marg) (v : Fin n → ℝ) : second F v < ∞ := by
  unfold second secondHighest
  simp only [Finset.sup_lt_iff (bot_lt_top : (⊥ : ℝ≥0∞) < ⊤)]
  exact fun _ _ _ _ ↦ ENNReal.ofReal_lt_top

theorem two_pass {F : Marg} (hc : Cut (draw F) z p) (v : Fin n → ℝ)
    {i j : Fin n} (hi : v i ∈ Ioo 0 p) (hj : v j ∈ Ioo 0 p) (hij : j ≠ i) :
    z ≤ (second F v).toReal := by
  have he (x : ℝ) (hx : x ∈ Ioo 0 p) := hc.below x
    (Ioo_subset_Ioo_right hc.bound.2 hx) hx.2
  exact (ENNReal.ofReal_le_iff_le_toReal (second_finite F v).ne).mp
    (Finset.le_sup_of_le (Finset.mem_univ i)
      (Finset.le_sup_of_le (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)
        (ENNReal.ofReal_le_ofReal (le_min (he _ hi) (he _ hj)))))

theorem none_nn (p : ℝ) (v : Fin n → ℝ) : 0 ≤ noneLow n p v := by
  rw [noneLow, rv_prod_apply]
  exact Finset.prod_nonneg fun i _ ↦ (initial_unit p (v i)).2

theorem unique_nn (p : ℝ) (v : Fin n → ℝ) (i : Fin n) : 0 ≤ uniqueLow i p v := by
  rw [uniqueLow, mul_apply, rv_prod_apply]
  exact mul_nonneg (initial_unit p (v i)).1
    (Finset.prod_nonneg fun r _ ↦ (initial_unit p (v r)).2)

def realSecond (F : Marg) (v : Fin n → ℝ) := (second F v).toReal

theorem realSecond_meas {F : Marg} (hF : reg F) (n : ℕ) : Measurable (realSecond (n := n) F) :=
  ENNReal.measurable_toReal.comp (measurable_second hF n)

theorem twoLow_le {F : Marg} (hc : Cut (draw F) z p) (v : Fin n → ℝ) :
    twoLow n p v ≤ if z ≤ realSecond F v then 1 else 0 := by
  have h0 := none_nn p v
  have h1 := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ unique_nn p v i
  have he : twoLow n p v = 1 - noneLow n p v - ∑ i, uniqueLow i p v := by
    simp [twoLow]
  rw [he]
  by_cases hs : z ≤ realSecond F v
  · rw [ite_eq_left hs]
    linarith only [h0, h1]
  · rw [ite_eq_right hs]
    by_cases hx : ∃ i, v i ∈ Ioo 0 p
    · obtain ⟨i, hi⟩ := hx
      have h : uniqueLow i p v = 1 := by
        rw [uniqueLow, mul_apply, rv_prod_apply, coord_apply, init_apply,
          ite_eq_left hi, one_mul]
        exact Finset.prod_eq_one fun r hr ↦ by
          have hnr : v r ∉ Ioo 0 p := fun ha ↦ hs (two_pass hc v hi ha (Finset.mem_erase.mp hr).1)
          simp only [coord_apply, sub_apply, FunLike.coe_one, Pi.one_apply,
            init_apply, ite_eq_right hnr, sub_zero]
      have h2 := Finset.single_le_sum (fun a _ ↦ unique_nn p v a) (Finset.mem_univ i)
      linarith only [h0, h, h2]
    · have h : noneLow n p v = 1 := by
        rw [noneLow, rv_prod_apply]
        exact Finset.prod_eq_one fun r _ ↦ by
          have hnr : v r ∉ Ioo 0 p := fun ha ↦ hx ⟨r, ha⟩
          simp only [coord_apply, sub_apply, FunLike.coe_one, Pi.one_apply,
            init_apply, ite_eq_right hnr, sub_zero]
      linarith only [h1, h]

theorem second_level {F : Marg} (hF : reg F) (n : ℕ) (z : ℝ) :
    level U (gamma n) (draw F) z ≤
      level (D (n+1)) (fun _ ↦ 1) (realSecond F) z := by
  obtain ⟨p, hp⟩ := has_cut (draw_anti hF) z
  let g : RV (Fin (n+1) → ℝ) :=
    flag (fun v ↦ z ≤ realSecond F v) (measurable_const.le' (realSecond_meas hF _))
  have hg (v) : g v = if z ≤ realSecond F v then 1 else 0 := by
    by_cases h : z ≤ realSecond F v
    · simp only [g, flag_apply, ite_eq_left h]
    · simp only [g, flag_apply, ite_eq_right h]
  have hn (v) : 0 ≤ g v := by
    rw [hg]
    exact ite_nonneg zero_le_one le_rfl
  have h : E (D (n+1)) (twoLow (n+1) p) ≤ E (D (n+1)) g :=
    E_mono (Eventually.of_forall fun v ↦ (twoLow_le hp v).trans_eq (hg v).symm)
  rw [gamma_formula n hp, ← two_mean n hp.bound]
  refine le_trans (ENNReal.ofReal_le_ofReal h) ?_
  rw [E, ofReal_integral_eq_lintegral_ofReal g.integrable_of_isFiniteMeasure
    (Eventually.of_forall hn)]
  refine lintegral_mono fun v ↦ ?_
  change ENNReal.ofReal (g v) ≤ if z ≤ realSecond F v then ENNReal.ofReal 1 else 0
  rw [hg, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]

theorem second_covered {F : Marg} (hF : reg F) (n : ℕ) : secondCost n F ≤ spa (n+1) F := by
  rw [second_layers hF]
  refine le_trans (lintegral_mono (second_level hF n)) ?_
  rw [← layer measurable_const (Eventually.of_forall fun _ ↦ zero_le_one) (realSecond_meas hF _)]
  simp [spa, realSecond, ENNReal.ofReal_toReal (second_finite _ _).ne]

/-- The single-item second price covers the positive virtual-value integral
and the possible positive endpoint at the highest types. -/
theorem cover {F : Marg} (hF : reg F) {N : ℕ} (hN : 0 < N) :
    scoreCost N F + ENNReal.ofReal (N * base F) ≤ spa (N+1) F :=
  (score_cover hF hN).trans (second_covered hF N)

end PricePair.Upper

end
end

/-
The envelope inequality along a bidder's favorite coordinate
-/

section
open MeasureTheory Set Filter Arxiv.«2403.03937»
open scoped ENNReal Classical Topology

noncomputable section
namespace PricePair.Upper

variable {n m : ℕ}

/-- Holding all rival reports and all other own values fixed, u is truthful utility,
x is the allocation, p is the total payment and o is the value of the other allocations. -/
structure Slice (F : Marg) (p x o u : ℝ → ℝ) (C : ℝ) : Prop where
  regular : reg F
  measurable : Measurable p
  pay_nn : ∀ t ∈ I, 0 ≤ p t
  unit : ∀ t ∈ I, x t ∈ Icc 0 1
  bounded : ∀ t ∈ I, o t ≤ C
  truth : ∀ t ∈ I, u t = V F t * x t + o t - p t
  ir : ∀ t ∈ I, 0 ≤ u t
  ic : ∀ t ∈ I, ∀ s ∈ I, V F t * x s + o s - p s ≤ u t

namespace Slice

variable {F : Marg} {p x o u : ℝ → ℝ} {C a b q r : ℝ}

theorem change_le (H : Slice F p x o u C) (ha : a ∈ I) (hb : b ∈ I) :
    u a - u b ≤ |V F a - V F b| := by
  have hx := H.unit a ha
  have hh : u a - u b ≤ (V F a - V F b) * x a := by
    linarith only [H.truth a ha, H.ic b hb a ha]
  exact hh.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hx.1).trans
    (mul_le_of_le_one_right (abs_nonneg _) hx.2))

theorem value_AC (H : Slice F p x o u C) (ha : 0 < a) (hb : b < 1) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval u a b := by
  obtain ⟨K, hK⟩ := V_lip H.regular ha hb hab
  have hu : LipschitzOnWith K u (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ le_trans ?_ (hK.dist_le_mul s hs t ht)
    rw [Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
    exact ⟨H.change_le (inside ha hb hs) (inside ha hb ht),
      (H.change_le (inside ha hb ht) (inside ha hb hs)).trans_eq (abs_sub_comm _ _)⟩
  rw [← uIcc_of_le hab] at hu
  exact hu.absolutelyContinuousOnInterval

theorem envelope (H : Slice F p x o u C) (hq : q ∈ I)
    (hv : DifferentiableAt ℝ (V F) q) (hu : DifferentiableAt ℝ u q) :
    deriv u q = deriv (V F) q * x q := by
  have ht : IsLocalMin (fun t ↦ u t - V F t * x q) q := by
    filter_upwards [isOpen_Ioo.mem_nhds hq] with t ht
    change u q - V F q * x q ≤ u t - V F t * x q
    linarith only [H.truth q hq, H.ic t ht q hq]
  exact sub_eq_zero.mp (ht.hasDerivAt_eq_zero
    (hu.hasDerivAt.sub (hv.hasDerivAt.mul_const (x q))))

theorem diff_bound (H : Slice F p x o u C) (hq : q ∈ I)
    (hv : DifferentiableAt ℝ (V F) q) (hu : DifferentiableAt ℝ u q) :
    p q + deriv (fun t ↦ t * u t) q ≤ x q * score F q + o q := by
  have hr : HasDerivAt (R F) (1 * V F q + q * deriv (V F) q) q :=
    (hasDerivAt_id' q).mul hv.hasDerivAt
  have hd : deriv (fun t ↦ t * u t) q = 1 * u q + q * deriv u q :=
    ((hasDerivAt_id' q).mul hu.hasDerivAt).deriv
  rw [hd, H.envelope hq hv hu, score_eq hq hr.differentiableAt, hr.deriv]
  have hl := mul_le_mul_of_nonneg_left
    (le_max_right (0 : ℝ) (1 * V F q + q * deriv (V F) q)) (H.unit _ hq).1
  linarith only [hl, H.truth q hq]

theorem budget (H : Slice F p x o u C) (hq : q ∈ I) :
    u q + p q ≤ V F q + C := by
  rw [H.truth q hq, sub_add_cancel]
  exact add_le_add (mul_le_of_le_one_right (V_nonneg H.regular hq) (H.unit _ hq).2)
    (H.bounded _ hq)

theorem pay_integrable (H : Slice F p x o u C) (ha : 0 < a) (hb : b < 1) (hab : a ≤ b) :
    IntegrableOn p (Ioo a b) := by
  have hai : a ∈ I := ⟨ha, hab.trans_lt hb⟩
  refine (integrable_const (μ := volume.restrict (Ioo a b)) (V F a + C)).mono'
    H.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
  have h := inside ha hb (Ioo_subset_Icc_self hq)
  rw [Real.norm_of_nonneg (H.pay_nn _ h)]
  exact (le_add_of_nonneg_left (H.ir _ h)).trans
    ((H.budget h).trans (add_le_add (V_anti H.regular hai h hq.1.le) le_rfl))

theorem interior_budget (H : Slice F p x o u C) (ha : 0 < a) (hb : b < 1) (hab : a < b) :
    (∫⁻ t in Ioo a b, ENNReal.ofReal (p t)) + ENNReal.ofReal (b * u b) ≤
      (∫⁻ t in Ioo a b, ENNReal.ofReal (x t * score F t + o t)) + ENNReal.ofReal (a * u a) := by
  have hu := H.value_AC ha hb hab.le
  have hw : AbsolutelyContinuousOnInterval (fun t ↦ t * u t) a b :=
    (contDiff_id.contDiffOn.absolutelyContinuousOnInterval).mul hu
  have hbi : b ∈ I := ⟨ha.trans hab, hb⟩
  refine compact_budget (w := fun t ↦ t * u t) hab.le hw (mul_nonneg hbi.1.le (H.ir _ hbi))
    (H.pay_integrable ha hb hab.le)
    (fun t ht ↦ H.pay_nn t (inside ha hb (Ioo_subset_Icc_self ht))) ?_
  obtain ⟨K, hK⟩ := V_lip H.regular ha hb hab.le
  rw [← uIcc_of_le hab.le] at hK
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_diff hab.le hu,
    ae_diff hab.le hK.absolutelyContinuousOnInterval] with t ht hdu hdv
  exact H.diff_bound (inside ha hb (Ioo_subset_Icc_self ht)) hdv hdu

/-- The upper endpoint may be one. The starting quantile can approach zero even
when the bidder's marginal has infinite mean. -/
theorem charge (H : Slice F p x o u C) (hr : r ∈ Ioc (0 : ℝ) 1) :
    (∫⁻ t in Ioo 0 r, ENNReal.ofReal (p t)) ≤
      (∫⁻ t in Ioo 0 r, ENNReal.ofReal (x t * score F t + o t)) + ENNReal.ofReal (base F) := by
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl : Tendsto (fun t ↦ R F t + t * C) (𝓝[>] 0) (𝓝 (base F)) := by
    simpa using (base_limit H.regular).add (ht.mul_const C)
  refine right_budget hr.1 H.measurable fun b hb hbr ↦ ?_
  have hb' := hbr.trans_le hr.2
  refine le_trans le_self_add (left_budget (w := fun t ↦ t * u t) hb H.measurable hl ?_
    (fun a ha hab ↦ H.interior_budget ha hb' hab))
  intro a ha hab
  have hai : a ∈ I := ⟨ha, hab.trans hb'⟩
  have h : u a ≤ V F a + C := (le_add_of_nonneg_right (H.pay_nn _ hai)).trans (H.budget hai)
  simpa only [R, mul_add] using mul_le_mul_of_nonneg_left h ha.le

end Slice

/-- Replace just one quantile in a matrix of reports. -/
def cell (v : Profile n m) (i : Fin n) (j : Fin m) (t : ℝ) : Profile n m :=
  Function.update v i (Function.update (v i) j t)

@[simp] theorem cell_eq (v : Profile n m) (i : Fin n) (j : Fin m) (t : ℝ) :
    cell v i j t i j = t := by simp [cell]

@[simp] theorem cell_other (v : Profile n m) (i : Fin n) (j k : Fin m) (t : ℝ) (h : k ≠ j) :
    cell v i j t i k = v i k := by simp [cell, h]

theorem cell_measurable (v : Profile n m) (i : Fin n) (j : Fin m) :
    Measurable (cell v i j) :=
  (measurable_update v).comp (measurable_update (v i))

def other (G : Fin m → Marg) (A : Auction n m) (i : Fin n) (j : Fin m) (v : Profile n m) :=
  ∑ k ∈ Finset.univ.erase j, draw (G k) (v i k) * alloc G A i k v

def utility (G : Fin m → Marg) (A : Auction n m) (i : Fin n) (v : Profile n m) :=
  (A.forBidder (outcomes G v) i).utility (outcomes G v i) (outcomes G v i)

variable {G : Fin m → Marg} {A : Auction n m}

theorem fixed_auction (G : Fin m → Marg) (A : Auction n m) (v : Profile n m)
    (i : Fin n) (j : Fin m) (t : ℝ) :
    A.forBidder (outcomes G (cell v i j t)) i = A.forBidder (outcomes G v) i := by
  refine congrArg (A i) (funext fun a ↦ funext fun k ↦ ?_)
  simp only [outcomes, cell, Function.update_of_ne a.property]

theorem dev_utility (G : Fin m → Marg) (A : Auction n m) (v : Profile n m)
    (i : Fin n) (j : Fin m) (t z : ℝ) :
    (A.forBidder (outcomes G v) i).utility (outcomes G (cell v i j t) i)
      (outcomes G (cell v i j z) i) =
    draw (G j) t * alloc G A i j (cell v i j z) + other G A i j (cell v i j z) -
      pay G A i (cell v i j z) := by
  rw [← fixed_auction G A v i j z, Economics.AdditiveAuction.Mechanism.utility,
    Economics.AdditiveAuction.additiveUtility, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) rfl
  · exact congrArg (fun x ↦ draw (G j) x * alloc G A i j (cell v i j z)) (cell_eq v i j t)
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have h := (Finset.mem_erase.mp hk).1
    exact congrArg (fun x ↦ draw (G k) x * alloc G A i k (cell v i j z))
      ((cell_other v i j k t h).trans (cell_other v i j k z h).symm)

theorem slice_of_dsic (hG : ∀ j, reg (G j)) (hA : A.IsAdmissible G)
    (v : Profile n m) (i : Fin n) (j : Fin m) :
    Slice (G j) (fun t ↦ pay G A i (cell v i j t)) (fun t ↦ alloc G A i j (cell v i j t))
      (fun t ↦ other G A i j (cell v i j t)) (fun t ↦ utility G A i (cell v i j t))
      (∑ k ∈ Finset.univ.erase j, draw (G k) (v i k)) := by
  have h := (hA.2.2 _ (outcomes_in hG v)).1 i
  have hv (t : ℝ) := outcomes_in hG (cell v i j t) i
  refine ⟨hG j, (measurable_pay hG hA i).comp (cell_measurable v i j),
    fun _ _ ↦ pay_nonneg hG hA i _, fun _ _ ↦ alloc_unit hG hA i j _,
    fun t _ ↦ ?_, fun t ht ↦ ?_, fun t _ ↦ ?_, fun t ht z _ ↦ ?_⟩
  · refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [cell_other _ _ _ _ _ (Finset.mem_erase.mp hk).1]
    exact mul_le_of_le_one_right (draw_nonneg (hG k) _) (alloc_unit hG hA _ _ _).2
  · rw [utility, fixed_auction, dev_utility, draw, clip_eq ht]
  · rw [utility, fixed_auction]
    exact (h.1 _ (hv t)).2
  · have hi := h.2 _ (hv t) _ (hv z)
    rw [dev_utility, draw, clip_eq ht] at hi
    rw [utility, fixed_auction]
    exact hi

def Fav (i : Fin n) (j : Fin m) (v : Profile n m) : Prop :=
  (∀ k, v i j ≤ v i k) ∧ ∀ k, k < j → v i j < v i k

theorem fav_measurable (i : Fin n) (j : Fin m) : Measurable (Fav i j) :=
  (Measurable.forall fun k ↦ (Rules.measurable_bid i j).le' (Rules.measurable_bid i k)).and
    (Measurable.forall fun k ↦ measurable_const.imp
      ((Rules.measurable_bid i j).lt (Rules.measurable_bid i k)))

theorem fav_exists (hm : 0 < m) (i : Fin n) (v : Profile n m) : ∃ j, Fav i j v := by
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_min_image (v i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let s := Finset.univ.filter fun k ↦ ∀ l, v i k ≤ v i l
  have hs : s.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l ↦
    hj l (Finset.mem_univ _)⟩⟩
  have hh := (Finset.mem_filter.mp (s.min'_mem hs)).2
  exact ⟨_, hh, fun k hk ↦ lt_of_not_ge fun h ↦ hk.not_ge
    (s.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l ↦ h.trans (hh l)⟩))⟩

theorem fav_unique {v : Profile n m} {i : Fin n} {j k : Fin m}
    (hj : Fav i j v) (hk : Fav i k v) : j = k :=
  le_antisymm (le_of_not_gt fun h ↦ (hj.2 k h).not_ge (hk.1 j))
    (le_of_not_gt fun h ↦ (hk.2 j h).not_ge (hj.1 k))

theorem nonfav {v : Profile n m} {i : Fin n} {j : Fin m} (h : ¬Fav i j v) :
    ∃ k, k ≠ j ∧ v i k ≤ v i j := by
  by_contra! he
  exact h ⟨fun k ↦ (eq_or_ne k j).elim (fun e ↦ e ▸ le_rfl) (fun h ↦ (he k h).le),
    fun k hk ↦ he k hk.ne⟩

def cutoff (i : Fin n) (j : Fin m) (v : Profile n m) :=
  Finset.univ.inf' ⟨j, Finset.mem_univ _⟩ fun k ↦ if k = j then 1 else v i k

theorem cutoff_in {v : Profile n m} (hv : inBox v) (i : Fin n) (j : Fin m) :
    cutoff i j v ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨(Finset.lt_inf'_iff _).mpr fun k _ ↦ ?_, ?_⟩
  · by_cases he : k = j
    · simp [he]
    · simpa only [ite_eq_right he] using (hv i k).1
  · exact le_trans (Finset.inf'_le _ (Finset.mem_univ j)) (by simp)

theorem fav_interval (v : Profile n m) (i : Fin n) (j : Fin m) {t : ℝ}
    (ht : t ∈ I) (hne : t ≠ cutoff i j v) :
    Fav i j (cell v i j t) ↔ t ∈ Ioo 0 (cutoff i j v) := by
  constructor
  · intro h
    refine ⟨ht.1, lt_of_le_of_ne (Finset.le_inf' _ _ fun k _ ↦ ?_) hne⟩
    by_cases he : k = j
    · simpa only [ite_eq_left he] using ht.2.le
    · simpa only [cell_eq, cell_other v i j k t he, ite_eq_right he] using h.1 k
  · intro h
    have he (k : Fin m) (hk : k ≠ j) : cell v i j t i j < cell v i j t i k := by
      have he := (Finset.lt_inf'_iff _).mp h.2 k (Finset.mem_univ _)
      simpa only [cell_eq, cell_other v i j k t hk, ite_eq_right hk] using he
    exact ⟨fun k ↦ (eq_or_ne k j).elim (fun e ↦ e ▸ le_rfl) (fun hk ↦ (he k hk).le),
      fun k hk ↦ he _ hk.ne⟩

theorem lin_resample {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (i : Fin n) {f : (Fin n → α) → ℝ≥0∞} (hm : Measurable f) :
    (∫⁻ v, f v ∂Measure.pi fun _ ↦ μ) =
      ∫⁻ v, ∫⁻ t, f (Function.update v i t) ∂μ ∂Measure.pi fun _ ↦ μ :=
  ((resample μ i).lintegral_comp hm).symm.trans
    (lintegral_prod _ (hm.comp (measurable_replace i)).aemeasurable)

theorem cell_meas (i : Fin n) (j : Fin m) :
    Measurable (Function.uncurry fun v : Profile n m ↦ fun t ↦ cell v i j t) :=
  (measurable_replace i).comp (measurable_fst.prodMk
    ((measurable_replace j).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)))

theorem lin_cell (i : Fin n) (j : Fin m) {f : Profile n m → ℝ≥0∞} (hm : Measurable f) :
    (∫⁻ v, f v ∂Q n m) = ∫⁻ v, ∫⁻ t, f (cell v i j t) ∂U ∂Q n m := by
  have h : Measurable fun v ↦ ∫⁻ t, f (cell v i j t) ∂U :=
    Measurable.lintegral_prod_right (hm.comp (cell_meas i j))
  rw [lin_resample (D m) i hm, lin_resample (D m) i h]
  refine lintegral_congr fun v ↦ ?_
  rw [lin_resample U j (f := fun x ↦ f (Function.update v i x)) (hm.comp (measurable_update v))]
  simp only [cell, Function.update_self, Function.update_idem]

def charge (G : Fin m → Marg) (A : Auction n m) (i : Fin n) (j : Fin m) (v : Profile n m) :=
  alloc G A i j v * score (G j) (v i j) + other G A i j v

theorem charge_meas (hG : ∀ j, reg (G j)) (hA : A.IsAdmissible G) (i : Fin n) (j : Fin m) :
    Measurable (charge G A i j) :=
  ((measurable_alloc hG hA i j).mul
    ((measurable_score (hG j)).comp (Rules.measurable_bid i j))).add
    ((Finset.univ.erase j).measurable_sum fun k _ ↦
      ((measurable_draw (hG k)).comp (Rules.measurable_bid i k)).mul (measurable_alloc hG hA i k))

def onlyFav (i : Fin n) (j : Fin m) (f : Profile n m → ℝ) (v : Profile n m) :=
  if Fav i j v then ENNReal.ofReal (f v) else 0

theorem onlyFav_meas (i : Fin n) (j : Fin m) {f : Profile n m → ℝ} (hm : Measurable f) :
    Measurable (onlyFav i j f) :=
  Measurable.ite (measurableSet_setOfPred.mpr (fav_measurable i j))
    hm.ennreal_ofReal measurable_const

theorem cell_fav {v : Profile n m} (hv : inBox v) (i : Fin n) (j : Fin m)
    (f : Profile n m → ℝ) :
    (∫⁻ t, onlyFav i j f (cell v i j t) ∂U) =
      ∫⁻ t in Ioo 0 (cutoff i j v), ENNReal.ofReal (f (cell v i j t)) := by
  have he : (fun t ↦ onlyFav i j f (cell v i j t)) =ᵐ[U]
      (Ioo 0 (cutoff i j v)).indicator (fun t ↦ ENNReal.ofReal (f (cell v i j t))) := by
    have hn : ∀ᵐ t ∂U, t ≠ cutoff i j v := by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      exact atomlessU _
    filter_upwards [ae_open, hn] with t ht hne
    simp only [onlyFav, Set.indicator, fav_interval v i j ht hne]
  rw [lintegral_congr_ae he, lintegral_indicator measurableSet_Ioo, U, Rules.U,
    Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo_right (cutoff_in hv i j).2)]

theorem fav_bound (hG : ∀ j, reg (G j)) (hA : A.IsAdmissible G)
    (i : Fin n) (j : Fin m) :
    (∫⁻ v, onlyFav i j (pay G A i) v ∂Q n m) ≤
      (∫⁻ v, onlyFav i j (charge G A i j) v ∂Q n m) + ENNReal.ofReal (base (G j)) := by
  rw [lin_cell i j (onlyFav_meas i j (measurable_pay hG hA i)),
    lin_cell i j (onlyFav_meas i j (charge_meas hG hA i j))]
  refine le_trans (b := ∫⁻ v, (∫⁻ t, onlyFav i j (charge G A i j) (cell v i j t) ∂U) +
    ENNReal.ofReal (base (G j)) ∂Q n m) ?_ ?_
  · refine lintegral_mono_ae ((ae_box n m).mono fun v hv ↦ ?_)
    rw [cell_fav hv, cell_fav hv]
    simpa only [charge, cell_eq] using (slice_of_dsic hG hA v i j).charge (cutoff_in hv i j)
  · rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

def component (G : Fin m → Marg) (A : Auction n m) (i : Fin n) (j : Fin m) (v : Profile n m) :=
  if Fav i j v then ENNReal.ofReal (alloc G A i j v * score (G j) (v i j))
  else ENNReal.ofReal (draw (G j) (v i j) * alloc G A i j v)

theorem component_meas (hG : ∀ j, reg (G j)) (hA : A.IsAdmissible G)
    (i : Fin n) (j : Fin m) : Measurable (component G A i j) :=
  Measurable.ite (measurableSet_setOfPred.mpr (fav_measurable i j))
    ((measurable_alloc hG hA i j).mul
      ((measurable_score (hG j)).comp (Rules.measurable_bid i j))).ennreal_ofReal
    (((measurable_draw (hG j)).comp (Rules.measurable_bid i j)).mul
      (measurable_alloc hG hA i j)).ennreal_ofReal

theorem fav_sum {v : Profile n m} {i : Fin n} {j : Fin m}
    (h : Fav i j v) (f : Fin m → Profile n m → ℝ) :
    (∑ k, onlyFav i k (f k) v) = ENNReal.ofReal (f j v) := by
  unfold onlyFav
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    (fun _ _ he ↦ ite_eq_right fun hk ↦ he (fav_unique hk h))]
  exact ite_eq_left h

theorem component_sum (hG : ∀ j, reg (G j)) (hA : A.IsAdmissible G) (hm : 0 < m)
    (i : Fin n) (v : Profile n m) :
    (∑ j, onlyFav i j (charge G A i j) v) = ∑ j, component G A i j v := by
  obtain ⟨j, hj⟩ := fav_exists hm i v
  have hn (k : Fin m) := mul_nonneg (draw_nonneg (hG k) (v i k)) (alloc_unit hG hA i k v).1
  rw [fav_sum hj, ← Finset.add_sum_erase _ (fun k ↦ component G A i k v) (Finset.mem_univ j),
    charge, other, ENNReal.ofReal_add (mul_nonneg (alloc_unit hG hA _ _ _).1 (score_nonneg _ _))
      (Finset.sum_nonneg fun k _ ↦ hn k), ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hn k)]
  exact congrArg₂ (· + ·) (ite_eq_left hj).symm (Finset.sum_congr rfl fun k hk ↦
    (ite_eq_right fun h ↦ (Finset.mem_erase.mp hk).1 (fav_unique h hj)).symm)

theorem row_bound (hG : ∀ j, reg (G j)) (hA : A.IsAdmissible G) (hm : 0 < m)
    (i : Fin n) :
    (∫⁻ v, ENNReal.ofReal (pay G A i v) ∂Q n m) ≤
      ∑ j, ((∫⁻ v, component G A i j v ∂Q n m) + ENNReal.ofReal (base (G j))) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ fav_bound hG hA i j
  rw [Finset.sum_add_distrib, ← lintegral_finsetSum _
    (fun j _ ↦ onlyFav_meas i j (measurable_pay hG hA i)),
    ← lintegral_finsetSum _ (fun j _ ↦ onlyFav_meas i j (charge_meas hG hA i j))] at h
  rw [Finset.sum_add_distrib, ← lintegral_finsetSum _ (fun j _ ↦ component_meas hG hA i j)]
  refine le_trans ?_ (h.trans ?_)
  · exact lintegral_mono fun v ↦
      (fav_sum (fav_exists hm i v).choose_spec (fun _ ↦ pay G A i)).ge
  · exact add_le_add (lintegral_mono fun v ↦ (component_sum hG hA hm i v).le) le_rfl

end PricePair.Upper

end
end

/-
A uniform bound for all quantile cutoffs
-/

section
open MeasureTheory Set Filter Arxiv.«2403.03937»
open scoped ENNReal Classical Topology

noncomputable section
namespace PricePair.Upper

variable {n m : ℕ}


variable {p S a b T : ℝ} {K : ℕ}

structure Window (p a b T : ℝ) : Prop where
  lo : 0 ≤ a
  hi : a ≤ 1
  nn : 0 ≤ b
  wide : p ≤ T
  end_le : p ≤ a * T
  gap : p - a * p ≤ b

theorem decay_power (hp : p ∈ Icc (0 : ℝ) 1) (hK : 6 * S ≤ (K : ℝ)) :
    (1 - p) ^ K ≤ Real.exp (-(6 * (p * S))) := by
  have he : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hp.2) he K).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hK hp.1]

theorem decay_small {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/4) :
    Real.exp (-(6 * x)) ≤ 1 - 9/4 * x := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h := Real.add_one_le_exp (6*x)
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 1 - 9/4*x by linarith), mul_le_mul_of_nonneg_left hx' hx]

theorem decay_large {x : ℝ} (hx : 0 < x) :
    Real.exp (-(6 * x)) ≤ 7 / (256 * x ^ 2) := by
  have he : 15/2 * x ≤ Real.exp (3*x) := by
    calc
      _ = 3*x*(5/2) := by ring
      _ ≤ Real.exp (3*x-1) * Real.exp 1 :=
        mul_le_mul (by linarith [Real.add_one_le_exp (3*x-1)])
          (by linarith [Real.exp_one_gt_d9]) (by norm_num) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, sub_add_cancel]
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _), div_mul_eq_mul_div,
    le_div_iff₀ (by positivity : 0 < 256 * x ^ 2)]
  rw [show 6*x = 3*x+3*x by ring, Real.exp_add]
  nlinarith only [pow_le_pow_left₀ (by positivity) he 2, sq_nonneg x]

theorem small_window (hp : p ∈ Icc (0 : ℝ) 1) (hS : 2 ≤ S) (hx : p*S ≤ 1/4)
    (hK : 6*S ≤ (K : ℝ)) :
    Window p (p*S) p (1/S) ∧
      (1-p)^(K+1) ≤ (1-p*S)*(1-p) - p*S^2*(1/S-p) := by
  have hs : 0 < S := by linarith
  have hn := hp.1
  have hp' : p ≤ 1/8 := by nlinarith
  have hn' : 0 ≤ p*S := mul_nonneg hn hs.le
  refine ⟨⟨hn', by linarith, hn, (le_div_iff₀ hs).mpr (by linarith),
    by field_simp; exact le_rfl, by nlinarith [mul_nonneg hn' hn]⟩, ?_⟩
  have H := (decay_power hp hK).trans (decay_small hn' hx)
  rw [pow_succ]
  refine (mul_le_mul_of_nonneg_right H (sub_nonneg.mpr hp.2)).trans ?_
  have h : p*S^2*(1/S-p) = p*S - (p*S)^2 := by field_simp
  rw [h]
  nlinarith only [sq_nonneg (p*S), mul_le_mul_of_nonneg_right hp' hn', hn']

theorem large_window (hp : p ∈ Icc (0 : ℝ) 1) (hS : 2 ≤ S) (hx : 1/4 < p*S)
    (hK : 6*S ≤ (K : ℝ)) :
    ∃ a b T, Window p a b T ∧
      (1-p)^(K+2) ≤ (1-a)*(1-p) - b*S^2*(T-p) := by
  have hs : 0 < S := by linarith
  have hp' : 0 < p := by nlinarith [hp.1]
  have hd := sub_nonneg.mpr hp.2
  let δ := (1-p)/(16*S^2*p)
  let t := p+δ
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδ' : δ ≤ p := by
    unfold δ
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hp', pow_le_pow_left₀ (by norm_num) hx.le 2]
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 2*p := by unfold t; linarith
  have ht'' : p ≤ t := le_add_of_nonneg_right hδ
  have hid : 1-p/t = δ/t := by field_simp; unfold t; ring
  have ha : p/t ≤ 1 := (div_le_one ht).mpr ht''
  refine ⟨p/t, δ, t, ⟨by positivity, ha, hδ, ht'', by rw [div_mul_cancel₀ _ ht.ne'], ?_⟩, ?_⟩
  · rw [show p - p/t*p = (1-p/t)*p by ring, hid, div_mul_eq_mul_div, div_le_iff₀ ht]
    exact mul_le_mul_of_nonneg_left ht'' hδ
  have h₁ : δ*S^2*t ≤ (1-p)/8 := by
    refine (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ δ*S^2)).trans ?_
    unfold δ
    field_simp
    linarith
  have h₂ : δ*S^2*δ ≤ 1/8 * (δ/t) * (1-p) := by
    rw [show 1/8 * (δ/t) * (1-p) = (1-p)/8*δ/t by ring, le_div_iff₀ ht]
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hδ]
  have h₃ : Real.exp (-(6*(p*S))) * (1-p) ≤ 7/8 * (δ/t) := by
    refine (mul_le_mul_of_nonneg_right (decay_large (by positivity : 0 < p*S)) hd).trans ?_
    rw [show 7 / (256 * (p*S)^2) * (1-p) = 7/8 * (δ/(2*p)) by unfold δ; field_simp; ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hδ ht ht') (by norm_num)
  rw [show t-p = δ by unfold t; ring, hid, pow_succ, pow_succ]
  have h₄ := (mul_le_mul_of_nonneg_right (decay_power hp hK) hd).trans h₃
  nlinarith only [h₂, mul_le_mul_of_nonneg_right h₄ hd]

theorem window_bound (hp : p ∈ Icc (0 : ℝ) 1) (hS : 2 ≤ S)
    (hsq : S ^ 2 = (n : ℝ) * m) (hn : 0 < n) (hK : 6*S ≤ (K : ℝ)) :
    ∃ a b T, Window p a b T ∧
      1 + b * ((n : ℝ)*m*((T-p)*(1-p)^(n-1))) ≤ minProb (n+(K+1)) p + (1-a)*(1-p)^n := by
  have h : ∃ a b T, Window p a b T ∧
      (1-p)^(K+2) ≤ (1-a)*(1-p) - b*S^2*(T-p) := by
    rcases le_or_gt (p*S) (1/4) with hx | hx
    · obtain ⟨hw, hb⟩ := small_window hp hS hx hK
      exact ⟨_, _, _, hw, (pow_le_pow_of_le_one (sub_nonneg.mpr hp.2)
        (sub_le_self _ hp.1) (by omega : K+1 ≤ K+2)).trans hb⟩
    · exact large_window hp hS hx hK
  obtain ⟨a, b, T, hw, hb⟩ := h
  refine ⟨a, b, T, hw, ?_⟩
  have id₁ : (1-p)^n = (1-p)*(1-p)^(n-1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have id₂ : (1-p)^(n+(K+1)) = (1-p)^(K+2)*(1-p)^(n-1) := by
    rw [← pow_add, show K+2+(n-1) = n+(K+1) by omega]
  rw [minProb, id₂, id₁, ← hsq]
  nlinarith only [mul_le_mul_of_nonneg_right hb (pow_nonneg (sub_nonneg.mpr hp.2) (n-1))]

end PricePair.Upper

end
end

/-
Independent rows and a weighted bound on nonfavorite items
-/

section
open MeasureTheory Set Filter Arxiv.«2403.03937»
open scoped ENNReal Classical Topology

noncomputable section
namespace PricePair.Upper

variable {n m : ℕ}


/-- A row contributes `1/q` only when column `k` witnesses that `j` need not be favorite. -/
def rect (p T : ℝ) (j k : Fin m) (v : Fin m → ℝ) : ℝ≥0∞ :=
  if v j ∈ Ioc p T ∧ v k ≤ v j then ENNReal.ofReal (1 / v j) else 0

variable {p T : ℝ} {j k : Fin m}

theorem rect_meas (p T : ℝ) (j k : Fin m) : Measurable (rect p T j k) :=
  Measurable.ite ((measurableSet_Ioc.preimage (measurable_pi_apply j)).inter
    (measurableSet_le (measurable_pi_apply k) (measurable_pi_apply j)))
      (measurable_const.div (measurable_pi_apply j)).ennreal_ofReal measurable_const

theorem rect_inner (p T : ℝ) (hjk : k ≠ j) {v : Fin m → ℝ} (hv : v j ∈ I) :
    (∫⁻ t, rect p T j k (Function.update v k t) ∂U) =
      (Ioc p T).indicator (fun _ ↦ (1 : ℝ≥0∞)) (v j) := by
  simp only [rect, Function.update_self, Function.update_of_ne hjk.symm]
  by_cases h : v j ∈ Ioc p T
  · simp only [h, true_and, indicator_of_mem]
    change (∫⁻ t, (Iic (v j)).indicator (fun _ ↦ ENNReal.ofReal (1 / v j)) t ∂U) = 1
    rw [lintegral_indicator measurableSet_Iic, setLIntegral_const, Iprob' (Ioo_subset_Icc_self hv),
      ← ENNReal.ofReal_mul (by have := hv.1; positivity), div_mul_cancel₀ _ hv.1.ne',
      ENNReal.ofReal_one]
  · simp [h]

theorem rect_bound (p T : ℝ) (hjk : k ≠ j) :
    (∫⁻ v, rect p T j k v ∂D m) ≤ ENNReal.ofReal (T-p) := by
  have h := measurePreserving_eval (fun _ ↦ U) j
  rw [lin_resample U k (rect_meas p T j k)]
  have he : (∫⁻ v, ∫⁻ t, rect p T j k (Function.update v k t) ∂U ∂D m) =
      ∫⁻ v, (Ioc p T).indicator (fun _ ↦ (1 : ℝ≥0∞)) (v j) ∂D m :=
    lintegral_congr_ae ((h.quasiMeasurePreserving.ae ae_open).mono fun _ hv ↦ rect_inner p T hjk hv)
  rw [he, h.lintegral_comp (measurable_const.indicator measurableSet_Ioc),
    lintegral_indicator measurableSet_Ioc, setLIntegral_const, one_mul, ← Real.volume_Ioc]
  exact Measure.restrict_le_self _

def pass (p : ℝ) : RV ℝ :=
  1 - flag (fun x ↦ x ≤ p) (measurableSet_setOfPred.mp measurableSet_Iic)

theorem pass_apply (p x : ℝ) : pass p x = if p < x then 1 else 0 := by
  by_cases h : p < x
  · simp [pass, h, h.not_ge]
  · simp [pass, h, le_of_not_gt h]

theorem pass_mean (hp : p ∈ Icc (0 : ℝ) 1) : E U (pass p) = 1-p := by
  rw [pass, E_sub, E_one, E_flag]
  change 1 - U.real (Iic p) = 1-p
  rw [measureReal_def, Iprob' hp, ENNReal.toReal_ofReal hp.1]

def clearRows (s : Finset (Fin n)) (p : ℝ) (j : Fin m) : RV (Profile n m) :=
  ∏ i ∈ s, atCoord i (atCoord j (pass p))

theorem clear_apply (s : Finset (Fin n)) (p : ℝ) (j : Fin m) (v : Profile n m) :
    clearRows s p j v = if ∀ i ∈ s, p < v i j then 1 else 0 := by
  simp only [clearRows, rv_prod_apply, coord_apply, pass_apply]
  split_ifs with h
  · exact Finset.prod_eq_one (fun i hi ↦ ite_eq_left (h i hi))
  · push Not at h
    obtain ⟨i, hi, hh⟩ := h
    exact Finset.prod_eq_zero hi (ite_eq_right (not_lt.mpr hh))

theorem clear_pos (s : Finset (Fin n)) (p : ℝ) (j : Fin m) (v : Profile n m) :
    0 ≤ clearRows s p j v := by
  rw [clear_apply]
  split <;> norm_num

theorem clear_mean (s : Finset (Fin n)) (hp : p ∈ Icc (0 : ℝ) 1) (j : Fin m) :
    (∫⁻ v, ENNReal.ofReal (clearRows s p j v) ∂Q n m) = ENNReal.ofReal ((1-p)^s.card) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (clearRows s p j).integrable_of_isFiniteMeasure
    (ae_of_all _ (clear_pos s p j)), ← E, clearRows, Q, E_product, D, E_coord, pass_mean hp]

def joint (p T : ℝ) (j k : Fin m) (i : Fin n) (v : Profile n m) :=
  rect p T j k (v i) * ENNReal.ofReal (clearRows (Finset.univ.erase i) p j v)

theorem joint_meas (p T : ℝ) (j k : Fin m) (i : Fin n) :
    Measurable (joint p T j k i) :=
  ((rect_meas p T j k).comp (measurable_pi_apply i)).mul
    (clearRows (Finset.univ.erase i) p j).measurable.ennreal_ofReal

theorem joint_bound (hp : p ∈ Icc (0 : ℝ) 1) (hT : p ≤ T) (hjk : k ≠ j) (i : Fin n) :
    (∫⁻ v, joint p T j k i v ∂Q n m) ≤ ENNReal.ofReal ((T-p)*(1-p)^(n-1)) := by
  let c := clearRows (Finset.univ.erase i) p j
  have he (v : Profile n m) (x : Fin m → ℝ) : c (Function.update v i x) = c v := by
    simp only [c, clearRows, rv_prod_apply, coord_apply]
    exact Finset.prod_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]
  have h (v : Profile n m) :
      (∫⁻ x, joint p T j k i (Function.update v i x) ∂D m) =
        (∫⁻ x, rect p T j k x ∂D m) * ENNReal.ofReal (c v) := by
    unfold joint
    unfold c at he ⊢
    simp only [Function.update_self, he, lintegral_mul_const _ (rect_meas _ _ _ _)]
  rw [lin_resample (D m) i (joint_meas p T j k i)]
  simp_rw [h]
  rw [lintegral_const_mul _ c.measurable.ennreal_ofReal]
  unfold c
  rw [clear_mean _ hp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_mul (sub_nonneg.mpr hT)]
  exact mul_le_mul_left (rect_bound p T hjk) _

def total (p T : ℝ) (j : Fin m) (v : Profile n m) :=
  ∑ i, ∑ k ∈ Finset.univ.erase j, joint p T j k i v

theorem total_meas (p T : ℝ) (j : Fin m) :
    Measurable (total (n := n) p T j) :=
  Finset.univ.measurable_sum fun i _ ↦ (Finset.univ.erase j).measurable_sum fun k _ ↦
    joint_meas p T j k i

theorem total_bound (hp : p ∈ Icc (0 : ℝ) 1) (hT : p ≤ T) (j : Fin m) :
    (∫⁻ v, total p T j v ∂Q n m) ≤ ENNReal.ofReal ((n : ℝ)*m*((T-p)*(1-p)^(n-1))) := by
  rw [show total (n := n) p T j = fun v ↦ ∑ i, ∑ k ∈ Finset.univ.erase j, joint p T j k i v
    from rfl, lintegral_finsetSum _ (fun i _ ↦
      (Finset.univ.erase j).measurable_sum fun k _ ↦ joint_meas p T j k i)]
  refine le_trans (b := ∑ _i : Fin n, ∑ _k : Fin m, ENNReal.ofReal ((T-p)*(1-p)^(n-1))) ?_ ?_
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [lintegral_finsetSum _ (fun k _ ↦ joint_meas p T j k i)]
    exact (Finset.sum_le_sum fun k hk ↦ joint_bound hp hT (Finset.mem_erase.mp hk).1 i).trans
      (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))
  · rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (n : ℝ)*m)]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_mul (by positivity : 0 ≤ (n : ℝ)), ENNReal.ofReal_natCast, mul_assoc]
    apply le_refl

theorem total_ge {v : Profile n m} {i : Fin n} (hc : ∀ r, p < v r j)
    (hf : ¬ Fav i j v) (ht : v i j ≤ T) :
    ENNReal.ofReal (1 / v i j) ≤ ∑ k ∈ Finset.univ.erase j, joint p T j k i v := by
  obtain ⟨k, hne, hle⟩ := nonfav hf
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_erase.mpr
    ⟨hne, Finset.mem_univ k⟩))
  rw [joint, clear_apply, ite_eq_left (fun r _ ↦ hc r), ENNReal.ofReal_one, mul_one, rect,
    ite_eq_left (show v i j ∈ Ioc p T ∧ v i k ≤ v i j from ⟨⟨hc i, ht⟩, hle⟩)]

/-- Bound a test on the event that column `j` misses the initial interval.
    The term involving `total` pays for nonfavorites in the short window `(p,T]`. -/
theorem window_integral {a b d R : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hT : p ≤ T)
    (ha : 0 ≤ a) (had : a ≤ d) (hb : 0 ≤ b) (hR : 0 ≤ R)
    (hcost : d + b * ((n : ℝ)*m*((T-p)*(1-p)^(n-1))) ≤ R + (d-a)*(1-p)^n)
    (j : Fin m) (Y : Profile n m → ℝ≥0∞)
    (hon : ∀ v, inBox v → (∀ i, p < v i j) →
      Y v ≤ ENNReal.ofReal a + ENNReal.ofReal b * total p T j v)
    (hoff : ∀ v, inBox v → ¬ (∀ i, p < v i j) → Y v ≤ ENNReal.ofReal d) :
    (∫⁻ v, Y v ∂Q n m) ≤ ENNReal.ofReal R := by
  let w := clearRows (n := n) Finset.univ p j
  have hd := ha.trans had
  have hea := sub_nonneg.mpr had
  have hq := sub_nonneg.mpr hp.2
  have hw : (∫⁻ v, ENNReal.ofReal (d-a) * ENNReal.ofReal (w v) ∂Q n m) =
      ENNReal.ofReal ((d-a)*(1-p)^n) := by
    rw [lintegral_const_mul _ w.measurable.ennreal_ofReal]
    unfold w
    rw [clear_mean _ hp, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_mul hea]
  apply ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal ((d-a)*(1-p)^n)) ENNReal.ofReal_ne_top
  refine le_trans (b := ∫⁻ v, ENNReal.ofReal d + ENNReal.ofReal b * total p T j v ∂Q n m) ?_ ?_
  · rw [← hw, ← lintegral_add_right _ (g := fun v ↦ ENNReal.ofReal (d-a) * ENNReal.ofReal (w v))
      (measurable_const.mul w.measurable.ennreal_ofReal)]
    refine lintegral_mono_ae ((ae_box n m).mono fun v hv ↦ ?_)
    have he : w v = if ∀ i, p < v i j then 1 else 0 := by simp [w, clear_apply]
    rw [he]
    split_ifs with hc
    · rw [ENNReal.ofReal_one, mul_one]
      refine (add_le_add (hon v hv hc) le_rfl).trans ?_
      rw [add_right_comm, ← ENNReal.ofReal_add ha hea, add_sub_cancel]
    · rw [ENNReal.ofReal_zero, mul_zero, add_zero]
      exact (hoff v hv hc).trans le_self_add
  · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ (total_meas _ _ _)]
    refine (add_le_add le_rfl (mul_le_mul_right (total_bound hp hT j) _)).trans ?_
    rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add hd (by
        have := sub_nonneg.mpr hT
        positivity), ← ENNReal.ofReal_add hR (by positivity)]
    exact ENNReal.ofReal_le_ofReal hcost

variable {G : Fin m → Marg} {A : Auction n m}

theorem cap_ofReal (hG : ∀ j, reg (G j)) (hA : A.IsAdmissible G)
    (j : Fin m) (v : Profile n m) :
    ∑ i, ENNReal.ofReal (alloc G A i j v) ≤ 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (alloc_unit hG hA i j v).1),
    ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (cap_alloc hG hA j v)

theorem active_sum {a b r : ℝ} (hG : ∀ j, reg (G j)) (hA : A.IsAdmissible G)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : r ≤ a*T) (hg : r-a*p ≤ b)
    (v : Profile n m) (hv : inBox v) (hc : ∀ i, p < v i j) (Y : Fin n → ℝ≥0∞)
    (hf : ∀ i, Fav i j v → Y i = 0)
    (hn : ∀ i, ¬ Fav i j v → Y i ≤ ENNReal.ofReal (alloc G A i j v * r / v i j)) :
    ∑ i, Y i ≤ ENNReal.ofReal a + ENNReal.ofReal b * total p T j v := by
  have h (i : Fin n) : Y i ≤ ENNReal.ofReal a * ENNReal.ofReal (alloc G A i j v) +
      ENNReal.ofReal b * (∑ k ∈ Finset.univ.erase j, joint p T j k i v) := by
    by_cases hi : Fav i j v
    · rw [hf i hi]; exact bot_le
    refine (hn i hi).trans ?_
    have hx := alloc_unit hG hA i j v
    have hq := (hv i j).1
    rw [← ENNReal.ofReal_mul ha]
    by_cases ht : v i j ≤ T
    · refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right (total_ge hc hi ht) _))
      rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add (mul_nonneg ha hx.1) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hh : r - a * v i j ≤ b := by nlinarith only [hg, mul_le_mul_of_nonneg_left (hc i).le ha]
      have hh' := (mul_le_mul_of_nonneg_left hh hx.1).trans (mul_le_of_le_one_left hb hx.2)
      field_simp
      nlinarith only [hh']
    · refine le_trans ?_ le_self_add
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ hq]
      have hr := he.trans (mul_le_mul_of_nonneg_left (le_of_not_ge ht) ha)
      nlinarith only [mul_le_mul_of_nonneg_left hr hx.1]
  refine (Finset.sum_le_sum fun i _ ↦ h i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, total]
  exact add_le_add (mul_le_of_le_one_right' (cap_ofReal hG hA j v)) le_rfl

def extraBase (G : Fin m → Marg) (A : Auction n m) (i : Fin n) (j : Fin m) (v : Profile n m) :=
  if Fav i j v then (0 : ℝ≥0∞) else ENNReal.ofReal (alloc G A i j v / v i j)

theorem extraBase_meas (hG : ∀ j, reg (G j)) (hA : A.IsAdmissible G) (i : Fin n) (j : Fin m) :
    Measurable (extraBase G A i j) :=
  Measurable.ite (measurableSet_setOfPred.mpr (fav_measurable i j)) measurable_const
    ((measurable_alloc hG hA i j).div (Rules.measurable_bid i j)).ennreal_ofReal

theorem base_bound {S : ℝ} (hG : ∀ j, reg (G j)) (hA : A.IsAdmissible G)
    (hs : 0 < S) (hsq : S^2 = (n : ℝ)*m) (j : Fin m) :
    (∫⁻ v, ∑ i, extraBase G A i j v ∂Q n m) ≤ ENNReal.ofReal (2*S) := by
  refine window_integral (p := 0) (T := 1/S) (a := S) (b := 1) (d := S)
    ⟨le_rfl, by norm_num⟩ (by positivity) hs.le le_rfl zero_le_one (by positivity) ?_ j _
      (fun v hv hc ↦ ?_) (fun v hv hc ↦ (hc fun i ↦ (hv i j).1).elim)
  · rw [← hsq, sub_zero, sub_zero, one_pow, one_pow, sub_self, zero_mul, add_zero]
    field_simp
    linarith
  · refine active_sum (T := 1/S) (r := 1) hG hA hs.le zero_le_one
      (by field_simp; exact le_rfl) (by simp) v hv hc _ ?_ ?_
    · exact fun _ hi ↦ ite_eq_left hi
    · intro i hi
      rw [extraBase, ite_eq_right hi, mul_one]

end PricePair.Upper

end
end

/-
Quantile tests and their integral against the revenue curve
-/

section
open MeasureTheory Set Filter Arxiv.«2403.03937»
open scoped ENNReal Classical Topology

noncomputable section
namespace PricePair.Upper

variable {n m : ℕ}


variable {F : Marg} {q z p S : ℝ} {G : Fin m → Marg} {A : Auction n m}

def prefLevel (F : Marg) (q z : ℝ) :=
  ∫⁻ t in Ioo (0 : ℝ) q, if z ≤ score F t then (1 : ℝ≥0∞) else 0

theorem pref_alt (F : Marg) (q z : ℝ) :
    prefLevel F q z =
      ∫⁻ t, if t ∈ Ioo 0 q ∧ z ≤ score F t then (1 : ℝ≥0∞) else 0 := by
  rw [prefLevel, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun t ↦ ?_
  by_cases h : t ∈ Ioo 0 q <;> simp [h]

theorem pref_meas (hF : reg F) : Measurable fun x : ℝ × ℝ ↦ prefLevel F x.1 x.2 := by
  simp_rw [pref_alt]
  apply Measurable.lintegral_prod_right
  exact Measurable.ite (((measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))).inter
    (measurableSet_le (measurable_snd.comp measurable_fst) ((measurable_score hF).comp
      measurable_snd))) measurable_const measurable_const

theorem pref_le (F : Marg) (q z : ℝ) : prefLevel F q z ≤ ENNReal.ofReal q := by
  refine le_trans (b := ∫⁻ _t in Ioo (0 : ℝ) q, (1 : ℝ≥0∞)) ?_ ?_
  · exact lintegral_mono fun _ ↦ by split <;> simp
  · rw [setLIntegral_const, one_mul, Real.volume_Ioo, sub_zero]

theorem pref_cut (hq : q ∈ I) (hp : Cut (score F) z p) :
    prefLevel F q z ≤ ENNReal.ofReal p := by
  rw [pref_alt]
  refine le_trans (b := ∫⁻ t, (Ioc (0 : ℝ) p).indicator (fun _ ↦ (1 : ℝ≥0∞)) t) ?_ ?_
  · refine lintegral_mono fun t ↦ ?_
    split_ifs with h
    · rw [indicator_of_mem (show t ∈ Ioc 0 p from
        ⟨h.1.1, hp.above t ⟨h.1.1, h.1.2.trans hq.2⟩ h.2⟩)]
    · exact bot_le
  · rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero]

theorem pref_integral (hF : reg F) (q : ℝ) :
    (∫⁻ z in Ioi (0 : ℝ), prefLevel F q z) =
      ∫⁻ t in Ioo (0 : ℝ) q, ENNReal.ofReal (score F t) := by
  have h := layer (μ := volume.restrict (Ioo 0 q)) (w := fun _ ↦ 1)
    measurable_const (ae_of_all _ (fun _ ↦ zero_le_one)) (measurable_score hF)
  simpa only [prefLevel, level, one_mul, ENNReal.ofReal_one] using h.symm

def test (G : Fin m → Marg) (A : Auction n m) (i : Fin n) (j : Fin m)
    (v : Profile n m) (z : ℝ) : ℝ≥0∞ :=
  if Fav i j v then
    if z ≤ score (G j) (v i j) then ENNReal.ofReal (alloc G A i j v) else 0
  else ENNReal.ofReal (alloc G A i j v / v i j) * prefLevel (G j) (v i j) z

set_option maxHeartbeats 1000000 in
theorem test_meas (hG : ∀ j, reg (G j)) (hA : A.IsAdmissible G) (i : Fin n) (j : Fin m) :
    Measurable (Function.uncurry (test G A i j)) := by
  have hq : Measurable fun a : Profile n m × ℝ ↦ a.1 i j :=
    (Rules.measurable_bid i j).comp measurable_fst
  have hx : Measurable fun a : Profile n m × ℝ ↦ alloc G A i j a.1 :=
    (measurable_alloc hG hA i j).comp measurable_fst
  exact Measurable.ite ((measurableSet_setOfPred.mpr (fav_measurable i j)).preimage measurable_fst)
    (Measurable.ite (measurableSet_le measurable_snd ((measurable_score (hG j)).comp hq))
      hx.ennreal_ofReal measurable_const)
    ((hx.div hq).ennreal_ofReal.mul ((pref_meas (hG j)).comp (hq.prodMk measurable_snd)))

theorem test_representation (hG : ∀ j, reg (G j)) (hA : A.IsAdmissible G)
    (i : Fin n) (j : Fin m) {v : Profile n m} (hv : inBox v) :
    component G A i j v ≤ (∫⁻ z in Ioi (0 : ℝ), test G A i j v z) +
      extraBase G A i j v * ENNReal.ofReal (base (G j)) := by
  have hx := (alloc_unit hG hA i j v).1
  have hq := hv i j
  by_cases h : Fav i j v
  · have he : test G A i j v = (Iic (score (G j) (v i j))).indicator
        (fun _ ↦ ENNReal.ofReal (alloc G A i j v)) := by
      ext z
      simp [test, h, Set.indicator]
    rw [component, ite_eq_left h, extraBase, ite_eq_left h, zero_mul, add_zero, he,
      lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      setLIntegral_const, inter_comm, Ioi_inter_Iic, Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul hx]
  · simp only [test, component, extraBase, ite_eq_right h, draw, clip_eq hq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, pref_integral (hG j),
      mul_comm (V _ _), ENNReal.ofReal_mul hx]
    refine (mul_le_mul_right (V_upper (hG j) hq) (ENNReal.ofReal (alloc G A i j v))).trans ?_
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hx, mul_one_div]

theorem test_le (hG : ∀ j, reg (G j)) (hA : A.IsAdmissible G)
    (i : Fin n) (j : Fin m) {v : Profile n m} (hv : inBox v) (z : ℝ) :
    test G A i j v z ≤ ENNReal.ofReal (alloc G A i j v) := by
  unfold test
  split_ifs
  · exact le_rfl
  · exact bot_le
  · refine (mul_le_mul_right (pref_le _ _ _) _).trans ?_
    rw [← ENNReal.ofReal_mul (div_nonneg (alloc_unit hG hA i j v).1 (hv i j).1.le),
      div_mul_cancel₀ _ (hv i j).1.ne']

theorem test_bound {K : ℕ} (hG : ∀ j, reg (G j)) (hA : A.IsAdmissible G)
    (hS : 2 ≤ S) (hsq : S^2 = (n : ℝ)*m) (hn : 0 < n) (hK : 6*S ≤ (K : ℝ))
    (j : Fin m) (z : ℝ) :
    (∫⁻ v, ∑ i, test G A i j v z ∂Q n m) ≤ level U (beta (n+(K+1))) (score (G j)) z := by
  obtain ⟨p, hp⟩ := has_cut (score_anti (hG j)) z
  obtain ⟨a, b, T, hw, hc⟩ := window_bound hp.bound hS hsq hn hK
  rw [beta_formula _ hp]
  have hR : 0 ≤ minProb (n+(K+1)) p :=
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp.bound.2) (sub_le_self _ hp.bound.1))
  refine window_integral hp.bound hw.wide hw.lo hw.hi hw.nn hR hc j _ ?_ ?_
  · intro v hv hh
    refine active_sum hG hA hw.lo hw.nn hw.end_le hw.gap v hv hh _ ?_ ?_
    · intro i hi
      have hno : ¬z ≤ score (G j) (v i j) := fun h ↦ (hh i).not_ge (hp.above _ (hv i j) h)
      rw [test, ite_eq_left hi, ite_eq_right hno]
    · intro i hi
      rw [test, ite_eq_right hi]
      refine (mul_le_mul_right (pref_cut (hv i j) hp) _).trans ?_
      rw [← ENNReal.ofReal_mul (div_nonneg (alloc_unit hG hA i j v).1 (hv i j).1.le),
        div_mul_eq_mul_div]
  · intro v hv _
    rw [ENNReal.ofReal_one]
    exact (Finset.sum_le_sum fun i _ ↦ test_le hG hA i j hv z).trans (cap_ofReal hG hA j v)

/-- The tests are dominated after averaging over the market, uniformly in the score level. -/
theorem test_integral_bound {K : ℕ} (hG : ∀ j, reg (G j)) (hA : A.IsAdmissible G)
    (hS : 2 ≤ S) (hsq : S^2 = (n : ℝ)*m) (hn : 0 < n) (hK : 6*S ≤ (K : ℝ))
    (j : Fin m) :
    (∫⁻ v, ∑ i, (∫⁻ z in Ioi (0 : ℝ), test G A i j v z) ∂Q n m) ≤
      scoreCost (n+(K+1)) (G j) := by
  have hm : Measurable (Function.uncurry
      fun v : Profile n m ↦ fun z : ℝ ↦ ∑ i, test G A i j v z) :=
    Finset.univ.measurable_sum fun i _ ↦ test_meas hG hA i j
  rw [score_layers (hG j)]
  refine le_trans (b := ∫⁻ v, (∫⁻ z in Ioi (0 : ℝ), ∑ i, test G A i j v z) ∂Q n m) ?_ ?_
  · refine lintegral_mono fun v ↦ ?_
    rw [lintegral_finsetSum _ (f := fun i z ↦ test G A i j v z)
      (fun i _ ↦ (test_meas hG hA i j).comp (measurable_const.prodMk measurable_id))]
  · rw [lintegral_lintegral_swap hm.aemeasurable]
    exact lintegral_mono (test_bound hG hA hS hsq hn hK j)

theorem item_bound {K : ℕ} (hG : ∀ j, reg (G j)) (hA : A.IsAdmissible G)
    (hS : 2 ≤ S) (hsq : S^2 = (n : ℝ)*m) (hn : 0 < n) (hK : 6*S ≤ (K : ℝ))
    (j : Fin m) :
    (∑ i, ((∫⁻ v, component G A i j v ∂Q n m) + ENNReal.ofReal (base (G j)))) ≤
      spa (n+(K+1)+1) (G j) := by
  let B := ENNReal.ofReal (base (G j))
  have he : Measurable (fun v ↦ ∑ i, extraBase G A i j v) :=
    Finset.univ.measurable_sum fun i _ ↦ extraBase_meas hG hA i j
  have h : (∫⁻ v, ∑ i, component G A i j v ∂Q n m) ≤
      scoreCost (n+(K+1)) (G j) + ENNReal.ofReal (2*S) * B := by
    refine le_trans (b := ∫⁻ v, (∑ i, ∫⁻ z in Ioi (0 : ℝ), test G A i j v z) +
      (∑ i, extraBase G A i j v) * B ∂Q n m) ?_ ?_
    · refine lintegral_mono_ae ((ae_box n m).mono fun v hv ↦ ?_)
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ test_representation hG hA i j hv
    · rw [lintegral_add_right _ (g := fun v ↦ (∑ i, extraBase G A i j v) * B)
        (he.mul measurable_const), lintegral_mul_const _ he]
      exact add_le_add (test_integral_bound hG hA hS hsq hn hK j)
        (mul_le_mul_left (base_bound hG hA (by linarith) hsq j) _)
  rw [Finset.sum_add_distrib, ← lintegral_finsetSum _ (fun i _ ↦ component_meas hG hA i j),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine le_trans (add_le_add h le_rfl) (le_trans ?_ (cover (hG j) (N := n+(K+1)) (by omega)))
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  unfold B
  rw [← add_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (by linarith) (by positivity),
    ← ENNReal.ofReal_mul (by linarith [Nat.cast_nonneg (α := ℝ) n])]
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul_of_nonneg_right ?_ (base_nonneg (hG j))
  push_cast
  linarith

/-- Separate second-price auctions cover every admissible mechanism, including lotteries. -/
theorem sufficient_extra {K : ℕ} (hS : 2 ≤ S) (hsq : S^2 = (n : ℝ)*m)
    (hn : 0 < n) (hm : 0 < m) (hK : 6*S ≤ (K : ℝ)) :
    Suffices n m (K+1+1) := by
  intro G hG
  rw [← Nat.add_assoc]
  apply reduction hG
  intro A hA
  refine (Finset.sum_le_sum fun i _ ↦ row_bound hG hA hm i).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ ↦ item_bound hG hA hS hsq hn hK j

end PricePair.Upper

namespace PricePair

variable {n m : ℕ}

/-- A uniform explicit upper bound. -/
theorem upper_bound (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∃ k : ℕ, Suffices n m k ∧ (k : ℝ) ≤ 8 * Real.sqrt ((n : ℝ)*m) := by
  let S := Real.sqrt ((n : ℝ)*m)
  have hsq : S^2 = (n : ℝ)*m := Real.sq_sqrt (by positivity)
  have hS : 2 ≤ S := by
    have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have hm' : 2 ≤ (m : ℝ) := by exact_mod_cast hm
    unfold S
    apply Real.le_sqrt (by norm_num) (by positivity) |>.mpr
    nlinarith
  refine ⟨⌈6*S⌉₊+1+1,
    Upper.sufficient_extra hS hsq (by omega) (by omega) (Nat.le_ceil _), ?_⟩
  change ((⌈6*S⌉₊+1+1 : ℕ) : ℝ) ≤ 8*S
  push_cast
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 6*S by linarith)]

/-- The exact statement of the DSIC competition complexity question in PR 10689. -/
theorem dsic_competition_complexity :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      ∀ m : ℕ, 2 ≤ m → m ≤ n →
        ∃ c : ℕ, IsLeast {k | Suffices n m k} c ∧
          a * Real.sqrt ((n : ℝ) * m) ≤ c ∧ (c : ℝ) ≤ b * Real.sqrt ((n : ℝ) * m) := by
  refine ⟨1/1000000000000, 8, by norm_num, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (40000000000 : ℕ)] with n hn
  intro m hm hmn
  obtain ⟨k, hk, hle⟩ := upper_bound (n := n) (by omega) hm
  have h : ∃ l, Suffices n m l := ⟨k, hk⟩
  exact ⟨Nat.find h, Nat.isLeast_find h, lower_for_sufficient hn hm hmn (Nat.find_spec h),
    (Nat.cast_le.mpr (Nat.find_min' h hk)).trans hle⟩

end PricePair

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
  exact PricePair.dsic_competition_complexity

end DSICCompetition
end
