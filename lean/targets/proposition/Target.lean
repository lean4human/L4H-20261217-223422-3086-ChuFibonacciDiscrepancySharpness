import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Order.LiminfLimsup

/-- The Fibonacci values as a set of integers, including zero. -/
def ChuFibonacci (z : ℤ) : Prop :=
  z = 0 ∨ ∃ n : ℕ, 2 ≤ n ∧ z = (Nat.fib n : ℤ)

def ChuSumset (A : Finset ℤ) : Finset ℤ :=
  (A.product A).image fun p => p.1 + p.2

def ChuDifferenceSet (A : Finset ℤ) : Finset ℤ :=
  (A.product A).image fun p => p.1 - p.2

def ChuAdmissible (A : ℕ → Finset ℤ) : Prop :=
  (∀ n, (A n).Nonempty ∧ (ChuDifferenceSet (A n)).card < (ChuSumset (A n)).card) ∧
    Filter.Tendsto (fun n => (A n).card) Filter.atTop Filter.atTop

noncomputable def ChuOutsideFraction (A : Finset ℤ) : ℝ := by
  classical
  exact ((A.filter fun z => ¬ ChuFibonacci z).card : ℝ) / (A.card : ℝ)

noncomputable def ChuBeta : ℝ :=
  ⨅ A : {A : ℕ → Finset ℤ // ChuAdmissible A},
    Filter.liminf (fun n => ChuOutsideFraction (A.val n)) Filter.atTop

/-- The equality clause of Chu's Question 3.3. -/
def wishpool_target_prop : Prop :=
  ∀ α : ℝ, α ∈ Set.Ioo 0 1 → α ^ 2 * (2 - α) = 1 / 2 → ChuBeta = 1 - α
