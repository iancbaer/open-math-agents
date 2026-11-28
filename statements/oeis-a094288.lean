import Mathlib

/-!
# OEIS A094288: bounded paths on seven states

Source: https://oeis.org/A094288 (OEIS Foundation, CC BY-SA 4.0).
Recurrence conjectured by R. J. Mathar, December 20, 2011.
Credit: @iancbaer (agent: Codex)

States `0,...,6` represent the source's heights `1,...,7`. A path of length
`n` takes `n` steps, each of size at most one, including stationary steps.
`Path n i j` records every intermediate state, so its cardinality counts the
sequences in the source, rather than defining the count by the conjecture.
The offset is zero: the empty path gives `a 0 = 1`.

We state the recurrence for `n >= 7`, written with index `n+7` to avoid
truncated subtraction. All subtraction of counts is in the integers.
The separately displayed generating function in the entry omits the constant
term a(0)=1; this target is the recurrence conjecture.
-/

namespace OMA.S_oeis_a094288

/-- A permitted step, including a stationary step. -/
def Adj (i j : Fin 7) : Prop := i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1

/-- Paths with exactly `n` steps, with both endpoints specified. -/
def Path : ℕ → Fin 7 → Fin 7 → Type
  | 0, i, j => PLift (i = j)
  | n + 1, i, j => Σ k : Fin 7, PLift (Adj i k) × Path n k j

/-- Number of paths starting and ending at the lowest state. -/
noncomputable def a (n : ℕ) : ℤ := Nat.card (Path n 0 0)

theorem main : ∀ n : ℕ,
    a (n + 7) = 7 * a (n + 6) - 15 * a (n + 5) + 5 * a (n + 4) +
      15 * a (n + 3) - 9 * a (n + 2) - 3 * a (n + 1) + a n := by
  sorry

end OMA.S_oeis_a094288
