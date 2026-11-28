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


end OMA.S_oeis_a094288

open OMA.S_oeis_a094288
namespace A094288

noncomputable instance pathFintype (n : ℕ) (i j : Fin 7) : Fintype (Path n i j) := by
  classical
  induction n generalizing i j with
  | zero => exact inferInstanceAs (Fintype (PLift (i = j)))
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Σ k : Fin 7, PLift (Adj i k) × Path n k j))
instance (i j : Fin 7) : Decidable (Adj i j) := inferInstanceAs (Decidable (_ ∧ _))
def M : Matrix (Fin 7) (Fin 7) ℤ := fun i j => if Adj i j then 1 else 0
set_option maxHeartbeats 2000000 in
lemma count (n : ℕ) (i j : Fin 7) : (Nat.card (Path n i j) : ℤ) = (M ^ n) i j := by
  classical
  induction n generalizing i with
  | zero => simp [OMA.S_oeis_a094288.Path, Nat.card_eq_fintype_card, Matrix.one_apply]; split_ifs <;> simp_all
  | succ n ih =>
    simp only [OMA.S_oeis_a094288.Path, Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_prod,
      Nat.cast_sum, Nat.cast_mul, pow_succ', Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [← Nat.card_eq_fintype_card]
    rw [ih]
    congr 1
    by_cases h : Adj i k
    · simp [M, h]
    · simp [M, h]
set_option maxHeartbeats 2000000 in
lemma power1 : M ^ 1 = !![1, 1, 0, 0, 0, 0, 0;
      1, 1, 1, 0, 0, 0, 0;
      0, 1, 1, 1, 0, 0, 0;
      0, 0, 1, 1, 1, 0, 0;
      0, 0, 0, 1, 1, 1, 0;
      0, 0, 0, 0, 1, 1, 1;
      0, 0, 0, 0, 0, 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [M, Adj]
set_option maxHeartbeats 2000000 in
lemma power2 : M ^ 2 = !![2, 2, 1, 0, 0, 0, 0;
      2, 3, 2, 1, 0, 0, 0;
      1, 2, 3, 2, 1, 0, 0;
      0, 1, 2, 3, 2, 1, 0;
      0, 0, 1, 2, 3, 2, 1;
      0, 0, 0, 1, 2, 3, 2;
      0, 0, 0, 0, 1, 2, 2] := by
  rw [pow_succ M 1, power1]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [M, Adj, Matrix.mul_apply, Fin.sum_univ_succ]
set_option maxHeartbeats 2000000 in
lemma power3 : M ^ 3 = !![4, 5, 3, 1, 0, 0, 0;
      5, 7, 6, 3, 1, 0, 0;
      3, 6, 7, 6, 3, 1, 0;
      1, 3, 6, 7, 6, 3, 1;
      0, 1, 3, 6, 7, 6, 3;
      0, 0, 1, 3, 6, 7, 5;
      0, 0, 0, 1, 3, 5, 4] := by
  rw [pow_succ M 2, power2]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [M, Adj, Matrix.mul_apply, Fin.sum_univ_succ]
set_option maxHeartbeats 2000000 in
lemma power4 : M ^ 4 = !![9, 12, 9, 4, 1, 0, 0;
      12, 18, 16, 10, 4, 1, 0;
      9, 16, 19, 16, 10, 4, 1;
      4, 10, 16, 19, 16, 10, 4;
      1, 4, 10, 16, 19, 16, 9;
      0, 1, 4, 10, 16, 18, 12;
      0, 0, 1, 4, 9, 12, 9] := by
  rw [pow_succ M 3, power3]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [M, Adj, Matrix.mul_apply, Fin.sum_univ_succ]
set_option maxHeartbeats 2000000 in
lemma power5 : M ^ 5 = !![21, 30, 25, 14, 5, 1, 0;
      30, 46, 44, 30, 15, 5, 1;
      25, 44, 51, 45, 30, 15, 5;
      14, 30, 45, 51, 45, 30, 14;
      5, 15, 30, 45, 51, 44, 25;
      1, 5, 15, 30, 44, 46, 30;
      0, 1, 5, 14, 25, 30, 21] := by
  rw [pow_succ M 4, power4]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [M, Adj, Matrix.mul_apply, Fin.sum_univ_succ]
set_option maxHeartbeats 2000000 in
lemma power6 : M ^ 6 = !![51, 76, 69, 44, 20, 6, 1;
      76, 120, 120, 89, 50, 21, 6;
      69, 120, 140, 126, 90, 50, 20;
      44, 89, 126, 141, 126, 89, 44;
      20, 50, 90, 126, 140, 120, 69;
      6, 21, 50, 89, 120, 120, 76;
      1, 6, 20, 44, 69, 76, 51] := by
  rw [pow_succ M 5, power5]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [M, Adj, Matrix.mul_apply, Fin.sum_univ_succ]
set_option maxHeartbeats 2000000 in
lemma power7 : M ^ 7 = !![127, 196, 189, 133, 70, 27, 7;
      196, 316, 329, 259, 160, 77, 27;
      189, 329, 386, 356, 266, 160, 70;
      133, 259, 356, 393, 356, 259, 133;
      70, 160, 266, 356, 386, 329, 189;
      27, 77, 160, 259, 329, 316, 196;
      7, 27, 70, 133, 189, 196, 127] := by
  rw [pow_succ M 6, power6]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [M, Adj, Matrix.mul_apply, Fin.sum_univ_succ]
set_option maxHeartbeats 2000000 in
lemma matrix_identity : M ^ 7 = 7 • M ^ 6 - 15 • M ^ 5 + 5 • M ^ 4 +
    15 • M ^ 3 - 9 • M ^ 2 - 3 • M + 1 := by
  rw [power7, power6, power5, power4, power3, power2]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;> norm_num [M, Adj, Matrix.one_apply]
set_option maxHeartbeats 2000000 in
lemma result : ∀ n : ℕ,
    a (n + 7) = 7 * a (n + 6) - 15 * a (n + 5) + 5 * a (n + 4) +
      15 * a (n + 3) - 9 * a (n + 2) - 3 * a (n + 1) + a n := by
  intro n
  simp only [a, count]
  have h := congrArg (fun B : Matrix (Fin 7) (Fin 7) ℤ => (M ^ n * B) 0 0) matrix_identity
  simp only [mul_add, mul_sub, mul_smul_comm, mul_one, ← pow_add, ← pow_succ,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply] at h
  simpa only [nsmul_eq_mul, Nat.cast_ofNat] using h

end A094288


#print axioms A094288.result
