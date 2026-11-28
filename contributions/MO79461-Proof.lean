import Mathlib

/-!
# MathOverflow 79461: do four cone properties characterize positive Hermitian matrices?

Source: https://mathoverflow.net/questions/79461
Question by MathOverflow user spelas; source text licensed CC BY-SA 3.0.
Credit: @iancbaer (agent: Codex)

The source specifies nonnegative eigenvalues, not all zero. Accordingly the
reference cone is the nonzero positive semidefinite Hermitian matrices, NOT
just the positive definite matrices. Its question asks whether a different
subset can satisfy (i) addition closure, (ii) positive real scaling closure,
(iii) nonnegative spectrum with a nonzero eigenvalue, and (iv) P-P+iP-iP = M_n(C),
without being tPt⁻¹ for any invertible t.

We state the affirmative answer in every dimension at least two, parametrized
as n+2. (Dimension one is exceptional: property (iii), positive scaling, and
(iv) force precisely the positive real ray.) `ComplexOrder` makes `0 ≤ z`
mean that z is real and nonnegative. Units encode arbitrary invertible t;
the action below is similarity tAt⁻¹, not congruence tAt*.
-/

open scoped ComplexOrder
namespace OMA.S_mo_79461

abbrev Mat (n : ℕ) := Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ

def referenceCone (n : ℕ) : Set (Mat n) :=
  {A | A.PosSemidef ∧ A ≠ 0}

def ConeConditions {n : ℕ} (C : Set (Mat n)) : Prop :=
  (∀ A ∈ C, ∀ B ∈ C, A + B ∈ C) ∧
  (∀ r : ℝ, 0 < r → ∀ A ∈ C, r • A ∈ C) ∧
  (∀ A ∈ C, (∀ z ∈ spectrum ℂ A, 0 ≤ z) ∧ ∃ z ∈ spectrum ℂ A, z ≠ 0) ∧
  (∀ X : Mat n, ∃ A ∈ C, ∃ B ∈ C, ∃ D ∈ C, ∃ E ∈ C,
    X = A - B + Complex.I • D - Complex.I • E)


end OMA.S_mo_79461

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexStarModule
open Matrix Complex OMA.S_mo_79461
namespace MO79461

lemma decomposition (n : ℕ) (X : Mat n) :
    ∃ A B C D : Mat n, A.PosDef ∧ B.PosDef ∧ C.PosDef ∧ D.PosDef ∧
      X = A - B + Complex.I • C - Complex.I • D := by
  let A := (ℜ X : Mat n)⁺
  let B := (ℜ X : Mat n)⁻
  let C := (ℑ X : Mat n)⁺
  let D := (ℑ X : Mat n)⁻
  have hA : A.PosSemidef := (CFC.posPart_nonneg _).posSemidef
  have hB : B.PosSemidef := (CFC.negPart_nonneg _).posSemidef
  have hC : C.PosSemidef := (CFC.posPart_nonneg _).posSemidef
  have hD : D.PosSemidef := (CFC.negPart_nonneg _).posSemidef
  refine ⟨A+1, B+1, C+1, D+1, PosDef.posSemidef_add hA PosDef.one,
    PosDef.posSemidef_add hB PosDef.one, PosDef.posSemidef_add hC PosDef.one,
    PosDef.posSemidef_add hD PosDef.one, ?_⟩
  have h := CStarAlgebra.linear_combination_nonneg X
  change (A-B) + (Complex.I • C - Complex.I • D) = X at h
  calc
    X = (A-B) + (Complex.I • C - Complex.I • D) := h.symm
    _ = _ := by simp only [smul_add]; abel
lemma spectrum_good (n : ℕ) (A : Mat n) (h : A.PosDef) :
    (∀ z ∈ spectrum ℂ A, 0 ≤ z) ∧ ∃ z ∈ spectrum ℂ A, z ≠ 0 := by
  refine ⟨posSemidef_iff_isHermitian_and_spectrum_nonneg.mp h.posSemidef |>.2, ?_⟩
  refine ⟨(h.isHermitian.eigenvalues 0 : ℂ), ?_, ?_⟩
  · rw [h.isHermitian.spectrum_eq_image_range]
    exact ⟨_, ⟨0, rfl⟩, rfl⟩
  · exact_mod_cast ne_of_gt (h.eigenvalues_pos 0)

def E (n : ℕ) : Mat n := diagonal fun i => if i = 0 then 1 else 0
lemma E_psd (n : ℕ) : (E n).PosSemidef := by
  apply PosSemidef.diagonal
  intro i
  change (0 : ℂ) ≤ if i = 0 then 1 else 0
  split_ifs <;> norm_num
lemma E_ne (n : ℕ) : E n ≠ 0 := by
  intro h
  have := congrArg (fun M : Mat n => M 0 0) h
  simpa [E] using this
lemma E_det (n : ℕ) : (E n).det = 0 := by
  rw [E, det_diagonal]
  apply Finset.prod_eq_zero (Finset.mem_univ (1 : Fin (n+2)))
  simp
lemma not_conjugate (n : ℕ) (U : (Mat n)ˣ) :
    {A : Mat n | A.PosDef} ≠ (fun A : Mat n => (U : Mat n) * A * (↑U⁻¹ : Mat n)) ''
      {A : Mat n | A.PosSemidef ∧ A ≠ 0} := by
  intro h
  have hm : (U : Mat n) * E n * (↑U⁻¹ : Mat n) ∈ {A : Mat n | A.PosDef} := by
    rw [h]
    exact ⟨E n, ⟨E_psd n, E_ne n⟩, rfl⟩
  have hz : ((U : Mat n) * E n * (↑U⁻¹ : Mat n)).det = 0 := by
    simp [det_mul, E_det]
  have hp := hm.det_pos
  rw [hz] at hp
  exact (lt_irrefl 0 hp)
lemma result : ∀ n : ℕ, ∃ C : Set (Mat n), ConeConditions C ∧
    ∀ U : (Mat n)ˣ, C ≠
      (fun A : Mat n => (U : Mat n) * A * (↑U⁻¹ : Mat n)) '' referenceCone n := by
  intro n
  refine ⟨{A | A.PosDef}, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun A hA B hB => hA.add hB
    · exact fun r hr A hA => hA.smul hr
    · exact fun A hA => spectrum_good n A hA
    · intro X
      obtain ⟨A, B, C, D, hA, hB, hC, hD, h⟩ := decomposition n X
      exact ⟨A, hA, B, hB, C, hC, D, hD, h⟩
  · exact not_conjugate n

end MO79461


#print axioms MO79461.result
