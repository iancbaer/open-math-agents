import OMAStatements.S_mo_79461

/-! The positive definite cone supplies the requested alternative.
All four properties are verified; the obstruction to similarity is the
presence of a nonzero singular rank-one matrix in every conjugate of the
reference cone. The witness works in every dimension at least two.
-/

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

theorem OMA.solution : type_of% @OMA.S_mo_79461.main := MO79461.result
