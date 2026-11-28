import OMAStatements.S_oeis_a211719

open OMA.S_oeis_a211719

namespace A211719
noncomputable section

def sign (k : ℕ) : ℤ := (-1)^k

lemma sign_sq (k : ℕ) : sign k * sign k = 1 := by
  simp [sign, ← mul_pow]

lemma sign_cases (k : ℕ) : sign k = 1 ∨ sign k = -1 := by
  have h := sign_sq k
  have : (sign k-1)*(sign k+1)=0 := by nlinarith
  rcases mul_eq_zero.mp this with h | h <;> omega

lemma sign_succ (k : ℕ) : sign (k+1) = -sign k := by
  simp [sign,pow_succ]

def twist {n : ℕ} (M : Mat n) (i j : Fin (n+1)) : ℤ :=
  sign i.val * sign j.val * (M i j : ℤ)

lemma twist_diag {n : ℕ} (M : Mat n) (i : Fin (n+1)) : twist M i i = M i i := by
  simp [twist,sign_sq]

lemma twist_symm {n : ℕ} (M : Good n) (i j : Fin (n+1)) :
    twist M.val i j = twist M.val j i := by
  dsimp [twist]
  rw [M.property.1 i j]
  ring

lemma twist_block {n : ℕ} (M : Good n) (i j : Fin n) :
    twist M.val i.castSucc j.castSucc + twist M.val i.succ j.succ =
    twist M.val i.succ j.castSucc + twist M.val i.castSucc j.succ := by
  have h := M.property.2 i j
  dsimp [twist]
  simp only [sign_succ]
  linear_combination (sign i.val * sign j.val) * h

lemma twist_rectangle {n : ℕ} (M : Good n) (i j : Fin (n+1)) :
    twist M.val i j = twist M.val i 0 + twist M.val 0 j - twist M.val 0 0 := by
  induction i using Fin.induction generalizing j with
  | zero => ring
  | succ i ih =>
    induction j using Fin.induction with
    | zero => ring
    | succ j jh =>
      have h := twist_block M i j
      have h1 := ih j.castSucc
      have h2 := ih j.succ
      linarith

lemma structure_formula {n : ℕ} (M : Good n) (i j : Fin (n+1)) :
    2 * twist M.val i j = (M.val i i : ℤ) + M.val j j := by
  have hij := twist_rectangle M i j
  have hii := twist_rectangle M i i
  have hjj := twist_rectangle M j j
  rw [twist_diag] at hii hjj
  have hi := twist_symm M i 0
  have hj := twist_symm M j 0
  linarith

lemma same_parity {n : ℕ} (M : Good n) (i j : Fin (n+1)) :
    (M.val i i : ℤ) % 2 = (M.val j j : ℤ) % 2 := by
  have h := structure_formula M i j
  omega

lemma matrix_ext {n : ℕ} (M N : Good n)
    (h : ∀ i, (M.val i i : ℤ) = N.val i i) : M = N := by
  apply Subtype.ext
  funext i j
  apply Subtype.ext
  have hm := structure_formula M i j
  have hn := structure_formula N i j
  rw [h i,h j] at hm
  have ht : twist M.val i j = twist N.val i j := by omega
  dsimp [twist] at ht
  have hs : sign i.val * sign j.val ≠ 0 := by
    have hi := sign_sq i.val
    have hj := sign_sq j.val
    intro he
    rcases mul_eq_zero.mp he with he | he <;> simp_all
  exact (mul_left_cancel₀ hs) ht

def make {n : ℕ} (r : ℕ) (hr : r ≤ 1)
    (v : Fin (n+1) → Fin (11+r)) : Mat n := fun i j =>
  ⟨sign i.val * sign j.val * ((v i : ℤ)+(v j : ℤ)-(10+(r:ℤ))), by
    simp only [Finset.mem_Icc]
    have hi := (v i).isLt
    have hj := (v j).isLt
    rcases sign_cases i.val with hs | hs <;>
      rcases sign_cases j.val with ht | ht <;> rw [hs,ht] <;> simp <;> omega⟩

lemma make_diag {n : ℕ} (r : ℕ) (hr : r ≤ 1) (v : Fin (n+1) → Fin (11+r))
    (i : Fin (n+1)) : (make r hr v i i : ℤ) = 2*(v i : ℤ)-(10+(r:ℤ)) := by
  simp only [make,sign_sq,one_mul]
  ring

lemma make_valid {n : ℕ} (r : ℕ) (hr : r ≤ 1)
    (v : Fin (n+1) → Fin (11+r)) : Valid (make r hr v) := by
  constructor
  · intro i j
    dsimp [make]
    ring
  · intro i j
    dsimp [make]
    simp only [sign_succ]
    ring

def build {n : ℕ} (r : ℕ) (hr : r ≤ 1)
    (v : Fin (n+1) → Fin (11+r)) : Good n := ⟨make r hr v,make_valid r hr v⟩

lemma build_injective {n : ℕ} (r : ℕ) (hr : r ≤ 1) :
    Function.Injective (build (n:=n) r hr) := by
  intro v w heq
  funext i
  apply Fin.ext
  have h := congrArg (fun M : Good n => (M.val i i : ℤ)) heq
  change (make r hr v i i : ℤ) = make r hr w i i at h
  rw [make_diag,make_diag] at h
  omega

lemma build_disjoint {n : ℕ} (v : Fin (n+1) → Fin 11) (w : Fin (n+1) → Fin 12) :
    build 0 (by omega) v ≠ build 1 (by omega) w := by
  intro heq
  have h := congrArg (fun M : Good n => (M.val 0 0 : ℤ)) heq
  change (make 0 (by omega) v 0 0 : ℤ) = make 1 (by omega) w 0 0 at h
  rw [make_diag,make_diag] at h
  norm_num at h
  omega

lemma build_surjective {n : ℕ} (M : Good n) (r : ℕ) (hr : r ≤ 1)
    (hp : ∀ i, (M.val i i : ℤ) % 2 = r) :
    ∃ v : Fin (n+1) → Fin (11+r), build r hr v = M := by
  have bounds (i : Fin (n+1)) :
      0 ≤ ((M.val i i : ℤ)+(10+(r:ℤ)))/2 ∧
      ((M.val i i : ℤ)+(10+(r:ℤ)))/2 < 11+r := by
    have hb := (M.val i i).property
    simp only [Finset.mem_Icc] at hb
    have hmod := hp i
    omega
  let v : Fin (n+1) → Fin (11+r) := fun i =>
    ⟨(((M.val i i : ℤ)+(10+(r:ℤ)))/2).toNat, by
      have := bounds i
      omega⟩
  refine ⟨v, matrix_ext _ _ ?_⟩
  intro i
  change (make r hr v i i : ℤ) = M.val i i
  rw [make_diag]
  dsimp [v]
  have hb := bounds i
  have hmod := hp i
  omega

def fromVectors (n : ℕ) :
    ((Fin (n+1) → Fin 11) ⊕ (Fin (n+1) → Fin 12)) → Good n
  | Sum.inl v => build 0 (by omega) v
  | Sum.inr v => build 1 (by omega) v

lemma fromVectors_bijective (n : ℕ) : Function.Bijective (fromVectors n) := by
  constructor
  · intro a b h
    cases a with
    | inl v =>
      cases b with
      | inl w => exact congrArg Sum.inl (build_injective 0 (by omega) h)
      | inr w => exact False.elim (build_disjoint v w h)
    | inr v =>
      cases b with
      | inl w => exact False.elim (build_disjoint w v h.symm)
      | inr w => exact congrArg Sum.inr (build_injective 1 (by omega) h)
  · intro M
    have hp (i : Fin (n+1)) := same_parity M i 0
    have hm : (M.val 0 0 : ℤ)%2=0 ∨ (M.val 0 0 : ℤ)%2=1 := by omega
    rcases hm with hm | hm
    · obtain ⟨v,hv⟩ := build_surjective M 0 (by omega) (by intro i; simpa [hm] using hp i)
      exact ⟨Sum.inl v,hv⟩
    · obtain ⟨v,hv⟩ := build_surjective M 1 (by omega) (by intro i; simpa [hm] using hp i)
      exact ⟨Sum.inr v,hv⟩

theorem count (n : ℕ) : Fintype.card (Good n) = 11^(n+1)+12^(n+1) := by
  have h := Fintype.card_congr (Equiv.ofBijective (fromVectors n) (fromVectors_bijective n))
  simpa using h.symm

end
end A211719
theorem OMA.solution : type_of% @OMA.S_oeis_a211719.main := by
  intro n hn
  simpa [Nat.add_comm] using A211719.count n
