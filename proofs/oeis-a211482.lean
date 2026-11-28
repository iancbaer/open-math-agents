import OMAStatements.S_oeis_a211482

open OMA.S_oeis_a211482

namespace A211482


lemma sorted_positive (w x y : ℤ) (hw : 2 ≤ w) (hwx : w ≤ x) (hxy : x ≤ y)
    (h : Sol w x y) :
    (w = 2 ∧ x = 3 ∧ y = 6) ∨ (w = 2 ∧ x = 4 ∧ y = 4) ∨
    (w = 3 ∧ x = 3 ∧ y = 3) := by
  unfold Sol at h
  have hx : 2 ≤ x := by omega
  have hy : 2 ≤ y := by omega
  have hw3 : w ≤ 3 := by
    by_contra hn
    have hw4 : 4 ≤ w := by omega
    have a : w*x ≤ x*y := by nlinarith [mul_nonneg (show 0 ≤ y-w by omega) (show 0 ≤ x by omega)]
    have b : w*y ≤ x*y := mul_le_mul_of_nonneg_right hwx (by omega)
    have c : 4*(x*y) ≤ w*(x*y) := mul_le_mul_of_nonneg_right hw4 (by positivity)
    have pos : 0 < x*y := by positivity
    nlinarith
  interval_cases w
  · have eq : (x-2)*(y-2)=4 := by nlinarith
    have hx3 : 3 ≤ x := by
      by_contra hn
      have : x=2 := by omega
      subst x
      norm_num at eq
    have hx4 : x ≤ 4 := by
      by_contra hn
      have : 5 ≤ x := by omega
      have : 9 ≤ (x-2)*(y-2) := by nlinarith
      omega
    interval_cases x <;> omega
  · have hx3 : 3 ≤ x := by omega
    have hx_eq : x=3 := by
      by_contra hn
      have hx4 : 4 ≤ x := by omega
      have hy4 : 4 ≤ y := by omega
      have : 0 ≤ (x-4)*(y-4) := mul_nonneg (by omega) (by omega)
      nlinarith
    subst x
    right; right
    constructor
    · rfl
    constructor
    · rfl
    nlinarith

lemma positive_of_no_special (w x y : ℤ)
    (hw0 : w ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hw1 : w ≠ 1) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (h : Sol w x y) : 2 ≤ w ∧ 2 ≤ x ∧ 2 ≤ y := by
  unfold Sol at h
  have neg_impossible (a b c : ℤ) (ha : a ≤ -1) (hb : 2 ≤ b) (hc : 2 ≤ c)
      (heq : a*b+a*c+b*c=a*b*c) : False := by
    have bc : b+c ≤ b*c := by nlinarith [mul_nonneg (show 0 ≤ b-2 by omega) (show 0 ≤ c-2 by omega)]
    have mul : a*(b*c) ≤ a*(b+c) := mul_le_mul_of_nonpos_left bc (by omega)
    have : 0 < b*c := by positivity
    nlinarith
  have two_neg (a b c : ℤ) (ha : a ≤ -1) (hb : b ≤ -1) (hc : 2 ≤ c)
      (heq : a*b+a*c+b*c=a*b*c) : False := by
    have ab : 0 < a*b := mul_pos_of_neg_of_neg (by omega) (by omega)
    have ac : a*c < 0 := mul_neg_of_neg_of_pos (by omega) (by omega)
    have bc : b*c < 0 := mul_neg_of_neg_of_pos (by omega) (by omega)
    have : a*b ≤ a*b*c := le_mul_of_one_le_right (by omega) (by omega)
    nlinarith
  have all_neg (a b c : ℤ) (ha : a ≤ -1) (hb : b ≤ -1) (hc : c ≤ -1)
      (heq : a*b+a*c+b*c=a*b*c) : False := by
    have ab : 0 < a*b := mul_pos_of_neg_of_neg (by omega) (by omega)
    have ac : 0 < a*c := mul_pos_of_neg_of_neg (by omega) (by omega)
    have bc : 0 < b*c := mul_pos_of_neg_of_neg (by omega) (by omega)
    have : a*b*c < 0 := mul_neg_of_pos_of_neg ab (by omega)
    omega
  rcases (show w ≤ -1 ∨ 2 ≤ w by omega) with hw | hw <;>
  rcases (show x ≤ -1 ∨ 2 ≤ x by omega) with hx | hx <;>
  rcases (show y ≤ -1 ∨ 2 ≤ y by omega) with hy | hy
  · exact False.elim (all_neg w x y hw hx hy h)
  · exact False.elim (two_neg w x y hw hx hy h)
  · exact False.elim (two_neg w y x hw hy hx (by nlinarith [h]))
  · exact False.elim (neg_impossible w x y hw hx hy h)
  · exact False.elim (two_neg x y w hx hy hw (by nlinarith [h]))
  · exact False.elim (neg_impossible x w y hx hw hy (by nlinarith [h]))
  · exact False.elim (neg_impossible y w x hy hw hx (by nlinarith [h]))
  · exact ⟨hw,hx,hy⟩


def exceptional : Finset Triple :=
  {(0,0,0), (1,1,-1), (1,-1,1), (-1,1,1),
   (2,3,6), (2,6,3), (3,2,6), (3,6,2), (6,2,3), (6,3,2),
   (2,4,4), (4,2,4), (4,4,2), (3,3,3)}

lemma classification (w x y : ℤ) (h : Sol w x y) :
    (x = 0 ∧ y = 0) ∨ (w = 0 ∧ y = 0) ∨ (w = 0 ∧ x = 0) ∨
    (w = 1 ∧ y = -x) ∨ (x = 1 ∧ y = -w) ∨ (y = 1 ∧ x = -w) ∨
    (w,x,y) ∈ exceptional := by
  by_cases hw0 : w = 0
  · subst w
    simp only [Sol, zero_mul, zero_add] at h
    rcases mul_eq_zero.mp h with hx | hy
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩))
    · exact Or.inr (Or.inl ⟨rfl, hy⟩)
  by_cases hx0 : x = 0
  · subst x
    have hy : y=0 := by
      unfold Sol at h
      have : w*y=0 := by nlinarith
      exact (mul_eq_zero.mp this).resolve_left hw0
    exact Or.inl ⟨rfl,hy⟩
  by_cases hy0 : y = 0
  · subst y
    have : w*x=0 := by unfold Sol at h; nlinarith
    exact False.elim ((mul_eq_zero.mp this).elim hw0 hx0)
  by_cases hw1 : w = 1
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hw1, by unfold Sol at h; subst w; nlinarith⟩)))
  by_cases hx1 : x = 1
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx1, by unfold Sol at h; subst x; nlinarith⟩))))
  by_cases hy1 : y = 1
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hy1, by unfold Sol at h; subst y; nlinarith⟩)))))
  right; right; right; right; right; right
  obtain ⟨hw,hx,hy⟩ := positive_of_no_special w x y hw0 hx0 hy0 hw1 hx1 hy1 h
  have h1 : Sol x w y := by unfold Sol at *; nlinarith [h]
  have h2 : Sol y w x := by unfold Sol at *; nlinarith [h]
  have h3 : Sol w y x := by unfold Sol at *; nlinarith [h]
  have h4 : Sol x y w := by unfold Sol at *; nlinarith [h]
  have h5 : Sol y x w := by unfold Sol at *; nlinarith [h]
  rcases le_total w x with hwx | hxw <;> rcases le_total x y with hxy | hyx <;>
    rcases le_total w y with hwy | hyw
  all_goals first
    | (have hh := sorted_positive w x y hw (by omega) (by omega) h
       rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide)
    | (have hh := sorted_positive w y x hw (by omega) (by omega) h3
       rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide)
    | (have hh := sorted_positive y w x hy (by omega) (by omega) h2
       rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide)
    | (have hh := sorted_positive x w y hx (by omega) (by omega) h1
       rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide)
    | (have hh := sorted_positive x y w hx (by omega) (by omega) h4
       rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide)
    | (have hh := sorted_positive y x w hy (by omega) (by omega) h5
       rcases hh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide)


noncomputable section
open Finset

def params (n : ℕ) : Finset ℤ := (Icc (-(n:ℤ)) (n:ℤ)).erase 0

def paramsOne (n : ℕ) : Finset ℤ := ((params n).erase 1).erase (-1)

@[simp] lemma mem_params (n : ℕ) (k : ℤ) :
    k ∈ params n ↔ k ≠ 0 ∧ -(n:ℤ) ≤ k ∧ k ≤ n := by
  simp [params]

@[simp] lemma mem_paramsOne (n : ℕ) (k : ℤ) :
    k ∈ paramsOne n ↔ k ≠ -1 ∧ k ≠ 1 ∧ k ≠ 0 ∧ -(n:ℤ) ≤ k ∧ k ≤ n := by
  simp [paramsOne]

lemma card_params (n : ℕ) : (params n).card = 2*n := by
  rw [params, card_erase_of_mem (by simp)]
  simp only [Int.card_Icc]
  omega

lemma card_paramsOne (n : ℕ) (hn : 1 ≤ n) : (paramsOne n).card = 2*n-2 := by
  unfold paramsOne
  rw [card_erase_of_mem (by simp; omega), card_erase_of_mem (by simp; omega), card_params]
  omega

def axis (i : Fin 3) (k : ℤ) : Triple :=
  if i = 0 then (k,0,0) else if i = 1 then (0,k,0) else (0,0,k)

def one (i : Fin 3) (k : ℤ) : Triple :=
  if i = 0 then (1,k,-k) else if i = 1 then (k,1,-k) else (k,-k,1)

def axes (n : ℕ) : Finset Triple :=
  (univ ×ˢ params n).image (fun q : Fin 3 × ℤ => axis q.1 q.2)

def ones (n : ℕ) : Finset Triple :=
  (univ ×ˢ paramsOne n).image (fun q : Fin 3 × ℤ => one q.1 q.2)

lemma card_axes (n : ℕ) : (axes n).card = 3*(2*n) := by
  rw [axes, card_image_iff.mpr, card_product, card_params]
  · simp
  · intro ⟨i,k⟩ hk ⟨j,l⟩ hl heq
    simp only [Finset.mem_coe, mem_product, mem_univ, true_and, mem_params] at hk hl
    fin_cases i <;> fin_cases j <;> simp_all [axis, Prod.mk.injEq]

lemma card_ones (n : ℕ) (hn : 1 ≤ n) : (ones n).card = 3*(2*n-2) := by
  rw [ones, card_image_iff.mpr, card_product, card_paramsOne n hn]
  · simp
  · intro ⟨i,k⟩ hk ⟨j,l⟩ hl heq
    simp only [Finset.mem_coe, mem_product, mem_univ, true_and, mem_paramsOne] at hk hl
    fin_cases i <;> fin_cases j <;> simp_all [one, Prod.mk.injEq]

lemma mem_axes (n : ℕ) (w x y : ℤ) : (w,x,y) ∈ axes n ↔
    (w ∈ params n ∧ x=0 ∧ y=0) ∨
    (x ∈ params n ∧ w=0 ∧ y=0) ∨
    (y ∈ params n ∧ w=0 ∧ x=0) := by
  constructor
  · intro h
    obtain ⟨⟨i,k⟩,hk,heq⟩ := mem_image.mp h
    simp only [mem_product, mem_univ, true_and] at hk
    fin_cases i <;> simp [axis, Prod.mk.injEq] at heq <;> aesop
  · rintro (⟨hw,rfl,rfl⟩ | ⟨hx,rfl,rfl⟩ | ⟨hy,rfl,rfl⟩)
    · exact mem_image.mpr ⟨(0,w), by simp [hw], rfl⟩
    · exact mem_image.mpr ⟨(1,x), by simp [hx], rfl⟩
    · exact mem_image.mpr ⟨(2,y), by simp [hy], rfl⟩

lemma mem_ones (n : ℕ) (w x y : ℤ) : (w,x,y) ∈ ones n ↔
    (x ∈ paramsOne n ∧ w=1 ∧ y= -x) ∨
    (w ∈ paramsOne n ∧ x=1 ∧ y= -w) ∨
    (w ∈ paramsOne n ∧ y=1 ∧ x= -w) := by
  constructor
  · intro h
    obtain ⟨⟨i,k⟩,hk,heq⟩ := mem_image.mp h
    simp only [mem_product, mem_univ, true_and] at hk
    fin_cases i <;> simp [one, Prod.mk.injEq] at heq <;> aesop
  · rintro (⟨hx,rfl,rfl⟩ | ⟨hw,rfl,rfl⟩ | ⟨hw,rfl,rfl⟩)
    · exact mem_image.mpr ⟨(0,x), by simp [hx], rfl⟩
    · exact mem_image.mpr ⟨(1,w), by simp [hw], rfl⟩
    · exact mem_image.mpr ⟨(2,w), by simp [hw], rfl⟩

lemma disjoint_axes_ones (n : ℕ) : Disjoint (axes n) (ones n) := by
  apply disjoint_left.mpr
  rintro ⟨w,x,y⟩ ha ho
  rw [mem_axes] at ha
  rw [mem_ones] at ho
  simp only [mem_params,mem_paramsOne] at ha ho
  rcases ha with ha | ha | ha <;> rcases ho with ho | ho | ho <;> omega

lemma disjoint_axes_exceptional (n : ℕ) : Disjoint (axes n) exceptional := by
  apply disjoint_left.mpr
  rintro ⟨w,x,y⟩ ha he
  rw [mem_axes] at ha
  simp only [mem_params] at ha
  simp only [exceptional, mem_insert, mem_singleton, Prod.mk.injEq] at he
  rcases he with he | he | he | he | he | he | he | he | he | he | he | he | he | he <;>
    rcases ha with ha | ha | ha <;> omega

lemma disjoint_ones_exceptional (n : ℕ) : Disjoint (ones n) exceptional := by
  apply disjoint_left.mpr
  rintro ⟨w,x,y⟩ ha he
  rw [mem_ones] at ha
  simp only [mem_paramsOne] at ha
  simp only [exceptional, mem_insert, mem_singleton, Prod.mk.injEq] at he
  rcases he with he | he | he | he | he | he | he | he | he | he | he | he | he | he <;>
    rcases ha with ha | ha | ha <;> omega


lemma mem_solutions (n : ℕ) (w x y : ℤ) : (w,x,y) ∈ solutions n ↔
    (-(n:ℤ) ≤ w ∧ w ≤ n) ∧ (-(n:ℤ) ≤ x ∧ x ≤ n) ∧
    (-(n:ℤ) ≤ y ∧ y ≤ n) ∧ Sol w x y := by
  simp [solutions, and_assoc]

lemma decomposition (n : ℕ) (hn : 6 ≤ n) :
    solutions n = (axes n ∪ ones n) ∪ exceptional := by
  ext ⟨w,x,y⟩
  simp only [mem_solutions, mem_union, mem_axes, mem_ones]
  constructor
  · rintro ⟨hw,hx,hy,hs⟩
    rcases classification w x y hs with hh | hh | hh | hh | hh | hh | hh
    · by_cases h0 : w=0
      · right; simp [exceptional, h0, hh.1, hh.2]
      · left; left; left; exact ⟨(mem_params _ _).mpr ⟨h0,hw⟩,hh⟩
    · by_cases h0 : x=0
      · right; simp [exceptional, h0, hh.1, hh.2]
      · left; left; right; left; exact ⟨(mem_params _ _).mpr ⟨h0,hx⟩,hh⟩
    · by_cases h0 : y=0
      · right; simp [exceptional, h0, hh.1, hh.2]
      · left; left; right; right; exact ⟨(mem_params _ _).mpr ⟨h0,hy⟩,hh⟩
    · rcases hh with ⟨rfl,rfl⟩
      by_cases h0 : x=0
      · left; left; left; simp [h0]; omega
      by_cases h1 : x=1
      · right; simp [exceptional,h1]
      by_cases hm : x= -1
      · right; simp [exceptional,hm]
      left; right; left
      exact ⟨(mem_paramsOne _ _).mpr ⟨hm,h1,h0,hx⟩,rfl,rfl⟩
    · rcases hh with ⟨rfl,rfl⟩
      by_cases h0 : w=0
      · left; left; right; left; simp [h0]; omega
      by_cases h1 : w=1
      · right; simp [exceptional,h1]
      by_cases hm : w= -1
      · right; simp [exceptional,hm]
      left; right; right; left
      exact ⟨(mem_paramsOne _ _).mpr ⟨hm,h1,h0,hw⟩,rfl,rfl⟩
    · rcases hh with ⟨rfl,rfl⟩
      by_cases h0 : w=0
      · left; left; right; right; simp [h0]; omega
      by_cases h1 : w=1
      · right; simp [exceptional,h1]
      by_cases hm : w= -1
      · right; simp [exceptional,hm]
      left; right; right; right
      exact ⟨(mem_paramsOne _ _).mpr ⟨hm,h1,h0,hw⟩,rfl,rfl⟩
    · exact Or.inr hh
  · rintro ((ha | ho) | he)
    · rcases ha with ⟨hk,rfl,rfl⟩ | ⟨hk,rfl,rfl⟩ | ⟨hk,rfl,rfl⟩ <;>
        simp only [mem_params] at hk <;> simp [Sol] <;> omega
    · rcases ho with ⟨hk,rfl,rfl⟩ | ⟨hk,rfl,rfl⟩ | ⟨hk,rfl,rfl⟩ <;>
        simp only [mem_paramsOne] at hk <;> dsimp [Sol] <;>
        constructor <;> try omega
      all_goals constructor <;> try omega
      all_goals constructor <;> try omega
      all_goals ring
    · simp only [exceptional, mem_insert, mem_singleton, Prod.mk.injEq] at he
      rcases he with he | he | he | he | he | he | he | he | he | he | he | he | he | he
      all_goals rcases he with ⟨rfl,rfl,rfl⟩
      all_goals norm_num [Sol] <;> omega

 theorem count (n : ℕ) (hn : 5 < n) : (solutions n).card = 12*n+8 := by
  rw [decomposition n (by omega)]
  rw [card_union_of_disjoint (disjoint_union_left.mpr
    ⟨disjoint_axes_exceptional n,disjoint_ones_exceptional n⟩)]
  rw [card_union_of_disjoint (disjoint_axes_ones n)]
  rw [card_axes,card_ones n (by omega)]
  have he : exceptional.card = 14 := by decide
  rw [he]
  omega

end

end A211482
theorem OMA.solution : type_of% @OMA.S_oeis_a211482.main := by
  intro n hn
  exact A211482.count n hn
