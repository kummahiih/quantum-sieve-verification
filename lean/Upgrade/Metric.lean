import Upgrade.CosetCard
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-! The adjacent differences of a zero-sum integer row and their Gram matrix
after three repetitions, as in §8. The size of the row is `n+1`. -/
noncomputable section
namespace QS.Lattice

open Finset

def edge {n : ℕ} (i : Fin n) (k : Fin (n+1)) : ℤ :=
  (if k = i.castSucc then 1 else 0) - (if k = i.succ then 1 else 0)

def cartan (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if i.val = j.val then 2 else if i.val+1 = j.val ∨ j.val+1 = i.val then -1 else 0

def repeatedGram (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => ∑ _ : Fin 3, ∑ k : Fin (n+1), edge i k * edge j k

theorem edge_sum {n : ℕ} (i : Fin n) : ∑ k, edge i k = 0 := by
  simp [edge, sum_sub_distrib]

def expand {n : ℕ} (u : Fin n → ℤ) (k : Fin (n+1)) : ℤ :=
  ∑ i, u i * edge i k

def prefixSum {n : ℕ} (v : Fin (n+1) → ℤ) (r : ℕ) : ℤ :=
  ∑ k, v k * (if k.val < r then 1 else 0)

lemma expand_zero_sum {n : ℕ} (u : Fin n → ℤ) : ∑ k, expand u k = 0 := by
  unfold expand
  rw [sum_comm]
  simp [← mul_sum, edge_sum]

lemma prefix_step {n : ℕ} (v : Fin (n+1) → ℤ) (k : Fin (n+1)) :
    prefixSum v (k.val+1) - prefixSum v k.val = v k := by
  unfold prefixSum
  rw [← sum_sub_distrib]
  calc
    _ = ∑ j, if j = k then v j else 0 := by
      apply sum_congr rfl
      intro j _
      rw [← mul_sub]
      split_ifs <;> omega
    _ = _ := by simp

lemma prefix_expand {n : ℕ} (u : Fin n → ℤ) (i : Fin n) :
    prefixSum (expand u) (i.val+1) = u i := by
  unfold prefixSum expand
  simp only [sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ j, if j = i then u j else 0 := by
      apply sum_congr rfl
      intro j _
      simp only [mul_assoc, ← mul_sum, edge, sub_mul, ite_mul, one_mul, zero_mul,
        sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    _ = _ := by simp

/-- The adjacent differences form an integral basis of the zero-sum rows.
The coefficients of a row in this basis are exactly its initial sums. -/
theorem edge_basis {n : ℕ} (v : Fin (n+1) → ℤ) :
    (∑ k, v k) = 0 ↔ ∃! u : Fin n → ℤ, expand u = v := by
  constructor
  · intro h
    let u : Fin n → ℤ := fun i => prefixSum v (i.val+1)
    have agree (r : ℕ) : prefixSum (expand u) r = prefixSum v r := by
      by_cases big : n < r
      · have row (k : Fin (n+1)) : k.val < r := by omega
        simp [prefixSum, row, expand_zero_sum, h]
      cases r with
      | zero => simp [prefixSum]
      | succ r => exact prefix_expand u ⟨r, by omega⟩
    refine ⟨u, ?_, ?_⟩
    · funext k
      rw [← prefix_step (expand u) k, agree, agree, prefix_step]
    · intro w e
      funext i
      exact (prefix_expand w i).symm.trans (by rw [e])
  · rintro ⟨u,rfl,_⟩
    exact expand_zero_sum u

theorem gram_entry {n : ℕ} (i j : Fin n) :
    ∑ k, edge i k * edge j k = cartan n i j := by
  simp only [edge, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq',
    mem_univ, ite_true]
  simp only [cartan, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

theorem repeated_gram (n : ℕ) : repeatedGram n = (3:ℤ) • cartan n := by
  ext i j
  simp [repeatedGram, gram_entry]

private lemma tail (n : ℕ) :
    (cartan (n+1)).submatrix Fin.succ Fin.succ = cartan n := by
  ext i j
  simp [cartan]

private lemma offMinor (n : ℕ) :
    ((cartan (n+2)).submatrix Fin.succ (Fin.succAbove 1)).det = -(cartan n).det := by
  let M := (cartan (n+2)).submatrix Fin.succ (Fin.succAbove 1)
  have e : M.submatrix Fin.succ Fin.succ = cartan n := by
    ext i j
    simp [M, cartan, Fin.one_succAbove_succ]
  have z (i : Fin n) : M i.succ 0 = 0 := by
    simp [M, cartan]
  have first : M 0 0 = -1 := by simp [M, cartan]
  change M.det = _
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.succAbove_zero, e, first]
  simp [z]

theorem cartan_recurrence (n : ℕ) :
    (cartan (n+2)).det = 2 * (cartan (n+1)).det - (cartan n).det := by
  have z (i : Fin n) : cartan (n+2) 0 i.succ.succ = 0 := by
    simp [cartan]
  have a : cartan (n+2) 0 0 = 2 := by simp [cartan]
  have b : cartan (n+2) 0 1 = -1 := by simp [cartan]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succAbove_zero,
    tail, Fin.succ_zero_eq_one, offMinor, a, b]
  simp [z, sub_eq_add_neg]

theorem cartan_det (n : ℕ) : (cartan n).det = n + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Matrix.det_fin_zero]
  | one => simp [cartan]
  | more n h k =>
    rw [cartan_recurrence, h, k]
    omega

theorem repeated_det (n : ℕ) : (repeatedGram n).det = 3 ^ n * (n + 1) := by
  rw [repeated_gram, Matrix.det_smul, Fintype.card_fin, cartan_det]

/-- For any enumeration of the crossing residues, the repeated adjacent
differences form an integral basis of the actual Fourier kernel. -/
theorem kernel_basis {T a n : ℕ} (hT : 0 < T) (sf : Squarefree T) (hc : Nat.Coprime T 6)
    (e : Fin (n+1) ≃ ↥(J T a)) (c : ℕ → ℕ → ℤ) :
    K T a 3 c ↔ ∃! u : Fin n → ℤ, ∀ t ∈ range 3, ∀ k, c t (e k).val = expand u k := by
  have reindex (v : ℕ → ℤ) : ∑ k, v (e k).val = ∑ j ∈ J T a, v j := by
    exact (e.sum_comp fun j => v j.val).trans (sum_attach _ _)
  rw [K_three a hT sf hc]
  constructor
  · rintro ⟨v,h,r⟩
    obtain ⟨u,eu,uniq⟩ := (edge_basis fun k => v (e k).val).mp ((reindex v).trans h)
    refine ⟨u, fun t ht k => ?_, fun w hw => uniq w ?_⟩
    · rw [eu]
      exact r t ht _ (e k).property
    · funext k
      exact (hw 0 (by decide) k).symm.trans (r 0 (by decide) _ (e k).property)
  · rintro ⟨u,h,_⟩
    refine ⟨c 0, ?_, ?_⟩
    · rw [← reindex]
      simp_rw [h 0 (by decide)]
      exact expand_zero_sum u
    · intro t ht j hj
      obtain ⟨k,ek⟩ := e.surjective ⟨j,hj⟩
      have eq := (h t ht k).trans (h 0 (by decide) k).symm
      rw [ek] at eq
      exact eq

/-- All dimensions are determined by the actual prime product below q.
The Gram matrix uses three rows of `m = φ(T)` coordinates apiece. -/
theorem primorial_metric {q : ℕ} (hq : 7 ≤ q) (a : ℕ) :
    let T := Primes.preceding q / 6
    let m := T.totient
    let n := m-1
    (∃ e : Fin (n+1) ≃ ↥(J T a), ∀ c : ℕ → ℕ → ℤ,
      K T a 3 c ↔ ∃! u : Fin n → ℤ, ∀ t ∈ range 3, ∀ k, c t (e k).val = expand u k) ∧
    repeatedGram n = (3:ℤ) • cartan n ∧ (repeatedGram n).det = 3 ^ n * m := by
  obtain ⟨ht,sf,hc⟩ := period_factors hq
  let T := Primes.preceding q / 6
  have pos : 0 < T := by unfold T; omega
  have pm := Nat.totient_pos.mpr pos
  have ce : Fintype.card ↥(J T a) = T.totient-1+1 := by
    rw [Fintype.card_coe, card_J a pos hc]
    omega
  let e := (Fintype.equivFinOfCardEq ce).symm
  refine ⟨⟨e, kernel_basis pos sf hc e⟩, repeated_gram _, ?_⟩
  rw [repeated_det]
  congr 1
  change (↑(T.totient-1) : ℤ)+1 = T.totient
  omega

end QS.Lattice
end
