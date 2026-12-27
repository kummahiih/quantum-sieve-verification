import Upgrade.Minima
import Upgrade.Forced

/-! A single exceptional site rules out orthogonality using just
the moments at 1 and 1-w. No assumption on the magnitudes is needed. -/
noncomputable section
namespace QS
open SupportPrice Alternation Weyl SupportFourier

variable {A B L : ℕ} {a : ℤ} {xs : List ℤ}

lemma power_class (hL : 0 < L) (B : ℕ) (D : ℤ) (size : 30*(L : ℤ) = D*(2*B+1))
    (i j : ℤ) :
    (root (30*L) ^ i)^(2*(B : ℤ)+1) = (root (30*L) ^ j)^(2*(B : ℤ)+1) ↔
      i % D = j % D := by
  have eq : root (30*L) = chi L 1 := by simp [chi,root]
  rw [eq, ← zpow_mul, ← zpow_mul, chi_pow hL, chi_pow hL, chi_primitive hL,
    ← sub_mul, size, Int.emod_eq_emod_iff_emod_sub_eq_zero (m := i),
    ← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero,
    Int.mul_dvd_mul_iff_right (by omega : (2*(B : ℤ)+1) ≠ 0)]

lemma irregular_moment (hL : 0 < L) (hB : 0 < B) (D r j : ℤ)
    (size : 30*(L : ℤ) = D*(2*B+1)) (p : Placed maskU maskV A (2*B+1) a (a+↑(30*L : ℕ)) xs)
    (m : ℤ → ℝ) (pos : ∀ i ∈ xs, 0 ≤ m i)
    (hj : j ∈ xs) (mj : 0 < m j) (out : j % D ≠ r % D)
    (others : ∀ i ∈ xs, 0 < m i → i ≠ j → i % D = r % D)
    (zero : ∀ d : ℤ, -2*B ≤ d → d ≤ 2*B → d ≠ 0 →
      cross (30*L) (root (30*L)) bar.map (amp xs a (30*L) m) (amp xs a (30*L) m) 0 d = 0) :
    False := by
  let z (x : ℤ) := root (30*L) ^ x
  let w := 2*(B : ℤ)+1
  let d := -2*(B : ℤ)
  have nz (i : ℤ) : z i ≠ 0 := zpow_ne_zero _ (root_distinct (by omega)).1
  have low := zero d (by unfold d; omega) (by unfold d; omega) (by unfold d; omega)
  have high := zero 1 (by omega) (by omega) (by decide)
  rw [amp_diagonal (by omega) p m pos] at low high
  have t : (∑ i ∈ xs.toFinset, (m i : ℂ) * (z i)^d * ((z i)^w - (z r)^w)) = 0 := by
    simp_rw [mul_sub, mul_assoc (m _ : ℂ) _ (_ ^ w), ← zpow_add₀ (nz _),
      show d+w = 1 by unfold d w; ring]
    simp_rw [← mul_assoc (m _ : ℂ) (_ ^ d) (z r ^ w)]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    change _ - (∑ i ∈ xs.toFinset, (m i : ℂ) * (z i)^d) * (z r)^w = 0
    rw [show (∑ i ∈ xs.toFinset, (m i : ℂ)*(z i)^d) = 0 from low, zero_mul, sub_zero]
    exact high
  rw [Finset.sum_eq_single_of_mem j (List.mem_toFinset.mpr hj)] at t
  · have ne : z j ^ w ≠ z r ^ w := mt (power_class hL B D size j r).mp out
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr mj.ne')
      (zpow_ne_zero _ (nz _))) (sub_ne_zero.mpr ne) t
  · intro i hi ij
    have mem := List.mem_toFinset.mp hi
    rcases (pos _ mem).eq_or_lt with e | lt
    · simp [← e]
    · have eq : z i ^ w = z r ^ w := (power_class hL B D size i r).mpr (others i mem lt ij)
      rw [eq, sub_self, mul_zero]

/-- Every Q site is 5 mod 30 in this tail. Every P site is 33 mod 60
in the wide case. -/
lemma regular_tail (n : ℕ) (x : ℤ) (D : ℤ) (small : D = 30 ∧ A ≤ 4 ∨ D = 60 ∧ A ≤ 12)
    (start : x% D = 5) :
    ∃ ys, Placed maskU maskV A n x (x+D*n) ys ∧
      (∀ i ∈ ys, (D = 30 → maskV i → i%30 = 5) ∧ (D = 60 → maskU i → i%60 = 33)) := by
  induction n generalizing x with
  | zero => exact ⟨[], ⟨rfl, by simp, by simp, by simp⟩, by simp⟩
  | succ n ih =>
    let u := if D = 30 then x+16 else x+28
    obtain ⟨ys,p,h⟩ := ih (x+D) (by rw [Int.add_emod_right]; exact start)
    rw [show x+D*(n.succ : ℤ) = x+D+D*n by push_cast; ring]
    have pos : 0 ≤ D := by omega
    refine ⟨x :: u :: ys, p.prepend (by have := mul_nonneg pos (Int.natCast_nonneg n); omega)
      (by unfold maskV; rcases small with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega)
      (by unfold maskU u; rcases small with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num <;> omega)
      (by unfold u; split <;> omega) (by unfold u; split <;> omega), ?_⟩
    intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl | rfl | hi
    · unfold maskV maskU
      rcases small with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
    · unfold maskV maskU u
      rcases small with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num <;> omega
    · exact h i hi

end QS
