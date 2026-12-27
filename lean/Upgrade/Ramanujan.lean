import Upgrade.Lattice
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient

/-! Exact signed Ramanujan value in §8 by Möbius inversion on divisors. -/
namespace QS.Lattice
open Finset
open scoped ArithmeticFunction.Moebius
variable {S d : ℕ} {u : ℂ}

/-- The sum of μ over common divisors detects the units, including at the zero residue. -/
theorem moebius_unit (hS : 0 < S) (i : ℕ) :
    (∑ d ∈ S.divisors with d ∣ i, (μ d : ℂ)) = if Nat.Coprime i S then 1 else 0 := by
  have div : S.divisors.filter (fun d => d ∣ i) = (Nat.gcd i S).divisors := by
    ext d
    rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors, Nat.dvd_gcd_iff]
    simp [hS.ne', (Nat.gcd_pos_of_pos_right i hS).ne', and_comm]
  rw [div, ← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  simp [Nat.Coprime]

/-- Geometric series on multiples of a divisor d of S. -/
theorem divisor_sum (hS : 0 < S) (hu : IsPrimitiveRoot u S) (hd : d ∣ S) :
    ∑ i ∈ range S with d ∣ i, u^i = if d = S then 1 else 0 := by
  have hp := Nat.pos_of_dvd_of_pos hd hS
  have eq : ∑ i ∈ range S with d ∣ i, u^i = ∑ k ∈ range (S/d), (u^d)^k := by
    symm
    rw [← Nat.mul_div_cancel' hd]
    rw [Nat.mul_div_cancel_left _ hp]
    apply sum_bij (fun k _ => d*k)
    · intro k hk
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hk) hp),
        dvd_mul_right _ _⟩
    · intro _ _ _ _ e
      exact Nat.eq_of_mul_eq_mul_left hp e
    · intro i hi
      obtain ⟨lt,⟨k,rfl⟩⟩ := mem_filter.mp hi
      exact ⟨k,mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp lt)),rfl⟩
    · intro k _
      exact (pow_mul _ _ _).symm
  rw [eq]
  split
  · rename_i e
    simp [e, Nat.div_self hS]
  · rename_i ne
    apply geom
    · rw [← pow_mul, Nat.mul_div_cancel' hd, hu.pow_eq_one]
    · exact fun h => ne (Nat.dvd_antisymm hd ((hu.pow_eq_one_iff_dvd d).mp h))

/-- The Ramanujan sum at frequency one for any positive modulus. -/
theorem ramanujan_value (hS : 0 < S) (hu : IsPrimitiveRoot u S) :
    ∑ i ∈ range S with Nat.Coprime i S, u^i = (μ S : ℂ) := by
  calc
    _ = ∑ i ∈ range S, ∑ d ∈ S.divisors, (μ d:ℂ) * (if d ∣ i then u^i else 0) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      simp only [mul_ite_zero, ← sum_filter, ← sum_mul, moebius_unit hS, ite_mul, one_mul, zero_mul]
    _ = ∑ d ∈ S.divisors, (μ d:ℂ) * (if d = S then 1 else 0) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← mul_sum, ← sum_filter, divisor_sum hS hu (Nat.mem_divisors.mp hd).1]
    _ = _ := by simp [Nat.mem_divisors, hS.ne']

theorem ramanujan_average (hS : 0 < S) (sf : Squarefree S) :
    (1 / (S.totient:ℂ)) * (∑ i ∈ range S with Nat.Coprime i S, (zeta S)^i) =
      (μ S:ℂ) / S.totient ∧ (μ S:ℂ) / S.totient ≠ 0 := by
  rw [ramanujan_value hS (show IsPrimitiveRoot (zeta S) S from Complex.isPrimitiveRoot_exp S hS.ne')]
  refine ⟨by ring,div_ne_zero ?_ ?_⟩
  · exact_mod_cast ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr sf
  · exact_mod_cast (Nat.totient_pos.mpr hS).ne'

end QS.Lattice
