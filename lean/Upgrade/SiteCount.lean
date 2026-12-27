import Upgrade.Primorial
import Mathlib.Data.Nat.Totient

/-! Counting sites in each class of the ordered sieve (§2). -/
namespace QS.Primes
open Finset
open scoped Classical

noncomputable def classSites (p N : ℕ) := (range N).filter (fun x : ℕ => Q p (preceding p) x)

theorem coprime_count (k S : ℕ) :
    ((range (k*S)).filter fun i => Nat.Coprime i S).card = k * S.totient := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul, ← ih, Nat.totient_eq_card_coprime]
    simp only [card_eq_sum_ones, sum_filter, sum_range_add]
    apply congrArg (_ + ·)
    apply sum_congr rfl
    intro x _
    rw [add_comm]
    simp only [Nat.coprime_add_mul_right_left, (Nat.coprime_comm : S.Coprime x ↔ _)]

theorem sites_count {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (classSites p (p*(k*preceding p))).card = k * (preceding p).totient := by
  rw [← coprime_count]
  symm
  apply card_bij (fun i _ => p * i)
  · intro i hi
    obtain ⟨hl,hu⟩ := mem_filter.mp hi
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hl) hp.pos), ?_⟩
    rw [Q, Int.natCast_dvd_natCast, Int.natAbs_natCast, Nat.coprime_mul_iff_left]
    exact ⟨dvd_mul_right _ _, preceding_coprime hp, hu⟩
  · intro i _ j _ e
    exact Nat.eq_of_mul_eq_mul_left hp.pos e
  · intro x hx
    obtain ⟨lt,hd,hc⟩ := mem_filter.mp hx
    rw [Int.natCast_dvd_natCast] at hd
    obtain ⟨i,rfl⟩ := hd
    rw [Int.natAbs_natCast,Nat.coprime_mul_iff_left] at hc
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp lt)),hc.2⟩,rfl⟩

theorem preceding_primes (p : ℕ) :
    (preceding p).primeFactors = (range p).filter Nat.Prime :=
  Nat.primeFactors_prod fun _ h => (mem_filter.mp h).2

theorem sites_formula {p q : ℕ} (hp : p.Prime) (le : p ≤ q) (L : ℕ) :
    ((classSites p (q*preceding q*L)).card:ℚ) =
      ((q*preceding q*L:ℕ):ℚ)/p * ∏ l ∈ range p with l.Prime, (1-1/(l:ℚ)) := by
  have hd : p*preceding p ∣ q*preceding q*L := by
    apply dvd_mul_of_dvd_left
    rcases le.eq_or_lt with rfl | lt
    · exact dvd_refl _
    apply dvd_mul_of_dvd_right
    apply (preceding_coprime hp).mul_dvd_of_dvd_of_dvd _ (preceding_dvd le)
    exact dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr lt,hp⟩)
  obtain ⟨k,hk⟩ := hd
  rw [hk,mul_assoc p, mul_comm (preceding p) k, sites_count hp]
  have h : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  push_cast
  rw [Nat.totient_eq_mul_prod_factors, preceding_primes]
  simp only [one_div]
  field_simp

/-- Exact representatives of the terminal class A_q in Eq. (1). -/
theorem terminal_sites {q : ℕ} (hq : q.Prime) (L : ℕ) :
    classSites q (q*preceding q*L) =
      ((range (L*preceding q)).filter (fun u => Nat.Coprime u (preceding q))).image
        (fun u => q*u) := by
  ext x
  rw [mul_assoc, mul_comm (preceding q), classSites, mem_filter, mem_range, Q,
    Int.natCast_dvd_natCast, Int.natAbs_natCast, mem_image]
  constructor
  · rintro ⟨hl,⟨u,rfl⟩,hc⟩
    exact ⟨u,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_of_mul_lt_mul_left hl),
      (Nat.coprime_mul_iff_left.mp hc).2⟩,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨hl,hc⟩ := mem_filter.mp hu
    exact ⟨Nat.mul_lt_mul_of_pos_left (mem_range.mp hl) hq.pos,dvd_mul_right _ _,
      Nat.coprime_mul_iff_left.mpr ⟨preceding_coprime hq,hc⟩⟩

/-- Neither 0 nor N is assigned to an odd prime on a complete period. -/
theorem odd_endpoints {p q : ℕ} (hp : 2 < p) (le : p ≤ q) (L : ℕ) :
    ¬ Q p (preceding p) 0 ∧ ¬ Q p (preceding p) (q*preceding q*L) := by
  have hd : 2 ∣ preceding q := dvd_prod_of_mem _
    (mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le hp le),Nat.prime_two⟩)
  have he : (2:ℤ) ∣ (preceding q:ℤ) := by exact_mod_cast hd
  refine ⟨fun h => ((mask_iff _ _).mp h).2 2 hp Nat.prime_two (dvd_zero _),fun h => ?_⟩
  exact ((mask_iff _ _).mp h).2 2 hp Nat.prime_two (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right he _) _)

end QS.Primes
