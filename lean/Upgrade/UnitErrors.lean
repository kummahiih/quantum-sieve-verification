import Upgrade.Primorial
import Upgrade.Flat
import Upgrade.RationalLower
import Upgrade.PrimeUpper
import Upgrade.Three

/-! Theorem 3 and Proposition 2 on the original integer least-prime-factor masks. -/
noncomputable section
namespace QS.Primes

/-- The mask of a prime is the least-prime-factor test on the integer lift. -/
theorem mask_minFac {q : ℕ} (hp : q.Prime) (x : ℤ) :
    Q q (preceding q) x ↔ x.natAbs.minFac = q := by
  have conv (p : ℕ) : (p : ℤ) ∣ x ↔ p ∣ x.natAbs := by
    rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  rw [mask_iff]
  simp_rw [conv]
  constructor
  · rintro ⟨d,h⟩
    have ne : x.natAbs ≠ 1 := fun e => hp.ne_one (Nat.eq_one_of_dvd_one (e ▸ d))
    apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le d)
    exact le_of_not_gt fun lt => h _ lt (Nat.minFac_prime ne) (Nat.minFac_dvd _)
  · intro e
    exact ⟨e ▸ Nat.minFac_dvd _, fun p hl h d =>
      (not_lt_of_ge (Nat.minFac_le_of_dvd h.two_le d)) (e.symm ▸ hl)⟩

/-- The period in levels includes the second prime exactly once. -/
theorem sites {q : ℕ} (hp : q.Prime) :
    q * preceding q = ∏ p ∈ Finset.range (q+1) with p.Prime, p := by
  rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hp, Finset.prod_insert]
  · rfl
  · simp

theorem unit_dimensions : 5 * preceding 5 * 6 = 180 ∧
    7 * preceding 7 * 2 = 420 ∧ 11 * preceding 11 * 1 = 2310 := by decide

/-- Proposition 2 for the same recovery predicate and primorial masks as the table. -/
theorem seven_obstruction {U V : ℤ → ℂ}
    (h : General.Correct P (Q 7 (preceding 7)) 1 1 (7 * preceding 7 * 2) U V)
    (u : ∀ i, P i → U i ≠ 0) (v : ∀ i, Q 7 (preceding 7) i → V i ≠ 0) :
    (↑(Real.sqrt 5) : ℂ) ∈ Seven.ratioField U V := by
  rw [mask_seven] at h v
  rw [preceding_seven, ← General.valid_iff (by decide)] at h
  exact Seven.sqrt_five h (u 75 (by unfold P; decide)) (v 77 (by unfold Seven.Q; decide))

theorem unrestricted_minimum {q : ℕ} (hp : q.Prime) (hq : 7 ≤ q) :
    IsLeast (periods q unrestricted) (if q = 7 then 2 else 1) := by
  by_cases h : q = 7
  · subst q
    exact seven_minimum
  rw [ite_eq_right h]
  have h11 : 11 ≤ q := by
    have := hp.eq_two_or_odd
    have hn : q ≠ 9 := by
      rintro rfl
      exact (by decide : ¬ Nat.Prime 9) hp
    omega
  obtain ⟨U,V,t,u,v⟩ := one_upper hp h11 (preceding_squarefree q)
    (two_ten_dvd h11) (preceding_coprime hp)
  exact ⟨(mem_periods hp.pos (by decide)).mpr ⟨U,V,t,u,v,trivial,trivial⟩, fun _ h => h.1⟩

theorem flat_min_bound {q L : ℕ} (hp : q.Prime) (hq : 7 ≤ q)
    (h : L ∈ periods q Full.Flat) : 3 ≤ L := by
  obtain ⟨U,V,t,u,v,fu,fv⟩ := (mem_periods hp.pos h.1).mp h
  exact flat_lower (preceding_squarefree q) (thirty_dvd hq) hp hq (preceding_coprime hp)
    h.1 U V t u v fu fv

theorem rational_min_bound {q L : ℕ} (hp : q.Prime) (hq : 7 ≤ q)
    (h : L ∈ periods q Full.RationalRatios) : 3 ≤ L := by
  obtain ⟨U,V,t,u,v,fu,fv⟩ := (mem_periods hp.pos h.1).mp h
  exact rational_lower (preceding_squarefree q) (thirty_dvd hq) hp hq (preceding_coprime hp)
    h.1 U V t u v fu fv

/-- Theorem 3. Each minimum is an attained least positive period count,
under the corresponding condition on both words and exact recovery
for the original nine Weyl errors. -/
theorem unit_errors {q : ℕ} (hp : q.Prime) (hq : 3 < q) :
    IsLeast (periods q unrestricted) (if q = 5 then 6 else if q = 7 then 2 else 1) ∧
    IsLeast (periods q Full.Flat) (if q = 5 then 6 else 3) ∧
    IsLeast (periods q Full.RationalRatios) (if q = 5 then 6 else 3) := by
  by_cases h : q = 5
  · subst q
    exact five_minima
  simp only [ite_eq_right h]
  have h7 : 7 ≤ q := by
    have := hp.eq_two_or_odd
    omega
  obtain ⟨U,V,t,u,v,fu,fv,ru,rv⟩ :=
    three_upper hp h7 (preceding_squarefree q) (thirty_dvd h7) (preceding_coprime hp)
  exact ⟨unrestricted_minimum hp h7,
    ⟨(mem_periods hp.pos (by decide)).mpr ⟨U,V,t,u,v,fu,fv⟩, fun _ => flat_min_bound hp h7⟩,
    ⟨(mem_periods hp.pos (by decide)).mpr ⟨U,V,t,u,v,ru,rv⟩, fun _ => rational_min_bound hp h7⟩⟩

end QS.Primes
end
