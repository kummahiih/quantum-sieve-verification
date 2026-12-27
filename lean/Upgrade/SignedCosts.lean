import Upgrade.Costs
import Upgrade.Three

/-! The specific balanced signs from §8 attain the full-row minimum. -/
namespace QS.Lattice
open Finset Primes
variable {T : ℕ}

theorem signs_balance (a : ℕ) (hT : 2 < T) (hc : Nat.Coprime T 6) (hd : 5 ∣ T) :
    ∑ j ∈ J T a, sign5 (a + 6*j) = 0 := by
  let s := (range T).filter (fun x => T.Coprime x)
  have he (x : ℕ) : sign5 x = sign5 (↑(x%T:ℕ)) := by
    have e : (x%T)%5 = x%5 := Nat.mod_mod_of_dvd x hd
    unfold sign5
    norm_cast
    rw [e]
  have sum : ∑ j ∈ J T a, sign5 (a + 6*j) = ∑ x ∈ s, sign5 x := by
    let f : ℕ → ℕ := fun j => (a+6*j)%T
    have maps : Set.MapsTo f (J T a) s := by
      intro i hi
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩
      unfold Nat.Coprime f
      rw [Nat.gcd_comm T, ← Nat.gcd_rec, Nat.gcd_comm T]
      exact (mem_filter.mp hi).2
    have inj : Set.InjOn f (J T a) := by
      intro i hi j hj e
      have eq : a+6*i ≡ a+6*j [MOD T] := e
      exact (Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
        ((Nat.ModEq.refl a).add_left_cancel eq)).eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)
    have card : s.card ≤ (J T a).card := (card_J a (by omega) hc).symm.le
    refine sum_nbij f (fun _ hi => maps hi) inj (surjOn_of_injOn_of_card_le f maps inj card) ?_
    intro i _
    simpa [f] using he (a+6*i)
  rw [sum]
  have maps : Set.MapsTo (fun i => T-i) s s := by
    intro i hi
    obtain ⟨lt,co⟩ := mem_filter.mp hi
    have hl := mem_range.mp lt
    have nz : i ≠ 0 := by
      rintro rfl
      simp only [Nat.coprime_zero_right] at co
      omega
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),(Nat.coprime_self_sub_right hl.le).mpr co⟩
  have inj : Set.InjOn (fun i => T-i) s := by
    intro i hi j hj e
    have x := mem_range.mp (mem_filter.mp hi).1
    have y := mem_range.mp (mem_filter.mp hj).1
    dsimp at e
    omega
  have neg : ∑ x ∈ s, sign5 x = ∑ x ∈ s, -sign5 x := by
    refine sum_nbij (fun i => T-i) (fun _ hi => maps hi) inj
      (surjOn_of_injOn_of_card_le _ maps inj le_rfl) ?_
    intro i hi
    have x := mem_range.mp (mem_filter.mp hi).1
    unfold sign5
    split_ifs <;> omega
  rw [sum_neg_distrib] at neg
  omega

/-- For the actual T=S/6, the signed row on u≡1,2 versus 3,4 mod 5 is
a minimizer with every one of the crossing products nonzero. -/
theorem signed_minimum {q : ℕ} (hq : 7 ≤ q) (a : ℕ) :
    let T := preceding q / 6
    let c := fun (_ j : ℕ) => sign5 (a+6*j)
    K T a 3 c ∧ AllLive T a c ∧ lengthSq T a c = 3 * (T.totient:ℤ) ∧
    ∀ b, K T a 3 b → AllLive T a b → lengthSq T a c ≤ lengthSq T a b := by
  intro T c
  obtain ⟨ht,sf,hc⟩ := period_factors hq
  have hd : 5 ∣ T := by
    have := thirty_dvd hq
    unfold T
    omega
  have hp : 0 < T := by unfold T; omega
  have rep : ∀ t ∈ range 3, ∀ j ∈ J T a, c t j = c 0 j := fun _ _ _ _ => rfl
  have sq (j : ℕ) (hj : j ∈ J T a) : (c 0 j)^2 = 1 := by
    have co : (a+6*j).Coprime T := (mem_filter.mp hj).2
    have no : ¬5 ∣ a+6*j := Nat.prime_five.coprime_iff_not_dvd.mp (co.of_dvd_right hd).symm
    dsimp [c, sign5]
    split_ifs <;> norm_num
    omega
  have len : lengthSq T a c = 3 * ((J T a).card:ℤ) := by
    rw [repeated_length rep, sum_congr rfl sq]
    simp
  refine ⟨(K_three a hp sf hc c).mpr ⟨c 0, signs_balance a ht hc hd, rep⟩, ?_,
    len.trans (by rw [card_J a hp hc]), fun _ _ hb => len.le.trans (live_length_lower hb)⟩
  intro t ht' j hj h
  have := sq j hj
  rw [← rep t ht' j hj,h] at this
  norm_num at this

end QS.Lattice
