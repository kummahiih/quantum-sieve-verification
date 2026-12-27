import Upgrade.Primorial
import Upgrade.Lattice
import Mathlib.Data.Nat.Totient

/-! The crossing counts and the squarefree hypothesis in §8 for actual sieve periods. -/
namespace QS.Lattice
open Finset Primes

/-- Multiplication by six followed by translation is a permutation modulo T.
Hence the crossing row has exactly φ(T) coordinates. -/
theorem card_J {T : ℕ} (a : ℕ) (hT : 0 < T) (hc : Nat.Coprime T 6) :
    (J T a).card = T.totient := by
  let f : Fin T → Fin T := fun i => ⟨(a+6*i.val)%T, Nat.mod_lt _ hT⟩
  have inj : Function.Injective f := by
    intro i j e
    have eq : a+6*i.val ≡ a+6*j.val [MOD T] := congrArg Fin.val e
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
      ((Nat.ModEq.refl a).add_left_cancel eq)).eq_of_lt_of_lt i.isLt j.isLt)
  have surj := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩).2
  have cop (i : ℕ) : T.Coprime ((a+6*i)%T) ↔ (a+6*i).Coprime T := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm T, ← Nat.gcd_rec, Nat.gcd_comm T]
  unfold Nat.totient
  apply card_bij (fun i _ => (a+6*i)%T)
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hT), (cop i).mpr (mem_filter.mp hi).2⟩
  · intro i hi j hj eq
    exact congrArg Fin.val (@inj ⟨i,mem_range.mp (mem_filter.mp hi).1⟩
      ⟨j,mem_range.mp (mem_filter.mp hj).1⟩ (Fin.ext eq))
  · intro b hb
    obtain ⟨lt,u⟩ := mem_filter.mp hb
    obtain ⟨i,e⟩ := surj ⟨b,mem_range.mp lt⟩
    have eq : (a+6*i.val)%T = b := congrArg Fin.val e
    exact ⟨i.val, mem_filter.mpr ⟨mem_range.mpr i.isLt, (cop _).mp (eq.symm ▸ u)⟩,eq⟩

/-- S/6 has the hypotheses of Theorem 4, with at least the prime 5 left. -/
theorem period_factors {q : ℕ} (hq : 7 ≤ q) :
    2 < preceding q / 6 ∧ Squarefree (preceding q / 6) ∧ (preceding q / 6).Coprime 6 := by
  have hd := thirty_dvd hq
  have eq := Nat.mul_div_cancel' (dvd_trans (by decide : 6 ∣ 30) hd)
  have sf : Squarefree (6*(preceding q / 6)) := eq.symm ▸ preceding_squarefree q
  have g := squarefree_mul_iff.mp sf
  have size := Nat.le_of_dvd (preceding_pos q) hd
  exact ⟨by omega, g.2.2, (Nat.coprime_of_squarefree_mul sf).symm⟩

/-- Theorem 4 for S exactly the primorial below q. The theorem applies in
particular to either possible residue a in the arithmetic progression. -/
theorem primorial_kernel {q : ℕ} (hq : 7 ≤ q) (a : ℕ) (c : ℕ → ℕ → ℤ) :
    let T := preceding q / 6
    (J T a).card = T.totient ∧
    (K T a 1 c ↔ Zero T a 1 c) ∧ (K T a 2 c ↔ Zero T a 2 c) ∧
    (K T a 3 c ↔ ∃ v : ℕ → ℤ, (∑ j ∈ J T a, v j) = 0 ∧
      ∀ t ∈ range 3, ∀ j ∈ J T a, c t j = v j) := by
  obtain ⟨ht,sf,hc⟩ := period_factors hq
  exact ⟨card_J a (by omega) hc, crossing_lattice a (by omega) sf hc c⟩

end QS.Lattice
