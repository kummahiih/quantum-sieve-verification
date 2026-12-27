import Upgrade.General
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.Coprime.Lemmas

/-! The two least-prime-factor masks for the arbitrary-prime results.
Here S denotes the product of primes preceding q. -/
namespace QS.Primes

def P (x : ℤ) := x % 6 = 3

def Q (q S : ℕ) (x : ℤ) := (q : ℤ) ∣ x ∧ Nat.Coprime x.natAbs S

end QS.Primes
